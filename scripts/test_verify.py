"""Synthetic parser tests only. No external checker runs in this file."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from verify import required_results, Failed, KERNELS, adjudicate, audit_lines, mutate, smoke


class ReportTests(TestCase):
    def setUp(self):
        with TemporaryDirectory() as tmp:
            self.cfg = smoke(Path(tmp))
        step = {"judgement": "success", "output": {"str": ""}}
        self.data = {"version": "0.1.0", "judgement": "accepted", "sandboxed": True,
                     "report": {name: deepcopy(step) for name in (
                         "resolve_dependencies", "build_report", "build_challenge",
                         "export_challenge", "build_solution", "export_solution",
                         "check_axioms", "compare_statements")}}
        self.data["report"].update(config=deepcopy(self.cfg),
                                   kernel_reports={k: deepcopy(step) for k in KERNELS})

    def test_stage_evidence(self):
        self.assertTrue({"negative", "baseline", "smoke-negative"} <= required_results("negative"))
        self.assertTrue({"audit", "type_probe", "build"} <= required_results("build"))
        parts = ("build", "check", "negative", "comparator")
        self.assertEqual(required_results("all"), set().union(*(required_results(x) for x in parts)))
        self.assertNotIn("comparator", required_results("probe"))

    def test_all_kernels_required(self):
        adjudicate(self.data, 0)
        adjudicate(self.data, 0, self.cfg)
        for k in KERNELS:
            data = deepcopy(self.data)
            data["report"]["kernel_reports"][k]["judgement"] = "skipped"
            self.assertRaises(Failed, adjudicate, data, 0)
            del data["report"]["kernel_reports"][k]
            self.assertRaises(Failed, adjudicate, data, 0, self.cfg)

    def test_sandbox_status_exit_code_and_configuration(self):
        self.assertRaises(Failed, adjudicate, self.data, 2)
        self.assertRaises(Failed, adjudicate, dict(self.data, sandboxed=False), 0)
        self.data["report"]["config"]["theorem_names"] = []
        self.assertRaises(Failed, adjudicate, self.data, 0, self.cfg)
        self.data["report"]["check_axioms"]["judgement"] = "failure"
        self.assertRaises(Failed, adjudicate, self.data, 0)

    def test_exact_reason_required(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp)
            cfg = smoke(base)
            target = mutate(base / "Solution.lean", cfg)
        data = self.data
        report = data["report"]
        data["judgement"] = "failure"
        for step in [report["check_axioms"], *report["kernel_reports"].values()]:
            step["judgement"] = "skipped"
        reason = report["compare_statements"]
        reason["judgement"] = "failure"
        reason["output"] = {"str": f"Challenge and solution theorem statement do not match: '{target}'"}
        adjudicate(data, 1, self.cfg, target)
        reason["output"] = {"str": "Missing declaration"}
        self.assertRaises(Failed, adjudicate, data, 1, self.cfg, target)

    def test_axiom_parser(self):
        names = ["FW.sample"]
        text = "theorem FW.sample : True :=\nTrue.intro\n'FW.sample' depends on axioms: [propext]\n"
        self.assertTrue(audit_lines(text, names)["complete"])
        for illegal in ["sorryAx", "fake", "FW.sample._native.native_decide.ax_1"]:
            self.assertFalse(audit_lines(text.replace("propext", illegal), names)["complete"])
        self.assertFalse(audit_lines("", names)["complete"])


if __name__ == "__main__":
    main()
