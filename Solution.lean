import Proofs.Classification

noncomputable section
namespace FW

/-- The negative control replaces only this final declaration in a disposable copy. -/
theorem example8 : Realizes 1 8 (fun t => 0 < t ∧ t < 1) :=
  octic_pentagon

end FW
