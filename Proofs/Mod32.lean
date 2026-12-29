import Definitions

noncomputable section

namespace FW.Mirror

/-- The determinant H of the four integral row combinations. Its
identity with the determinant is proved in the matrix argument. -/
def H {R : Type} [CommRing R] (a b c d : R) : R :=
  3*d^4 + 2*c^2*d^2 - 1*c^4 - 15*b*d^3 + 21*b*c*d^2 + 5*b*c^2*d - 7*b*c^3 - 6*b^2*d^2 +
        10*b^2*c*d - 16*b^2*c^2 + 15*b^3*d - 17*b^3*c + 5*b^4 - 11*a*d^3 + 3*a*c*d^2 - 7*a*c^2*d -
        1*a*c^3 - 6*a*b*d^2 + 16*a*b*c*d + 2*a*b*c^2 + 15*a*b^2*d + 5*a*b^2*c - 8*a^2*d^2 +
        2*a^2*c*d - 2*a^2*c^2 + 3*a^2*b*d + 3*a^2*b*c + 6*a^2*b^2 + 3*a^3*d + 1*a^3*c + 1*a^4

-- Pick either parity by Euclidean division, including for negative integers.
private theorem bits (a : ℤ) : (∃ x, a = 2*x) ∨ (∃ x, a = 2*x+1) := by
  by_cases h : a % 2 = 0
  · exact Or.inl ⟨a/2, by omega⟩
  · exact Or.inr ⟨a/2, by omega⟩

private theorem evenDiff (a : ℤ) : ∃ u : ℤ, a^2 - a = 2 * u := by
  rcases bits a with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨2*x^2-x, by ring⟩
  · exact ⟨2*x^2+x, by ring⟩

private theorem sqModFour (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rcases bits a with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · left
    rw [show (2*x)^2 = 4*x^2 by ring]
    omega
  · right
    rw [show (2*x+1)^2 = 4*(x^2+x)+1 by ring]
    omega

set_option maxHeartbeats 2000000

-- Each certificate expresses H in terms of an explicit integer multiple,
-- a constant residue and a sum of multiples of x² - x.
private theorem cert0001 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b) (2*c) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 1 + 12*d + 36*d^2 + 48*d^3 + 24*d^4 + 4*c^2 + 16*c^2*d + 16*c^2*d^2 - 8*c^4 - 15*b - 90*b*d
        - 180*b*d^2 - 120*b*d^3 + 42*b*c + 168*b*c*d + 168*b*c*d^2 + 20*b*c^2 + 40*b*c^2*d -
        56*b*c^3 - 12*b^2 - 48*b^2*d - 48*b^2*d^2 + 40*b^2*c + 80*b^2*c*d - 128*b^2*c^2 + 60*b^3 +
        120*b^3*d - 136*b^3*c + 40*b^4 - 11*a - 66*a*d - 132*a*d^2 - 88*a*d^3 + 6*a*c + 24*a*c*d +
        24*a*c*d^2 - 28*a*c^2 - 56*a*c^2*d - 8*a*c^3 - 12*a*b - 48*a*b*d - 48*a*b*d^2 + 64*a*b*c +
        128*a*b*c*d + 16*a*b*c^2 + 60*a*b^2 + 120*a*b^2*d + 40*a*b^2*c - 16*a^2 - 64*a^2*d -
        64*a^2*d^2 + 8*a^2*c + 16*a^2*c*d - 16*a^2*c^2 + 12*a^2*b + 24*a^2*b*d + 24*a^2*b*c +
        48*a^2*b^2 + 12*a^3 + 24*a^3*d + 8*a^3*c + 8*a^4
  have he : H (2*a) (2*b) (2*c) (2*d+1) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert0010 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b) (2*c+1) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -1 + 4*d^2 + 24*d^4 - 4*c + 16*c*d^2 - 12*c^2 + 16*c^2*d^2 - 16*c^3 - 8*c^4 - 7*b + 10*b*d +
        84*b*d^2 - 120*b*d^3 - 42*b*c + 40*b*c*d + 168*b*c*d^2 - 84*b*c^2 + 40*b*c^2*d - 56*b*c^3 -
        32*b^2 + 40*b^2*d - 48*b^2*d^2 - 128*b^2*c + 80*b^2*c*d - 128*b^2*c^2 - 68*b^3 + 120*b^3*d -
        136*b^3*c + 40*b^4 - 1*a - 14*a*d + 12*a*d^2 - 88*a*d^3 - 6*a*c - 56*a*c*d + 24*a*c*d^2 -
        12*a*c^2 - 56*a*c^2*d - 8*a*c^3 + 4*a*b + 64*a*b*d - 48*a*b*d^2 + 16*a*b*c + 128*a*b*c*d +
        16*a*b*c^2 + 20*a*b^2 + 120*a*b^2*d + 40*a*b^2*c - 4*a^2 + 8*a^2*d - 64*a^2*d^2 - 16*a^2*c +
        16*a^2*c*d - 16*a^2*c^2 + 12*a^2*b + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 + 4*a^3 + 24*a^3*d
        + 8*a^3*c + 8*a^4
  have he : H (2*a) (2*b) (2*c+1) (2*d) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert0011 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b) (2*c+1) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 4*d + 10*d^2 + 12*d^3 + 6*d^4 + 4*c*d + 4*c*d^2 - 2*c^2 + 4*c^2*d + 4*c^2*d^2 - 4*c^3 -
        2*c^4 + 1*b + 1*b*d - 24*b*d^2 - 30*b*d^3 + 5*b*c + 52*b*c*d + 42*b*c*d^2 - 16*b*c^2 +
        10*b*c^2*d - 14*b*c^3 - 6*b^2 - 2*b^2*d - 12*b^2*d^2 - 22*b^2*c + 20*b^2*c*d - 32*b^2*c^2 -
        2*b^3 + 30*b^3*d - 34*b^3*c + 10*b^4 - 4*a - 17*a*d - 30*a*d^2 - 22*a*d^3 - 7*a*c - 8*a*c*d
        + 6*a*c*d^2 - 10*a*c^2 - 14*a*c^2*d - 2*a*c^3 + 6*a*b + 4*a*b*d - 12*a*b*d^2 + 20*a*b*c +
        32*a*b*c*d + 4*a*b*c^2 + 20*a*b^2 + 30*a*b^2*d + 10*a*b^2*c - 4*a^2 - 14*a^2*d - 16*a^2*d^2
        - 2*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 6*a^2*b + 6*a^2*b*d + 6*a^2*b*c + 12*a^2*b^2 + 4*a^3 +
        6*a^3*d + 2*a^3*c + 2*a^4
  have he : H (2*a) (2*b) (2*c+1) (2*d+1) =
      8*p + 4 := by
    unfold H p
    ring
  omega

private theorem cert0100 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b+1) (2*c) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 2 + 15*d - 12*d^2 - 60*d^3 + 24*d^4 - 17*c + 20*c*d + 84*c*d^2 - 32*c^2 + 20*c^2*d +
        16*c^2*d^2 - 28*c^3 - 8*c^4 + 20*b + 90*b*d - 48*b*d^2 - 120*b*d^3 - 102*b*c + 80*b*c*d +
        168*b*c*d^2 - 128*b*c^2 + 40*b*c^2*d - 56*b*c^3 + 60*b^2 + 180*b^2*d - 48*b^2*d^2 -
        204*b^2*c + 80*b^2*c*d - 128*b^2*c^2 + 80*b^3 + 120*b^3*d - 136*b^3*c + 40*b^4 + 30*a*d -
        24*a*d^2 - 88*a*d^3 + 10*a*c + 64*a*c*d + 24*a*c*d^2 + 8*a*c^2 - 56*a*c^2*d - 8*a*c^3 +
        120*a*b*d - 48*a*b*d^2 + 40*a*b*c + 128*a*b*c*d + 16*a*b*c^2 + 120*a*b^2*d + 40*a*b^2*c +
        12*a^2 + 12*a^2*d - 64*a^2*d^2 + 12*a^2*c + 16*a^2*c*d - 16*a^2*c^2 + 48*a^2*b + 24*a^2*b*d
        + 24*a^2*b*c + 48*a^2*b^2 + 24*a^3*d + 8*a^3*c + 8*a^4
  have he : H (2*a) (2*b+1) (2*c) (2*d) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert0101 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b+1) (2*c) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -7*d - 17*d^2 - 3*d^3 + 6*d^4 + 4*c + 26*c*d + 21*c*d^2 - 5*c^2 + 9*c^2*d + 4*c^2*d^2 -
        7*c^3 - 2*c^4 + 10*b - 12*b*d - 57*b*d^2 - 30*b*d^3 - 5*b*c + 62*b*c*d + 42*b*c*d^2 -
        27*b*c^2 + 10*b*c^2*d - 14*b*c^3 + 34*b^2 + 33*b^2*d - 12*b^2*d^2 - 41*b^2*c + 20*b^2*c*d -
        32*b^2*c^2 + 35*b^3 + 30*b^3*d - 34*b^3*c + 10*b^4 - 15*a*d - 39*a*d^2 - 22*a*d^3 + 12*a*c +
        22*a*c*d + 6*a*c*d^2 - 5*a*c^2 - 14*a*c^2*d - 2*a*c^3 + 12*a*b + 18*a*b*d - 12*a*b*d^2 +
        26*a*b*c + 32*a*b*c*d + 4*a*b*c^2 + 15*a*b^2 + 30*a*b^2*d + 10*a*b^2*c - 13*a^2*d -
        16*a^2*d^2 + 5*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 15*a^2*b + 6*a^2*b*d + 6*a^2*b*c + 12*a^2*b^2
        + 3*a^3 + 6*a^3*d + 2*a^3*c + 2*a^4
  obtain ⟨ua, ha⟩ := evenDiff a
  let ka : ℤ := 1
  obtain ⟨ub, hb⟩ := evenDiff b
  let kb : ℤ := 1
  obtain ⟨uc, hc⟩ := evenDiff c
  let kc : ℤ := 1
  obtain ⟨ud, hd⟩ := evenDiff d
  let kd : ℤ := 1
  have he : H (2*a) (2*b+1) (2*c) (2*d+1) =
      8*p + 2 + 4 * (a^2-a) * ka + 4 * (b^2-b) * kb + 4 * (c^2-c) * kc + 4 * (d^2-d) * kd := by
    unfold H p ka kb kc kd
    ring
  rw [ha, hb, hc, hd] at he
  rw [show 4 * (2*ua) * ka = 8 * (ua * ka) by ring] at he
  rw [show 4 * (2*ub) * kb = 8 * (ub * kb) by ring] at he
  rw [show 4 * (2*uc) * kc = 8 * (uc * kc) by ring] at he
  rw [show 4 * (2*ud) * kd = 8 * (ud * kd) by ring] at he
  omega

private theorem cert0110 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b+1) (2*c+1) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -5 + 8*d + 8*d^2 - 15*d^3 + 6*d^4 - 18*c + 10*c*d + 25*c*d^2 - 22*c^2 + 5*c^2*d + 4*c^2*d^2
        - 11*c^3 - 2*c^4 - 17*b + 35*b*d + 9*b*d^2 - 30*b*d^3 - 68*b*c + 30*b*c*d + 42*b*c*d^2 -
        53*b*c^2 + 10*b*c^2*d - 14*b*c^3 - 19*b^2 + 55*b^2*d - 12*b^2*d^2 - 83*b^2*c + 20*b^2*c*d -
        32*b^2*c^2 + 3*b^3 + 30*b^3*d - 34*b^3*c + 10*b^4 + 2*a + 12*a*d - 3*a*d^2 - 22*a*d^3 +
        3*a*c + 2*a*c*d + 6*a*c*d^2 - 1*a*c^2 - 14*a*c^2*d - 2*a*c^3 + 6*a*b + 46*a*b*d - 12*a*b*d^2
        + 14*a*b*c + 32*a*b*c*d + 4*a*b*c^2 + 5*a*b^2 + 30*a*b^2*d + 10*a*b^2*c + 3*a^2 + 5*a^2*d -
        16*a^2*d^2 - 1*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 15*a^2*b + 6*a^2*b*d + 6*a^2*b*c + 12*a^2*b^2
        + 1*a^3 + 6*a^3*d + 2*a^3*c + 2*a^4
  obtain ⟨ua, ha⟩ := evenDiff a
  let ka : ℤ := 1
  obtain ⟨ub, hb⟩ := evenDiff b
  let kb : ℤ := 1
  obtain ⟨uc, hc⟩ := evenDiff c
  let kc : ℤ := 1
  obtain ⟨ud, hd⟩ := evenDiff d
  let kd : ℤ := 1
  have he : H (2*a) (2*b+1) (2*c+1) (2*d) =
      8*p + 4 + 4 * (a^2-a) * ka + 4 * (b^2-b) * kb + 4 * (c^2-c) * kc + 4 * (d^2-d) * kd := by
    unfold H p ka kb kc kd
    ring
  rw [ha, hb, hc, hd] at he
  rw [show 4 * (2*ua) * ka = 8 * (ua * ka) by ring] at he
  rw [show 4 * (2*ub) * kb = 8 * (ub * kb) by ring] at he
  rw [show 4 * (2*uc) * kc = 8 * (uc * kc) by ring] at he
  rw [show 4 * (2*ud) * kd = 8 * (ud * kd) by ring] at he
  omega

private theorem cert0111 (a b c d : ℤ) : ¬ 32 ∣ H (2*a) (2*b+1) (2*c+1) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -1 + 31*d - 20*d^2 - 12*d^3 + 24*d^4 - 29*c + 140*c*d + 100*c*d^2 - 72*c^2 + 36*c^2*d +
        16*c^2*d^2 - 44*c^3 - 8*c^4 - 6*b + 86*b*d - 144*b*d^2 - 120*b*d^3 - 170*b*c + 288*b*c*d +
        168*b*c*d^2 - 192*b*c^2 + 40*b*c^2*d - 56*b*c^3 + 24*b^2 + 172*b^2*d - 48*b^2*d^2 -
        292*b^2*c + 80*b^2*c*d - 128*b^2*c^2 + 72*b^3 + 120*b^3*d - 136*b^3*c + 40*b^4 + 16*a -
        30*a*d - 144*a*d^2 - 88*a*d^3 + 22*a*c + 32*a*c*d + 24*a*c*d^2 - 32*a*c^2 - 56*a*c^2*d -
        8*a*c^3 + 104*a*b + 136*a*b*d - 48*a*b*d^2 + 120*a*b*c + 128*a*b*c*d + 16*a*b*c^2 + 80*a*b^2
        + 120*a*b^2*d + 40*a*b^2*c + 8*a^2 - 44*a^2*d - 64*a^2*d^2 + 4*a^2*c + 16*a^2*c*d -
        16*a^2*c^2 + 72*a^2*b + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 + 16*a^3 + 24*a^3*d + 8*a^3*c +
        8*a^4
  have he : H (2*a) (2*b+1) (2*c+1) (2*d+1) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert1000 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b) (2*c) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 3*d - 16*d^2 - 44*d^3 + 24*d^4 + 1*c + 4*c*d + 12*c*d^2 - 4*c^2 - 28*c^2*d + 16*c^2*d^2 -
        4*c^3 - 8*c^4 + 6*b*d - 24*b*d^2 - 120*b*d^3 + 6*b*c + 64*b*c*d + 168*b*c*d^2 + 8*b*c^2 +
        40*b*c^2*d - 56*b*c^3 + 12*b^2 + 60*b^2*d - 48*b^2*d^2 + 20*b^2*c + 80*b^2*c*d - 128*b^2*c^2
        + 120*b^3*d - 136*b^3*c + 40*b^4 + 4*a + 18*a*d - 64*a*d^2 - 88*a*d^3 + 6*a*c + 16*a*c*d +
        24*a*c*d^2 - 16*a*c^2 - 56*a*c^2*d - 8*a*c^3 + 24*a*b*d - 48*a*b*d^2 + 24*a*b*c +
        128*a*b*c*d + 16*a*b*c^2 + 48*a*b^2 + 120*a*b^2*d + 40*a*b^2*c + 12*a^2 + 36*a^2*d -
        64*a^2*d^2 + 12*a^2*c + 16*a^2*c*d - 16*a^2*c^2 + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 +
        16*a^3 + 24*a^3*d + 8*a^3*c + 8*a^4
  have he : H (2*a+1) (2*b) (2*c) (2*d) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert1001 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b) (2*c) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -2 - 8*d - 12*d^2 + 1*d^3 + 6*d^4 + 2*c + 4*c*d + 3*c*d^2 - 4*c^2 - 3*c^2*d + 4*c^2*d^2 -
        1*c^3 - 2*c^4 - 4*b - 27*b*d - 51*b*d^2 - 30*b*d^3 + 20*b*c + 58*b*c*d + 42*b*c*d^2 +
        7*b*c^2 + 10*b*c^2*d - 14*b*c^3 + 7*b^2 + 3*b^2*d - 12*b^2*d^2 + 15*b^2*c + 20*b^2*c*d -
        32*b^2*c^2 + 15*b^3 + 30*b^3*d - 34*b^3*c + 10*b^4 - 3*a - 28*a*d - 49*a*d^2 - 22*a*d^3 +
        5*a*c + 10*a*c*d + 6*a*c*d^2 - 11*a*c^2 - 14*a*c^2*d - 2*a*c^3 - 6*a*b*d - 12*a*b*d^2 +
        22*a*b*c + 32*a*b*c*d + 4*a*b*c^2 + 27*a*b^2 + 30*a*b^2*d + 10*a*b^2*c + 3*a^2 - 7*a^2*d -
        16*a^2*d^2 + 5*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 3*a^2*b + 6*a^2*b*d + 6*a^2*b*c + 12*a^2*b^2
        + 7*a^3 + 6*a^3*d + 2*a^3*c + 2*a^4
  obtain ⟨ua, ha⟩ := evenDiff a
  let ka : ℤ := 1
  obtain ⟨ub, hb⟩ := evenDiff b
  let kb : ℤ := 1
  obtain ⟨uc, hc⟩ := evenDiff c
  let kc : ℤ := 1
  obtain ⟨ud, hd⟩ := evenDiff d
  let kd : ℤ := 1
  have he : H (2*a+1) (2*b) (2*c) (2*d+1) =
      8*p + 4 + 4 * (a^2-a) * ka + 4 * (b^2-b) * kb + 4 * (c^2-c) * kc + 4 * (d^2-d) * kd := by
    unfold H p ka kb kc kd
    ring
  rw [ha, hb, hc, hd] at he
  rw [show 4 * (2*ua) * ka = 8 * (ua * ka) by ring] at he
  rw [show 4 * (2*ub) * kb = 8 * (ub * kb) by ring] at he
  rw [show 4 * (2*uc) * kc = 8 * (uc * kc) by ring] at he
  rw [show 4 * (2*ud) * kd = 8 * (ud * kd) by ring] at he
  omega

private theorem cert1010 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b) (2*c+1) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -1 - 2*d^2 - 11*d^3 + 6*d^4 - 2*c - 6*c*d + 7*c*d^2 - 6*c^2 - 7*c^2*d + 4*c^2*d^2 - 5*c^3 -
        2*c^4 + 12*b*d + 15*b*d^2 - 30*b*d^3 - 7*b*c + 26*b*c*d + 42*b*c*d^2 - 19*b*c^2 + 10*b*c^2*d
        - 14*b*c^3 - 3*b^2 + 25*b^2*d - 12*b^2*d^2 - 27*b^2*c + 20*b^2*c*d - 32*b^2*c^2 - 17*b^3 +
        30*b^3*d - 34*b^3*c + 10*b^4 + 1*a + 3*a*d - 13*a*d^2 - 22*a*d^3 - 4*a*c - 10*a*c*d +
        6*a*c*d^2 - 7*a*c^2 - 14*a*c^2*d - 2*a*c^3 + 4*a*b + 22*a*b*d - 12*a*b*d^2 + 10*a*b*c +
        32*a*b*c*d + 4*a*b*c^2 + 17*a*b^2 + 30*a*b^2*d + 10*a*b^2*c + 3*a^2 + 11*a^2*d - 16*a^2*d^2
        - 1*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 3*a^2*b + 6*a^2*b*d + 6*a^2*b*c + 12*a^2*b^2 + 5*a^3 +
        6*a^3*d + 2*a^3*c + 2*a^4
  obtain ⟨ua, ha⟩ := evenDiff a
  let ka : ℤ := 1
  obtain ⟨ub, hb⟩ := evenDiff b
  let kb : ℤ := 1
  obtain ⟨uc, hc⟩ := evenDiff c
  let kc : ℤ := 1
  obtain ⟨ud, hd⟩ := evenDiff d
  let kd : ℤ := 1
  have he : H (2*a+1) (2*b) (2*c+1) (2*d) =
      8*p + 6 + 4 * (a^2-a) * ka + 4 * (b^2-b) * kb + 4 * (c^2-c) * kc + 4 * (d^2-d) * kd := by
    unfold H p ka kb kc kd
    ring
  rw [ha, hb, hc, hd] at he
  rw [show 4 * (2*ua) * ka = 8 * (ua * ka) by ring] at he
  rw [show 4 * (2*ub) * kb = 8 * (ub * kb) by ring] at he
  rw [show 4 * (2*uc) * kc = 8 * (uc * kc) by ring] at he
  rw [show 4 * (2*ud) * kd = 8 * (ud * kd) by ring] at he
  omega

private theorem cert1011 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b) (2*c+1) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -8 - 29*d - 36*d^2 + 4*d^3 + 24*d^4 - 15*c + 4*c*d + 28*c*d^2 - 32*c^2 - 12*c^2*d +
        16*c^2*d^2 - 20*c^3 - 8*c^4 + 22*b + 18*b*d - 120*b*d^2 - 120*b*d^3 + 66*b*c + 272*b*c*d +
        168*b*c*d^2 - 56*b*c^2 + 40*b*c^2*d - 56*b*c^3 + 28*b^2 + 52*b^2*d - 48*b^2*d^2 - 68*b^2*c +
        80*b^2*c*d - 128*b^2*c^2 - 8*b^3 + 120*b^3*d - 136*b^3*c + 40*b^4 - 16*a - 106*a*d -
        184*a*d^2 - 88*a*d^3 - 30*a*c - 16*a*c*d + 24*a*c*d^2 - 56*a*c^2 - 56*a*c^2*d - 8*a*c^3 +
        48*a*b + 40*a*b*d - 48*a*b*d^2 + 104*a*b*c + 128*a*b*c*d + 16*a*b*c^2 + 128*a*b^2 +
        120*a*b^2*d + 40*a*b^2*c + 20*a^2 - 20*a^2*d - 64*a^2*d^2 + 4*a^2*c + 16*a^2*c*d -
        16*a^2*c^2 + 24*a^2*b + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 + 32*a^3 + 24*a^3*d + 8*a^3*c +
        8*a^4
  have he : H (2*a+1) (2*b) (2*c+1) (2*d+1) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert1100 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b+1) (2*c) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 1 + 9*d - 10*d^2 - 26*d^3 + 6*d^4 - 2*c + 14*c*d + 24*c*d^2 - 8*c^2 - 2*c^2*d + 4*c^2*d^2 -
        8*c^3 - 2*c^4 + 8*b + 39*b*d - 18*b*d^2 - 30*b*d^3 - 19*b*c + 36*b*c*d + 42*b*c*d^2 -
        30*b*c^2 + 10*b*c^2*d - 14*b*c^3 + 18*b^2 + 60*b^2*d - 12*b^2*d^2 - 46*b^2*c + 20*b^2*c*d -
        32*b^2*c^2 + 20*b^3 + 30*b^3*d - 34*b^3*c + 10*b^4 + 4*a + 15*a*d - 22*a*d^2 - 22*a*d^3 +
        7*a*c + 20*a*c*d + 6*a*c*d^2 - 2*a*c^2 - 14*a*c^2*d - 2*a*c^3 + 12*a*b + 36*a*b*d -
        12*a*b*d^2 + 16*a*b*c + 32*a*b*c*d + 4*a*b*c^2 + 12*a*b^2 + 30*a*b^2*d + 10*a*b^2*c + 6*a^2
        + 12*a^2*d - 16*a^2*d^2 + 6*a^2*c + 4*a^2*c*d - 4*a^2*c^2 + 12*a^2*b + 6*a^2*b*d + 6*a^2*b*c
        + 12*a^2*b^2 + 4*a^3 + 6*a^3*d + 2*a^3*c + 2*a^4
  have he : H (2*a+1) (2*b+1) (2*c) (2*d) =
      8*p + 4 := by
    unfold H p
    ring
  omega

private theorem cert1101 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b+1) (2*c) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 2 - 70*d - 160*d^2 - 56*d^3 + 24*d^4 + 44*c + 152*c*d + 96*c*d^2 - 32*c^2 + 8*c^2*d +
        16*c^2*d^2 - 32*c^3 - 8*c^4 + 77*b - 6*b*d - 252*b*d^2 - 120*b*d^3 + 38*b*c + 312*b*c*d +
        168*b*c*d^2 - 100*b*c^2 + 40*b*c^2*d - 56*b*c^3 + 180*b^2 + 192*b^2*d - 48*b^2*d^2 -
        144*b^2*c + 80*b^2*c*d - 128*b^2*c^2 + 140*b^3 + 120*b^3*d - 136*b^3*c + 40*b^4 + 13*a -
        94*a*d - 220*a*d^2 - 88*a*d^3 + 74*a*c + 104*a*c*d + 24*a*c*d^2 - 36*a*c^2 - 56*a*c^2*d -
        8*a*c^3 + 108*a*b + 96*a*b*d - 48*a*b*d^2 + 128*a*b*c + 128*a*b*c*d + 16*a*b*c^2 + 108*a*b^2
        + 120*a*b^2*d + 40*a*b^2*c + 32*a^2 - 16*a^2*d - 64*a^2*d^2 + 32*a^2*c + 16*a^2*c*d -
        16*a^2*c^2 + 60*a^2*b + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 + 28*a^3 + 24*a^3*d + 8*a^3*c +
        8*a^4
  have he : H (2*a+1) (2*b+1) (2*c) (2*d+1) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert1110 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b+1) (2*c+1) (2*d) := by
  rintro ⟨w, hw⟩
  let p : ℤ := -11 + 62*d + 12*d^2 - 104*d^3 + 24*d^4 - 68*c + 48*c*d + 112*c*d^2 - 92*c^2 - 8*c^2*d +
        16*c^2*d^2 - 48*c^3 - 8*c^4 - 43*b + 238*b*d + 12*b*d^2 - 120*b*d^3 - 238*b*c + 184*b*c*d +
        168*b*c*d^2 - 204*b*c^2 + 40*b*c^2*d - 56*b*c^3 - 52*b^2 + 280*b^2*d - 48*b^2*d^2 -
        312*b^2*c + 80*b^2*c*d - 128*b^2*c^2 + 12*b^3 + 120*b^3*d - 136*b^3*c + 40*b^4 + 27*a +
        86*a*d - 76*a*d^2 - 88*a*d^3 + 14*a*c + 24*a*c*d + 24*a*c*d^2 - 20*a*c^2 - 56*a*c^2*d -
        8*a*c^3 + 84*a*b + 208*a*b*d - 48*a*b*d^2 + 80*a*b*c + 128*a*b*c*d + 16*a*b*c^2 + 68*a*b^2 +
        120*a*b^2*d + 40*a*b^2*c + 32*a^2 + 56*a^2*d - 64*a^2*d^2 + 8*a^2*c + 16*a^2*c*d -
        16*a^2*c^2 + 60*a^2*b + 24*a^2*b*d + 24*a^2*b*c + 48*a^2*b^2 + 20*a^3 + 24*a^3*d + 8*a^3*c +
        8*a^4
  have he : H (2*a+1) (2*b+1) (2*c+1) (2*d) =
      2*p + 1 := by
    unfold H p
    ring
  omega

private theorem cert1111 (a b c d : ℤ) : ¬ 32 ∣ H (2*a+1) (2*b+1) (2*c+1) (2*d+1) := by
  rintro ⟨w, hw⟩
  let p : ℤ := 2*d - 7*d^2 - 4*d^3 + 1*d^4 + 10*c*d + 7*c*d^2 - 6*c^2 + 1*c^2*d^2 - 3*c^3 - 1*c^4 + 5*b +
        12*b*d - 11*b*d^2 - 8*b*d^3 - 5*b*c + 23*b*c*d + 10*b*c*d^2 - 12*b*c^2 + 2*b*c^2*d - 4*b*c^3
        + 5*b^2 + 14*b^2*d - 3*b^2*d^2 - 17*b^2*c + 5*b^2*c*d - 8*b^2*c^2 + 4*b^3 + 7*b^3*d -
        9*b^3*c + 2*b^4 + 3*a - 2*a*d - 13*a*d^2 - 6*a*d^3 + 3*a*c + 4*a*c*d + 1*a*c*d^2 - 3*a*c^2 -
        4*a*c^2*d - 1*a*c^3 + 11*a*b + 11*a*b*d - 3*a*b*d^2 + 10*a*b*c + 8*a*b*c*d + 1*a*b*c^2 +
        8*a*b^2 + 7*a*b^2*d + 2*a*b^2*c + 3*a^2 - 1*a^2*d - 4*a^2*d^2 + 1*a^2*c + 1*a^2*c*d -
        1*a^2*c^2 + 4*a^2*b + 1*a^2*b*d + 1*a^2*b*c + 3*a^2*b^2 + 2*a^3 + 1*a^3*d
  obtain ⟨ua, ha⟩ := evenDiff a
  let ka : ℤ := 1 + 2*d + 1*c + 1*b + 1*b*d + 1*b*c + 1*a + 1*a*d + 1*a*c + 1*a^2
  obtain ⟨ub, hb⟩ := evenDiff b
  let kb : ℤ := 2 + 2*d + 1*c + 2*b + 1*b*d + 1*b*c + 1*b^2 + 1*a*d + 1*a*c
  obtain ⟨uc, hc⟩ := evenDiff c
  let kc : ℤ := 2 + 1*d + 1*c + 1*c^2 + 2*b + 1*b*d + 1*b*c + 1*a + 1*a*d + 1*a*c
  obtain ⟨ud, hd⟩ := evenDiff d
  let kd : ℤ := 3 + 2*d + 1*d^2 + 2*b + 1*b*d + 1*b*c + 1*a + 1*a*d + 1*a*c
  have he : H (2*a+1) (2*b+1) (2*c+1) (2*d+1) =
      32*p + 8*(3 - (a-b)^2 - (c-d)^2) + 16 * (a^2-a) * ka + 16 * (b^2-b) * kb + 16 * (c^2-c) * kc
        + 16 * (d^2-d) * kd := by
    unfold H p ka kb kc kd
    ring
  rw [ha, hb, hc, hd] at he
  rw [show 16 * (2*ua) * ka = 32 * (ua * ka) by ring] at he
  rw [show 16 * (2*ub) * kb = 32 * (ub * kb) by ring] at he
  rw [show 16 * (2*uc) * kc = 32 * (uc * kc) by ring] at he
  rw [show 16 * (2*ud) * kd = 32 * (ud * kd) by ring] at he
  have h₁ := sqModFour (a-b)
  have h₂ := sqModFour (c-d)
  omega

/-- All fifteen nonzero parity classes, with the all-odd case
handled modulo 32 rather than 16. -/
theorem mod32 (a b c d : ℤ) (h : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d)) :
    ¬ 32 ∣ H a b c d := by
  rcases bits a with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases bits b with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
    rcases bits c with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;>
    rcases bits d with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact (h ⟨⟨x,rfl⟩, ⟨y,rfl⟩, ⟨z,rfl⟩, ⟨t,rfl⟩⟩).elim
  · exact cert0001 x y z t
  · exact cert0010 x y z t
  · exact cert0011 x y z t
  · exact cert0100 x y z t
  · exact cert0101 x y z t
  · exact cert0110 x y z t
  · exact cert0111 x y z t
  · exact cert1000 x y z t
  · exact cert1001 x y z t
  · exact cert1010 x y z t
  · exact cert1011 x y z t
  · exact cert1100 x y z t
  · exact cert1101 x y z t
  · exact cert1110 x y z t
  · exact cert1111 x y z t

end FW.Mirror
