import Proofs.Mod32
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace FW.Mirror

theorem H_scale {R : Type} [CommRing R] (a b c d t : R) :
    H (t*a) (t*b) (t*c) (t*d) = t^4 * H a b c d := by
  unfold H
  ring

/-- Homogeneous descent. Any integral zero must be divisible by 2,
and division by 2 strictly decreases the size of a nonzero tuple. -/
theorem H_zero_int (a b c d : ℤ) (he : H a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  generalize hn : a.natAbs + b.natAbs + c.natAbs + d.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b c d with
  | ind n ih =>
    by_cases hn0 : n = 0
    · omega
    have hd : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
      by_contra h
      exact mod32 a b c d h (he.symm ▸ dvd_zero 32)
    obtain ⟨⟨x,rfl⟩, ⟨y,rfl⟩, ⟨z,rfl⟩, ⟨t,rfl⟩⟩ := hd
    rw [H_scale] at he
    have h' : H x y z t = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
    have hs : x.natAbs + y.natAbs + z.natAbs + t.natAbs < n := by
      simp only [Int.natAbs_mul, show (2:ℤ).natAbs = 2 by rfl] at hn
      omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ih _ hs x y z t h' rfl
    simp

/-- Clear all four denominators without a primitivity assumption. -/
theorem H_zero_rat (a b c d : ℚ) (he : H a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let m : ℚ := (a.den:ℚ) * b.den * c.den * d.den
  have hm : m ≠ 0 := by
    have := a.den_pos
    have := b.den_pos
    have := c.den_pos
    have := d.den_pos
    unfold m
    positivity
  let x : ℤ := a.num * b.den * c.den * d.den
  let y : ℤ := a.den * b.num * c.den * d.den
  let z : ℤ := (a.den:ℤ) * b.den * c.num * d.den
  let t : ℤ := (a.den:ℤ) * b.den * c.den * d.num
  have hx : m * a = (x:ℚ) := by unfold x m; push_cast; rw [← Rat.den_mul_eq_num]; ring
  have hy : m * b = (y:ℚ) := by unfold y m; push_cast; rw [← Rat.den_mul_eq_num]; ring
  have hz : m * c = (z:ℚ) := by unfold z m; push_cast; rw [← Rat.den_mul_eq_num]; ring
  have ht : m * d = (t:ℚ) := by unfold t m; push_cast; rw [← Rat.den_mul_eq_num]; ring
  have hi : H x y z t = 0 := by
    have hq : H (x:ℚ) (y:ℚ) (z:ℚ) (t:ℚ) = 0 := by
      rw [← hx, ← hy, ← hz, ← ht, H_scale, he, mul_zero]
    unfold H at hq ⊢
    exact_mod_cast hq
  obtain ⟨ex,ey,ez,et⟩ := H_zero_int x y z t hi
  rw [ex, Int.cast_zero] at hx
  rw [ey, Int.cast_zero] at hy
  rw [ez, Int.cast_zero] at hz
  rw [et, Int.cast_zero] at ht
  exact ⟨(mul_eq_zero.mp hx).resolve_left hm, (mul_eq_zero.mp hy).resolve_left hm,
    (mul_eq_zero.mp hz).resolve_left hm, (mul_eq_zero.mp ht).resolve_left hm⟩

private def det3 (a b c d e f g h i : ℚ) : ℚ :=
  a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)

/-- Laplace expansion along the first row. -/
def det4 (a b c d i j k l m n o p q r s t : ℚ) : ℚ :=
  a * det3 j k l n o p r s t - b * det3 i k l m o p q s t +
    c * det3 i j l m n p q r t - d * det3 i j k m n o q r s

set_option maxHeartbeats 2000000

private theorem det_kernel (a b c d i j k l m n o p q r s t e f g h : ℚ)
    (hD : det4 a b c d i j k l m n o p q r s t ≠ 0)
    (h1 : a*e + b*f + c*g + d*h = 0)
    (h2 : i*e + j*f + k*g + l*h = 0)
    (h3 : m*e + n*f + o*g + p*h = 0)
    (h4 : q*e + r*f + s*g + t*h = 0) :
    e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_eq_zero.mp (show det4 a b c d i j k l m n o p q r s t * e = 0 from ?_)).resolve_left hD
    unfold det4
    linear_combination (norm := (unfold det3; ring))
      (det3 j k l n o p r s t) * h1
      - (det3 b c d n o p r s t) * h2
      + (det3 b c d j k l r s t) * h3
      - (det3 b c d j k l n o p) * h4
  · apply (mul_eq_zero.mp (show det4 a b c d i j k l m n o p q r s t * f = 0 from ?_)).resolve_left hD
    unfold det4
    linear_combination (norm := (unfold det3; ring))
      - (det3 i k l m o p q s t) * h1
      + (det3 a c d m o p q s t) * h2
      - (det3 a c d i k l q s t) * h3
      + (det3 a c d i k l m o p) * h4
  · apply (mul_eq_zero.mp (show det4 a b c d i j k l m n o p q r s t * g = 0 from ?_)).resolve_left hD
    unfold det4
    linear_combination (norm := (unfold det3; ring))
      (det3 i j l m n p q r t) * h1
      - (det3 a b d m n p q r t) * h2
      + (det3 a b d i j l q r t) * h3
      - (det3 a b d i j l m n p) * h4
  · apply (mul_eq_zero.mp (show det4 a b c d i j k l m n o p q r s t * h = 0 from ?_)).resolve_left hD
    unfold det4
    linear_combination (norm := (unfold det3; ring))
      - (det3 i j k m n o q r s) * h1
      + (det3 a b c m n o q r s) * h2
      - (det3 a b c i j k q r s) * h3
      + (det3 a b c i j k m n o) * h4

/-- The formulas are (R₁+3R₂−5R₃)/8, R₂+R₃, R₃+R₄ and
(R₄+R₅)/4. The combinations are checked below on all four coordinates
at once by taking the scalar product with an arbitrary vector. -/
theorem determinant_formula (a b c d : ℚ) :
    det4 (a+d) (-3*b-c) b (-a-2*d)
      (-a) (5*b) c (3*d)
      (-a-d+3*b+c) (3*b+c+a+d) (c-b+a+5*d) (a+5*d+b-c)
      b a d c = H a b c d := by
  unfold det4 det3 H
  ring

def Kernel (a b c d e f g h : ℚ) : Prop :=
  3*a*e - 15*b*f + 5*c*g + 15*d*h = 0 ∧
  d*e + (2*b-c)*f + b*g + (-a-2*d)*h = 0 ∧
  (-a-d)*e + (3*b+c)*f + (c-b)*g + (a+5*d)*h = 0 ∧
  (3*b+c)*e + (a+d)*f + (a+5*d)*g + (b-c)*h = 0 ∧
  (b-c)*e + (3*a-d)*f + (-a-d)*g + (5*c-b)*h = 0

/-- Full column rank, stated as triviality of the rational kernel. -/
theorem full_columns (a b c d e f g h : ℚ)
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (hk : Kernel a b c d e f g h) :
    e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hk
  apply det_kernel (a+d) (-3*b-c) b (-a-2*d)
      (-a) (5*b) c (3*d)
      (-a-d+3*b+c) (3*b+c+a+d) (c-b+a+5*d) (a+5*d+b-c)
      b a d c e f g h
  · rw [determinant_formula]
    exact fun h => hn (H_zero_rat a b c d h)
  · linear_combination (1/8)*h₁ + (3/8)*h₂ - (5/8)*h₃
  · linear_combination h₂ + h₃
  · linear_combination h₃ + h₄
  · linear_combination (1/4)*h₄ + (1/4)*h₅

def G {R : Type} [CommRing R] (a b c d e f g h A B : R) : R :=
  (3-A*B)*(a+b*A)*(e+f*B) +
    (A-B)*((a+b*A)*(g+h*B)+(c+d*A)*(e+f*B)) +
    (5+A*B)*(c+d*A)*(g+h*B)

/-- Reduce the original product using (3-w)C=s and (3-w)C²=5+w. -/
theorem section_product {R : Type} [CommRing R] (a b c d e f g h A B C : R)
    (hc : (3-A*B)*C = A-B) (hq : (3-A*B)*C^2 = 5+A*B) :
    (3-A*B)*(a+b*A+c*C+d*A*C)*(e+f*B+g*C+h*B*C) = G a b c d e f g h A B := by
  unfold G
  linear_combination ((a+b*A)*(g+h*B)+(c+d*A)*(e+f*B))*hc + ((c+d*A)*(g+h*B))*hq

/-- Equality of bidegree (2,2) polynomials modulo the defining relation,
in the form obtained after reduction to a constant quotient. -/
def Mixed (a b c d e f g h k u v l : ℚ) : Prop :=
  ∀ A B : ℚ, G a b c d e f g h A B =
    -k*(A^2-B^2) + (u-v)*A*(1+B^2) + (u+v)*B*(1+A^2) + l*(A^2*B^2+A^2+B^2-15)

/-- Extract the five rows by finite differences. -/
theorem mixed_kernel (a b c d e f g h k u v l : ℚ) (hm : Mixed a b c d e f g h k u v l) :
    Kernel a b c d e f g h := by
  unfold Mixed G at hm
  have h₀ := hm 0 0
  have h₁ := hm 1 0
  have h₂ := hm (-1) 0
  have h₃ := hm 0 1
  have h₄ := hm 0 (-1)
  have h₅ := hm 1 1
  have h₆ := hm 1 (-1)
  have h₇ := hm (-1) 1
  have h₈ := hm (-1) (-1)
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination 16*h₀ - 15/2*(h₁+h₂+h₃+h₄) + 15/4*(h₅+h₆+h₇+h₈)
  · linear_combination -4*h₀ + 3/2*(h₁+h₂+h₃+h₄) - 1/2*(h₅+h₆+h₇+h₈)
  · linear_combination (h₅-h₆-h₇+h₈)/4
  · linear_combination h₁-h₂ - (h₅+h₆-h₇-h₈)/4
  · linear_combination h₃-h₄ - (h₅-h₆+h₇-h₈)/4

theorem no_mixed_product (a b c d e f g h k u v l : ℚ)
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (hn' : ¬ (e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0)) :
    ¬ Mixed a b c d e f g h k u v l := by
  intro hm
  exact hn' (full_columns a b c d e f g h hn (mixed_kernel a b c d e f g h k u v l hm))

end FW.Mirror
