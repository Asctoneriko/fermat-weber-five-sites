import Definitions
import Mathlib.Tactic.LinearCombination

/-!
The rows of M = x² I - x [[b,d],[f,h]] - [[a,c],[e,g]] give relations on (1,B).
Multiplication by (1+x²)B acts by R = [[0,1+x²],[15-x²,0]].
Comparing degree 3 and 2 in M R = N M gives
N = [[p*x+r, x²+q*x+s],[-x²+q*x+t, -p*x-r]].
The remaining eight equations are the coefficients of the remainder.
-/

noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def EZero : Prop := ∀ x y : ℚ, y^2 = x*(x^2-7*x+16) → x = 0 ∨ x = 4

theorem pencil_cases (HE : EZero) (a b c d e f g h p q r s t : ℚ)
    (h0 : p = f+d)
    (h1 : q = h-b)
    (h2 : r = e+c+p*b+q*f)
    (h3 : s = 1+g-a+p*d+q*h)
    (h4 : t = 15+g-a+q*b-p*f)
    (h5 : a*r + e*s - 15*c = 0)
    (h6 : c*r + g*s - a = 0)
    (h7 : a*t - e*r - 15*g = 0)
    (h8 : c*t - g*r - e = 0)
    (h9 : b*r + f*s + a*p + e*q - 15*d = 0)
    (h10 : d*r + h*s + c*p + g*q - b = 0)
    (h11 : b*t - f*r + a*q - e*p - 15*h = 0)
    (h12 : d*t - h*r + c*q - g*p - f = 0) :
    c*h-d*(g+1) = 0 ∨
    (3-a-3*d)*(3-f-g)-(b+c)*(e+3*h) = 0 ∨
    (3-a+3*d)*(-3-f+g)-(b-c)*(e-3*h) = 0 := by
  have hd : 2*p*r+q*(s+t)=0 := by
    linear_combination (r + b*p) * h0 +
      (s + b*q + 15) * h1 +
      (p) * h2 +
      (-b) * h3 +
      (q + b) * h4 +
      (1) * h10 +
      (-1) * h11
  have hc : r^2+s*t=15 := by
    subst r s t
    subst p q
    linear_combination b*hd - h7 + h6 - (f+d)*h9 - (h-b)*h11
  have hl : s-t = p^2+q^2-14 := by
    linear_combination h3 - h4 - p*h0 - q*h1
  let L := p^2+q^2
  have hw : (p*(s+t)-2*q*r)^2 = L*(L^2-28*L+256) := by
    unfold L
    linear_combination (4*(p^2+q^2))*hc - (2*p*r+q*(s+t))*hd +
      (p^2+q^2)*(s-t+(p^2+q^2-14))*hl
  have hm := HE (L/4) ((p*(s+t)-2*q*r)/8) (by linear_combination hw/64)
  rcases hm with hx | hx
  · left
    unfold L at hx
    have h13 : p = 0 := by nlinarith [sq_nonneg q]
    have h14 : q = 0 := by nlinarith [sq_nonneg p]
    linear_combination (-1/16*g + 1/8*a + 1/16) * h0 +
      (1/16*e + 1/16*r) * h1 +
      (-1/16*h) * h2 +
      (1/16*f) * h3 +
      (1/8*d) * h4 +
      (-1/16*f) * h6 +
      (1/16*b) * h8 +
      (-1/16 + 1/16*g) * h9 +
      (-1/16*c) * h11 +
      (-1/8) * h12 +
      (-1/16*d*f - 1/16*b*h - 1/16*g - 1/16*c*e - 1/16*a*g - 1/16*a - 1/16) * h13 +
      (-1/16*r + 1/8*c + 1/8*b*d - 1/16*e*g + 1/16*a*c) * h14
  right
  have h13 : p^2+q^2-16 = 0 := by unfold L at hx; linarith
  have hv : (p*(s+t)-2*q*r)^2 = 32^2 := by
    rw [hw, show L = 16 by linarith]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with he | he
  · left
    have h14 : r + q = 0 := by
      linear_combination (p*hd - q*he - 2*r*h13)/32
    have h15 : s-1-p = 0 := by
      linear_combination (q*hd + p*he - (s+t)*h13)/32 + (hl+h13)/2
    have h16 : t+1-p = 0 := by linear_combination h15-hl-h13
    linear_combination (-15/4*d + 3/16*e*q + 3/16*b*r + 3/16*a*p + 3/16*a*t - 33/16*g + 15/16*g*p + 15/16*d*s - 15/16*c*q - 15/16*s - 15/8*a + 3/2) * h0 +
      (3/16*b*s - 3/16*a*r - 3/16*r - 3/4*e + 51/16*c - 15/16*d*r + 15/16*b) * h1 +
      (3/4*h + 3/8*b + 3/16*q + 15/16*c) * h2 +
      (-3/4*f + 15/16*s - 15/16*d - 15/16) * h3 +
      (3/16*s + 3/16*a - 3/16*p + 15/16*g - 3/4) * h4 +
      (-3/16*h - 3/16*r - 1/16*c + 3/16*b) * h5 +
      (3/16*a + 1/8*f - 3/4 + 15/16*d) * h6 +
      (3/16*d + 3/16*f - 3/16*s - 1/16*g + 3/8) * h7 +
      (-1/8*b) * h8 +
      (3/16*d - 1/8*g - 3/16*p + 9/16) * h9 +
      (3/16*e + 15/16*b + 15/16*q) * h10 +
      (1/8*c + 3/16*b) * h11 +
      (3/16*f - 15/16*g) * h13 +
      (-1/8*a*c + 3/8*b*f + 3/16*e*f + 3/16*a*r - 3*c - 1/16*e*g - 15/16*d*h - 15/16*c*d - 15/16*h - 3/4*b + 3/8*e) * h14 +
      (3/4*d*f - 3/16*a*g - 15/16*g - 3/4*b*h - 3/16*b*b + 3/16*a*t - 3/16*t - 15/16*d*g + 15/16*d*d - 15/16*s + 1/16*c*e - 3/16*b*e - 3/4*f - 9/8*a + 15/4) * h15 +
      (1/16*a*g - 15/16*g - 3/16*b*b + 9/16 - 3/8*a) * h16
  · right
    have h14 : r - q = 0 := by
      linear_combination (p*hd - q*he - 2*r*h13)/32
    have h15 : s-1+p = 0 := by
      linear_combination (q*hd + p*he - (s+t)*h13)/32 + (hl+h13)/2
    have h16 : t+1+p = 0 := by linear_combination h15-hl-h13
    linear_combination (15/4*d - 3/16*e*q - 3/16*b*r - 3/16*a*p + 3/16*a*t - 33/16*g - 15/16*g*p - 15/16*d*s + 15/16*c*q - 15/16*s - 15/8*a + 3/2) * h0 +
      (-3/16*b*s - 3/16*a*r - 3/16*r - 3/4*e + 51/16*c + 15/16*d*r - 15/16*b) * h1 +
      (3/4*h + 3/8*b + 3/16*q - 15/16*c) * h2 +
      (-3/4*f - 15/16*s - 15/16*d + 15/16) * h3 +
      (-3/16*s - 3/16*a - 3/16*p - 15/16*g + 3/4) * h4 +
      (-3/16*h + 3/16*r + 1/16*c + 3/16*b) * h5 +
      (-3/16*a + 1/8*f + 3/4 + 15/16*d) * h6 +
      (3/16*d + 3/16*f + 3/16*s + 1/16*g - 3/8) * h7 +
      (-1/8*b) * h8 +
      (-3/16*d - 1/8*g + 3/16*p + 9/16) * h9 +
      (3/16*e - 15/16*b - 15/16*q) * h10 +
      (1/8*c - 3/16*b) * h11 +
      (3/16*f + 15/16*g) * h13 +
      (1/8*a*c - 3/8*b*f + 3/16*e*f - 3/16*a*r + 3*c + 1/16*e*g + 15/16*d*h - 15/16*c*d - 15/16*h - 3/4*b - 3/8*e) * h14 +
      (-3/4*d*f + 3/16*a*g + 15/16*g + 3/4*b*h + 3/16*b*b - 3/16*a*t + 3/16*t - 15/16*d*g - 15/16*d*d + 15/16*s - 1/16*c*e - 3/16*b*e - 3/4*f + 9/8*a - 15/4) * h15 +
      (-1/16*a*g + 15/16*g + 3/16*b*b - 9/16 + 3/8*a) * h16

end FW.Pencil
