import Proofs.Force
import Proofs.Products
import Proofs.Matrix

noncomputable section
namespace FW.Pencil
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Module
variable {K : Type} [CommRing K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

private theorem cancel_s (A B : K) (hj : (1+A^2)*(1+B^2)=16)
    (k u v : ℚ) (hu : u ≠ 0) (ht : cut A B k u v = 0) (z : K)
    (hz : (A-B)*z = 0) : z = 0 := by
  have H : (A+B)^2 - (A-B)^2 = 4*(A*B) := by ring
  have hs : (A-B)^2 = (3-A*B)*(5+A*B) := by linear_combination hj
  have he : ι u*(1+A*B)*(A+B)*z = 0 := by
    unfold cut at ht
    simp only [map_add,map_sub] at ht
    linear_combination z*ht + (ι k*(A+B)+ι v*(1-A*B))*hz
  have ht1 : (1+A*B)*(A+B)*z = 0 := by
    calc
      _ = ι (u⁻¹)*(ι u*(1+A*B)*(A+B)*z) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      _ = 0 := by rw [he,mul_zero]
  have hr : (A+B)*z = 0 := by
    have hc : (16:K)*((A+B)*z) = 0 := by
      linear_combination (1+A*B)*ht1 + ((A+B)*(A-B))*hz - (A+B)*z*hs
    have h16 : ι (1/16)*(16:K) = 1 := by
      rw [← map_ofNat (algebraMap ℚ K), ← map_mul]
      norm_num
    simpa only [← mul_assoc,h16,one_mul,mul_zero] using congrArg (ι (1/16) * ·) hc
  have hw : A*B*z = 0 := by
    have hw' : (4:K)*(A*B*z) = 0 := by
      linear_combination (A+B)*hr - (A-B)*hz
    have h4 : ι (1/4)*(4:K) = 1 := by
      rw [← map_ofNat (algebraMap ℚ K), ← map_mul]
      norm_num
    simpa only [← mul_assoc,h4,one_mul,mul_zero] using congrArg (ι (1/4) * ·) hw'
  have h15 : ι (1/15)*(15:K) = 1 := by
      rw [← map_ofNat (algebraMap ℚ K), ← map_mul]
      norm_num
  have hz' : (15:K)*z = 0 := by
    linear_combination (A-B)*hz + (2+A*B)*hw - z*hs
  simpa only [← mul_assoc,h15,one_mul,mul_zero] using congrArg (ι (1/15) * ·) hz'

def mixRows (k u v a b c d e f g h j : ℚ) : Fin 8 → ℚ :=
  ![3*a*e+5*c*g+15*(-b*f+d*h),
    3*b*e+5*d*g+a*g+c*e-j*(u-v),
    3*a*f+5*c*h-a*g-c*e-j*(u+v),
    3*b*f+5*d*h-a*e+c*g-b*g-d*e+a*h+c*f,
    b*g+d*e+b*f-d*h+j*k,
    -a*h-c*f+b*f-d*h-j*k,
    -b*e+d*g+b*h+d*f-j*(u+v),
    -a*f+c*h-b*h-d*f-j*(u-v)]

def mixMap (k u v a b c d : ℚ) : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := mixRows k u v a b c d (x 0) (x 1) (x 2) (x 3) (x 4)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [mixRows] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [mixRows] <;> ring

private theorem mix_eval (A B : K) (hj : (1+A^2)*(1+B^2)=16) (k u v : ℚ)
    (hu : u ≠ 0) (ht : cut A B k u v = 0)
    (a b c d e f g h j : ℚ) (hd : twisted A B a b c d = 0) :
    ev A B (mixRows k u v a b c d e f g h j) = 0 := by
  unfold twisted at hd
  have hz : (A-B)*(ι a+ι b*A)+(5+A*B)*(ι c+ι d*A)=0 := by
    apply cancel_s A B hj k u v hu ht
    have h1 : (3-A*B)*((A-B)*(ι a+ι b*A)+(5+A*B)*(ι c+ι d*A)) = 0 := by
      linear_combination (A-B)*hd - (ι c+ι d*A)*hj
    apply cancel_s A B hj k u v hu ht
    linear_combination (5+A*B)*h1 + ((A-B)*(ι a+ι b*A)+(5+A*B)*(ι c+ι d*A))*hj
  unfold mixRows
  rw [ev8]
  unfold cut at ht
  simp only [map_add,map_mul,map_sub,map_neg,map_ofNat] at ht ⊢
  linear_combination (ι e + ι f*B)*hd + (ι g+ι h*B)*hz - ι j*ht + (ι b*ι f-ι d*ι h)*hj

private theorem mix_inj (k u v a b c d e f g h j : ℚ) (hu : u ≠ 0)
    (hn : nz a b c d) (he : mixRows k u v a b c d e f g h j = 0) :
    e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ j=0 := by
  unfold mixRows at he
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := components _ _ _ _ _ _ _ _ he
  have hm : Mirror.Mixed a b c d e f g h (j*k) (j*u) (j*v) (-b*f+d*h) := by
    intro A B
    unfold Mirror.G
    linear_combination r1 + A*r2 + B*r3 + A*B*r4 + A^2*r5 + B^2*r6 + A^2*B*r7 + A*B^2*r8
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Mirror.full_columns _ _ _ _ _ _ _ _ hn
    (Mirror.mixed_kernel _ _ _ _ _ _ _ _ _ _ _ _ hm)
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  apply mul_right_cancel₀ hu
  linear_combination -(r2+r3)/2

theorem no_twisted [Module.Finite ℚ K] (hr : finrank ℚ K = 4)
    (A B : K) (hj : (1+A^2)*(1+B^2)=16)
    (hs : Submodule.span ℚ (Set.range (word A B)) = ⊤)
    (k u v : ℚ) (hu : u ≠ 0) (ht : cut A B k u v = 0) : ¬ Dep (twisted A B) := by
  rintro ⟨a,b,c,d,hn,hd⟩
  obtain ⟨x,hx,hy⟩ := force hr A B hs (mixMap k u v a b c d)
    (fun x => mix_eval A B hj k u v hu ht a b c d (x 0) (x 1) (x 2) (x 3) (x 4) hd)
  obtain ⟨h1,h2,h3,h4,h5⟩ := mix_inj k u v a b c d (x 0) (x 1) (x 2) (x 3) (x 4) hu hn hy
  exact hx (vector_zero x h1 h2 h3 h4 h5)
end FW.Pencil
