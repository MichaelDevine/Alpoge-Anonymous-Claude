import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1368
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def PolynomialRingsNs1260 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem PolynomialRingsNs1260.mono (h : PolynomialRingsNs1260 c f) (l : c ≤ c') : PolynomialRingsNs1260 c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : ContainsSpecialLinear R)
include B
theorem matrixLinearDef_1376 : PolynomialRingsNs1260 (A j R) fun x => x := PolynomialRingsNs1260.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
theorem suppCoeffSumDef_2 (h : a ≤ A j R) : PolynomialRingsNs1260 (A j R) fun _ => a := PolynomialRingsNs1260.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem submoduleAbsDef_2 : PolynomialRingsNs1260 (A j R) fun _ => 1 := by simpa using suppCoeffSumDef_2 B (a := 1) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
theorem core_arithmetic_eq_lem_192 : PolynomialRingsNs1260 (A j R) fun _ => 2 := suppCoeffSumDef_2 B (a := 2) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
theorem core_arithmetic_eq_lem_60 (p : PolynomialRingsNs1260 (A j R) f) (q : PolynomialRingsNs1260 (A j R) g) : PolynomialRingsNs1260 (A (j + 1) R) fun x => f x + g x := PolynomialRingsNs1260.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (ArtinGaloisNs2270.ad B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
theorem pm (p : PolynomialRingsNs1260 (A j R) f) (q : PolynomialRingsNs1260 (A j R) g) : PolynomialRingsNs1260 (A (j + 1) R) fun x => f x * g x := PolynomialRingsNs1260.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (ArtinGaloisNs2270.ad B le_rfl le_rfl)
theorem tensorPower (p : PolynomialRingsNs1260 (A j R) f) (h : a ≤ A j R) : PolynomialRingsNs1260 (A (j + 1) R) fun x => f x ^ a := PolynomialRingsNs1260.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B le_rfl h)
end PureShimuraBounds.MatrixLinearNs1368
