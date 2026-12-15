import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs70
open MvPolynomial NumberField
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def PolynomialRingsPolyNs (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def AbelianHeightsNs314 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvpoly_poly_le_lem_264 : PolynomialRingsPolyNs (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem PolynomialRingsPolyNs.mono (hf : PolynomialRingsPolyNs f n) (h : n ≤ n') : PolynomialRingsPolyNs f n' := ⟨hf.1, hf.2.trans h⟩
theorem PolynomialRingsPolyNs.mul (hf : PolynomialRingsPolyNs f n) (hg : PolynomialRingsPolyNs g n') : PolynomialRingsPolyNs (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem PolynomialRingsPolyNs.pow (hf : PolynomialRingsPolyNs f n) (e : ℕ) : PolynomialRingsPolyNs (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_poly_le_lem_264
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem PolynomialRingsPolyNs.IsMvpolyPolyCardExistsPred10 (hf : PolynomialRingsPolyNs f n) (h : n ≤ n') : AbelianHeightsNs314 f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem AbelianHeightsNs314.core_arithmetic_prop_lem_12 (hf : AbelianHeightsNs314 f n c) (hg : AbelianHeightsNs314 g n c') : AbelianHeightsNs314 (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem AbelianHeightsNs314.mono (hf : AbelianHeightsNs314 f n c) (h : c ≤ c') : AbelianHeightsNs314 f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

theorem finrank_abs_le_lem_4 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_le_lem_26 (x : 𝓞 F) : artinGaloisDef (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * logHeightFinrankDef_2 x := by
  unfold artinGaloisDef logHeightFinrankDef_2
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_abs_le_lem_4 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end Arithmetic2.WittSubspaceNs70
