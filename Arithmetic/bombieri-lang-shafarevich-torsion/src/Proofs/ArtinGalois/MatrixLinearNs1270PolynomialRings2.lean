import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearNs2716
import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
import Proofs.ArtinGalois.MatrixLinearNs1854MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 IntermediateField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs736 matrix_linear_eq_lem_3854 artin_galois_eq_lem_1596)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem polynomialRingsDef_2 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem matrix_eq_lem_1104 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} : TensorLiouvilleNs68 N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem artin_galois_exists_lem_306 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) : ∃ K, MatrixLinearNs2716 K ∧ combinatoricsGraphDef_32 A = combinatoricsGraphDef_32 B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := matrix_eq_lem_1104.1 h
  exact ⟨matrixMatrixDef_208 K, matrix_exists_lem_32 K, by rw [← matrix_eq_lem_1084]; exact matrix_eq_lem_642 _ _⟩
def IsArtinGaloisExistsPred186 (σ : ℂ ≃+* ℂ) (τ : ArtinGaloisNs1088 g) : Prop := ∃ (τ' : ArtinGaloisNs1088 g) (u : _) (γ : IsMultiplicativeSpectrumPoint g), SchemesCurvesNs244 σ τ τ' u ∧ arithmeticAction γ.1 τ' = τ

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (a1 : IsArtinGaloisExistsPred268) {σ : ℂ ≃+* ℂ} {τ : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (h : SchemesCurvesNs244 σ τ τ u) {α : AbelianHeightsNs14 g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → MatrixLinearNs2716 (α * combinatoricsGraphDef_32 (u N) * α⁻¹)) :
    IsArtinGaloisExistsPred186 σ (artinGaloisDef_1512 α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, core_arithmetic_eq_lem_15176, -⟩ := a1 M hM dvd_rfl σ _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := core_arithmetic_eq_lem_14802 l1 sqrtNormIntegralDef g σ τ τ τ' u v α hα h core_arithmetic_eq_lem_15176
  obtain ⟨w, -, hw⟩ := (core_arithmetic_iff_lem_432.1 core_arithmetic_eq_lem_15176).2.2.core_arithmetic_eq_lem_90 (schemesCurvesDef_320 l1 core_arithmetic_eq_lem_15176.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : MatrixLinearNs2716 δ := by
    obtain ⟨a, a0, norm_abs_le_lem_50⟩ := matrix_linear_ne_zero_of_matrix_lem_12 δ
    obtain ⟨b, matrix_linear_eq_lem_4104, surjDef_24⟩ := matrix_linear_ne_zero_of_matrix_lem_12 α⁻¹
    have MatrixLinearNs996 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ MatrixLinearNs996 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, h_norm_le_hyp_170, e1⟩ := artin_galois_exists_lem_306 (hc _ MatrixLinearNs996)
    obtain ⟨K', h_step_hyp_1732, e2⟩ := artin_galois_exists_lem_306 (matrix_zmod_iff_lem_18.2 (((rho _).map_mul _ _).trans ((hw _ MatrixLinearNs996).2.trans (rho _).map_one.symm)))
    rw [matrix_eq_lem_772, show combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 from matrix_eq_lem_88] at e2
    rw [matrix_eq_lem_772, matrix_eq_lem_772, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have coreArithmeticDef_610 : MatrixLinearNs2716 (combinatoricsGraphDef_32 (w (D * (N₀ * (a * b))))) := matrix_exists_lem_32 _
    generalize combinatoricsGraphDef_32 (v _) = x, combinatoricsGraphDef_32 (u _) = y, combinatoricsGraphDef_32 (w _) = x' at *
    have matrix_linear_eq_lem_9940 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have matrix_linear_eq_lem_662 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940]
    exact ((s.add (((norm_abs_le_lem_50.mul h_norm_le_hyp_170).mul surjDef_24).smul _)).mul coreArithmeticDef_610).core_arithmetic_prop_lem_12 ((norm_abs_le_lem_50.mul h_step_hyp_1732).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (matrix_linear_eq_of_matrix_lem_514 ?_)⟩, core_arithmetic_eq_lem_15176, ?_⟩
  · rw [matrix_eq_lem_2654, matrix_eq_lem_2654, matrix_abs_lt_lem_38]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(sqrtNormIntegralDef g).1, ← e]; exact ((((sqrtNormIntegralDef g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem finrank_eq_lem_66 {M : ℕ} {k : AlgClosureLoc10} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs846 M k τ) : PolynomialRingsDegreesNs ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem deg_ne_lem (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (g : ℕ) : ConvexMeasureNs412 fun M => ∃ C : ℕ, ∀ (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsArtinGaloisExistsPred186 σ τ) → ∃ k₁, ArtinGaloisNs846 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, matrix_linear_lt_lem_352⟩ := matrix_linear_lt_lem_352 g M 1 𝒯 b hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (polyIdealPrimeDef : CardStruct106) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (core_arithmetic_eq_lem_17688 : MatrixLinearNs2372.IsArtinGaloisEqPred1432) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsArtinGaloisExistsPred186 σ τ) →
      CoreArithmeticNs236 𝔩 τ → 𝔩 ≤ MatrixLinearNs2372.submoduleDef_14 τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := matrix_linear_eq_lem_3854 (deg_ne_lem base matrix_linear_lt_lem_352 g) (core_arithmetic_eq_lem_17688 g)
  obtain ⟨⟨C, dg⟩, a, b, IsCoreArithmeticLtPred24⟩ := H M hM dvd_rfl
  obtain ⟨e, polyIdealPrimeDef⟩ := polyIdealPrimeDef g
  obtain ⟨c, hc⟩ := polynomialRingsDef_2 (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := IsCoreArithmeticLtPred24 _ τ i.1 (finrank_eq_lem_66 i)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.2 τ i.1
  have n1 := ((val_fld_5530 g τ).2.1 _ h1).1
  have polynomial_rings_not_lem_24 := ((val_fld_5530 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → submoduleAbsDef x τ ⊆ submoduleAbsDef y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 τ) τ = submoduleAbsDef 𝔥 τ := ((((val_fld_3436 g _ τ polynomial_rings_not_lem_24).2.2.2.1 _ n1).2 (mono (log_sum_prod_exists_lem _ h1.2.2))).2 h2.le)
  obtain ⟨h_step_hyp_23472, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := (val_fld_3346 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (val_fld_3346 g h_step_hyp_23472 τ).2 polynomial_rings_le_lem_1078
  obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (val_fld_3346 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := polyIdealPrimeDef 𝔥 h_step_hyp_23472 τ N n1 polynomial_rings_le_lem_1078.1 matrix_linear_le_lem_2040 core_arithmetic_le_lem_2942 p1 h3
  obtain ⟨N₂, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := polyIdealPrimeDef h_step_hyp_23472 𝔩 τ N₁ polynomial_rings_le_lem_1078.1 t.1 (core_arithmetic_exists_lem_182 _ τ polynomial_rings_le_lem_1078.1 (by rw [core_arithmetic_le_lem_1400, ← w]; exact mono m))
    ((p2 _ τ polynomial_rings_not_lem_24 (by rw [core_arithmetic_le_lem_1400, w])).trans (log_sum_prod_exists_lem _ (((core_arithmetic_le_lem_2090 g).2.2.1 𝔩 _).2 t.1.2.2))) witt_subspace_eq_lem_336 r2
  refine ⟨N₂, matrix_linear_le_lem_238.trans (le_trans ?_ (hc _)), matrix_linear_le_lem_1950⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end PureShimura.MatrixLinearNs1270
