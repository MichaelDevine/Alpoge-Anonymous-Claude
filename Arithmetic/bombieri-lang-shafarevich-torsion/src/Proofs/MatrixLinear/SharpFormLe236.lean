import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
import Proofs.SchemesCurves.SchemesCurvesNs950SchemesCurves952
import Proofs.MatrixLinear.SchemesCurvesNs950SumEq530

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesNs950 Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace MatrixLinearNs2812

private theorem val_le_lem_236 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem matrix_linear_ne_zero_lem_220 {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have h_step_hyp_17692 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_step_hyp_17692
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul h_step_hyp_17692]

private theorem polynomial_rings_ne_zero_lem_36 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.SchemesCurvesNs8}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsSchemesCurvesMemPred18 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem sum_mem_lem_590 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem matrix_linear_eq_lem_8788 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    matrixSumDef_8 (fun j => deriv_sum_eq_of_coeff_lem j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => deriv_sum_eq_of_coeff_lem.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • deriv_sum_eq_of_coeff_lem j := fun l => (deriv_sum_eq_of_coeff_lem.sum_repr (d l)).symm
  have h_step_hyp_39844 : C * Matrix.of (fun a i => deriv_sum_eq_of_coeff_lem a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sum_mem_lem_590] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases artin_galois_eq_lem_4524 : i = l
    · subst artin_galois_eq_lem_4524; simp
    · simp [artin_galois_eq_lem_4524, Ne.symm artin_galois_eq_lem_4524]
  have hinv : (Matrix.of fun a i => deriv_sum_eq_of_coeff_lem a (y i))⁻¹ = C := Matrix.inv_eq_left_inv h_step_hyp_39844
  unfold matrixSumDef_8
  rw [hinv, hsum l]

private theorem matrix_linear_eq_lem_13936 {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    schemesCurvesDef_680 δ L x = schemesCurvesDef_680 δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (schemesCurvesDef_680 δ L x) = δ' a (schemesCurvesDef_680 δ' L x)
    rw [ih, h]

private theorem matrix_linear_eq_lem_8170 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : abelianHeightsDef_608 δ u = matrix_linear_eq_lem_128 δ u / ∏ i, u i := by
  rw [← matrix_det_prod_eq_lem_50, ← Matrix.det_transpose]
  rfl

private theorem convex_measure_exists_lem_112 (hC : SchemesCurvesNs524) {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, SchemesCurvesSchemeNs O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    SchemesCurvesSchemeNs.schemes_curves_mem_lem_328 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.mvpolyPolyDef_1202 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem matrix_linear_mem_lem_1880 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) {i : Fin (q + 1)} {A : V.SchemesCurvesNs8} {m : ℕ} {f σ : V.K}
    (hf : A.IsSchemesCurvesMemPred18 (𝒜.U i) f) (hσ : A.AbelianHeightsNs520 m σ) (O : ValuationSubring V.K)
    (hO : SchemesCurvesSchemeNs O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.schemes_curves_mem_lem_328 (((𝒜.mvpolyPolyDef_1202 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.schemes_curves_ne_zero_lem_142 x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing x).mul_mem (hσ x) ((localRing x).pow_mem (hf x hx).2.1 m)

end MatrixLinearNs2812

open MatrixLinearNs2812 in
theorem matrix_linear_ne_zero_lem_526 : MatrixLinearNs2812 := by
  intro hC h_le_hyp_3118 hFE hCF hDF k _ _ V q s 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12
  refine ⟨convex_measure_exists_lem_112 hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => matrix_linear_mem_lem_1880 𝒜 hf hσ O hO⟩⟩
  have h_le_hyp_5262 : κ ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hκ
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, h_mem_hyp_2236, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • finrankSubmoduleMatrixDef 𝒜.τ) κ O hU
      (𝒜.mvpolyPolyDef_1202 i) hK hκ hO
    have sumDef_264 : κ⁻¹ * φ = c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) (𝒜.t i ∘ I) :=
      schemes_curves_prop_lem_952 hFE (h_le_hyp_3118 k V) deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hc
    obtain ⟨hc0, heq⟩ := matrix_linear_ne_zero_lem_220 h_le_hyp_5262 h_ne_zero_hyp_34 sumDef_264
    refine ⟨I, ?_⟩
    rw [show matrix_linear_eq_lem_128 deriv_sum_eq_of_coeff_lem (𝒜.t i ∘ I) = matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) (𝒜.t i ∘ I) from rfl, heq]
    exact val_le_lem_236 O h_mem_hyp_2236 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, h_mem_hyp_2236, hc⟩, hu, core_arithmetic_eq_lem_15176⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • finrankSubmoduleMatrixDef 𝒜.τ) κ h O hU (𝒜.mvpolyPolyDef_1202 i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have sumDef_264 : κ⁻¹ * φ = c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y :=
      schemes_curves_prop_lem_952 hFE (h_le_hyp_3118 k V) deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hc
    obtain ⟨hc0, h_step_hyp_60808⟩ := matrix_linear_ne_zero_lem_220 h_le_hyp_5262 h_ne_zero_hyp_34 sumDef_264
    have h_lt_hyp_170 : matrix_linear_eq_lem_128 d' u = matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      matrix_det_eq_lem_306 diff_deriv_eq_lem_12 d' u
    have hjm : matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      matrix_det_eq_lem_172 diff_deriv_eq_lem_12 d' hd'
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 d' u = matrix_linear_eq_lem_128 d u := rfl
    rw [h_step_hyp_5298] at h_lt_hyp_170
    have key : κ / φ * h * abelianHeightsDef_608 (fun j => deriv_sum_eq_of_coeff_lem j) u = (h * matrix_linear_eq_lem_128 d u / ∏ a, u a) * c⁻¹ := by
      rw [matrix_linear_eq_lem_8170, ← h_step_hyp_60808]
      linear_combination (-(κ / φ * h * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y))) * h_lt_hyp_170
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact matrix_linear_eq_lem_13936 (fun l x => by rw [matrix_linear_eq_lem_8788 deriv_sum_eq_of_coeff_lem d' hd' l]; rfl) L h
    · rw [show abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem u = abelianHeightsDef_608 (fun j => deriv_sum_eq_of_coeff_lem j) u from rfl, key, map_mul]
      exact one_le_mul core_arithmetic_eq_lem_15176 (val_le_lem_236 O h_mem_hyp_2236 hc0)

end Arithmetic2.V.SharpForm
