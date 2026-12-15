import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs1462

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem det_val_le_of_matrix_lem_4 (b : Valuation Ω ℝ≥0) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω) :
    b M.det ≤ ∏ i, Finset.univ.sup fun j => b (M i j) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Valuation.map_sum_le b fun σ _ => ?_
  have hs : b (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) = b (∏ i, M.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, Valuation.map_neg]
  rw [hs, map_prod]
  exact Finset.prod_le_prod fun i _ =>
    Finset.le_sup (f := fun j => b (M i j)) (Finset.mem_univ (σ i))

theorem det_exists_lem_36 {m n : ℕ} (G : Matrix (Fin m) (Fin n) Ω)
    (hG : ∀ v : Fin m → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0) :
    ∃ S : Fin m → Fin n, (G.submatrix id S).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ :=
    exists_linearIndependent' Ω (fun k i => G i k : Fin n → Fin m → Ω)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have h_mem_hyp_1406 : ∀ v : Fin m → Ω, (∀ j, ∑ i, v i * G i (a j) = 0) → v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    refine hG v fun k => ?_
    let φ : (Fin m → Ω) →ₗ[Ω] Ω := ∑ i, v i • LinearMap.proj i
    have hφ : ∀ c, φ c = ∑ i, v i * c i := fun c => by simp [φ]
    have hle : Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, Function.comp_apply]
      exact core_arithmetic_eq_lem_15176 j
    have hk : (fun i => G i k) ∈
        Submodule.span Ω (Set.range ((fun k i => G i k : Fin n → Fin m → Ω) ∘ a)) := by
      rw [h_mem_hyp_2074]; exact Submodule.subset_span ⟨k, rfl⟩
    have := hle hk
    rwa [LinearMap.mem_ker, hφ] at this
  have hrows : LinearIndependent Ω (fun i (j : κ) => G i (a j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v core_arithmetic_eq_lem_15176 i
    refine congrFun (h_mem_hyp_1406 v fun j => ?_) i
    have := congrFun core_arithmetic_eq_lem_15176 j
    simpa [Finset.sum_apply] using this
  have h1 := hrows.fintype_card_le_finrank
  have h2 := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h1 h2
  let σ : Fin m ≃ κ := (Fintype.equivFinOfCardEq (le_antisymm h2 h1)).symm
  refine ⟨a ∘ σ, fun hd => ?_⟩
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  refine abs_sum_le_lem_246 (h_mem_hyp_1406 v fun j => ?_)
  have := congrFun core_arithmetic_eq_lem_15176 (σ.symm j)
  simpa [Matrix.vecMul, dotProduct] using this

theorem sum_le_of_lin_indep_submodule_lem_2 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (he : LinearIndependent Ω e) (hL : AbelianHeightsNs22 b ν (Submodule.span Ω (Set.range e))) :
    ∃ M : ℝ≥0, ∀ a : Fin n → Ω,
      Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k) := by
  obtain ⟨s, d, hd, h_step_hyp_2712⟩ := hL
  have hP : ∀ i, ∃ P : Fin n → Ω, ∑ k, P k • e k = d i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp
      (by rw [← hd]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hP
  refine ⟨Finset.univ.sup fun integrable_deriv_eq_of_cont_lem : Fin s × Fin n => b (P integrable_deriv_eq_of_cont_lem.1 integrable_deriv_eq_of_cont_lem.2), fun a => ?_⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin s → Ω, ∑ i, a' i • d i = ∑ k, a k • e k :=
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (by
      rw [hd]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hsum : ∑ i, a' i • d i = ∑ k, (∑ i, a' i * P i k) • e k := by
    simp_rw [← hP, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have h_step_hyp_46074 : ∀ k, a k = ∑ i, a' i * P i k := by
    have := Fintype.linearIndependent_iff.mp he (fun k => a k - ∑ i, a' i * P i k) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, ha', sub_self])
    exact fun k => sub_eq_zero.mp (this k)
  rw [← ha', h_step_hyp_2712 a']
  refine Finset.sup_le fun k _ => ?_
  rw [h_step_hyp_46074 k]
  refine Valuation.map_sum_le b fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (Finset.le_sup (f := fun integrable_deriv_eq_of_cont_lem : Fin s × Fin n => b (P integrable_deriv_eq_of_cont_lem.1 integrable_deriv_eq_of_cont_lem.2))
    (Finset.mem_univ (i, k))) (Finset.le_sup (f := fun i => b (a' i)) (Finset.mem_univ i))
    zero_le zero_le

def IsSumLePred98 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) : ℝ≥0 :=
  max 1 (⨆ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k))

theorem sum_le_lem_1026 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {n : ℕ} (e : Fin n → V) (M : ℝ≥0)
    (hM : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ M * ν (∑ k, a k • e k))
    (a : Fin n → Ω) :
    Finset.univ.sup (fun k => b (a k)) ≤ IsSumLePred98 b ν e * ν (∑ k, a k • e k) := by
  have hbdd : BddAbove (Set.range fun a : Fin n → Ω =>
      Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases h0 : ν (∑ k, a k • e k) = 0
    · simp [h0]
    · exact (div_le_iff₀ (pos_iff_ne_zero.mpr h0)).mpr (hM a)
  by_cases h0 : ν (∑ k, a k • e k) = 0
  · have := hM a
    rw [h0, mul_zero] at this
    rw [h0, mul_zero]
    exact this
  · calc Finset.univ.sup (fun k => b (a k))
        = Finset.univ.sup (fun k => b (a k)) / ν (∑ k, a k • e k) * ν (∑ k, a k • e k) :=
          (div_mul_cancel₀ _ h0).symm
      _ ≤ IsSumLePred98 b ν e * ν (∑ k, a k • e k) := by
        gcongr
        exact le_max_of_le_right (le_ciSup hbdd a)

theorem matrix_linear_eq_lem_11014 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {n : ℕ} {e : Fin n → V}
    (h_step_hyp_2712 : MatrixLinearNs1310 b ν e) : IsSumLePred98 b ν e = 1 := by
  refine max_eq_left (ciSup_le fun a => ?_)
  rw [h_step_hyp_2712 a]
  exact div_self_le_one _

theorem matrix_linear_eq_of_sum_lem_22 (b b' : Valuation Ω ℝ≥0) (ν ν' : V → ℝ≥0) {n : ℕ} (e : Fin n → V)
    (γ : Ω ≃ Ω) (hb : ∀ x, b' x = b (γ x))
    (hν : ∀ a : Fin n → Ω, ν' (∑ k, a k • e k) = ν (∑ k, γ (a k) • e k)) :
    IsSumLePred98 b' ν' e = IsSumLePred98 b ν e := by
  unfold IsSumLePred98
  congr 1
  have hs : Function.Surjective fun a : Fin n → Ω => fun k => γ (a k) :=
    fun c => ⟨fun k => γ.symm (c k), by simp⟩
  simp_rw [hb, hν]
  unfold iSup
  conv_rhs => rw [← hs.range_comp]
  rfl

theorem det_le_of_matrix_sum_lem (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) {m n : ℕ} (e : Fin n → V)
    (f : Fin m → V) (G : Matrix (Fin m) (Fin n) Ω) (hf : ∀ i, f i = ∑ k, G i k • e k)
    (S : Fin m → Fin n) (K : ℝ≥0) (hK0 : 0 < K)
    (hK : ∀ a : Fin n → Ω, Finset.univ.sup (fun k => b (a k)) ≤ K * ν (∑ k, a k • e k)) :
    b (G.submatrix id S).det ≤ K ^ m * convex_measure_eq_lem_7024 Ω ν f := by
  rw [← div_le_iff₀' (pow_pos hK0 m)]
  refine le_ciInf fun g => ?_
  rw [div_le_iff₀' (pow_pos hK0 m)]
  have hu : ∀ i, ∑ j, g.1 i j • f j = ∑ k, (g.1 * G) i k • e k := by
    intro i
    simp_rw [hf, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have diff_det_eq_of_matrix_lem_6 : (G.submatrix id S).det = ((g.1 * G).submatrix id S).det := by
    have : (g.1 * G).submatrix id S = g.1 * G.submatrix id S := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, Matrix.det_mul, g.2, one_mul]
  rw [diff_det_eq_of_matrix_lem_6]
  refine (det_val_le_of_matrix_lem_4 b _).trans ?_
  calc ∏ i, Finset.univ.sup (fun j => b (((g.1 * G).submatrix id S) i j))
      ≤ ∏ i, K * ν (∑ j, g.1 i j • f j) := Finset.prod_le_prod fun i _ => by
        rw [hu i]
        exact (Finset.sup_le fun j _ => Finset.le_sup (f := fun k => b ((g.1 * G) i k))
          (Finset.mem_univ (S j))).trans (hK fun k => (g.1 * G) i k)
    _ = K ^ m * ∏ i, ν (∑ j, g.1 i j • f j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem log_le_lem_1164 {x v K : ℝ≥0} {m n : ℕ} (hx : 0 < x) (hK : 1 ≤ K) (hmn : m ≤ n)
    (h : x ≤ K ^ m * v) : matrixLinearDef_900 v ≤ matrixLinearDef_900 x + n * Real.log K := by
  have hK0 : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) < v := by
    rcases (zero_le : 0 ≤ v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      exact absurd h (not_le.mpr hx)
    · exact_mod_cast h0
  have h1 : Real.log x ≤ m * Real.log K + Real.log v := by
    have := Real.log_le_log (by exact_mod_cast hx)
      (show (x : ℝ) ≤ (K : ℝ) ^ m * v by exact_mod_cast h)
    rwa [Real.log_mul (pow_pos hK0 m).ne' core_arithmetic_eq_lem_15176.ne', Real.log_pow] at this
  have h2 : (m : ℝ) * Real.log K ≤ n * Real.log K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Real.log_nonneg (by exact_mod_cast hK))
  unfold matrixLinearDef_900
  linarith

theorem submodule_eq_lem_458 (U : Submodule Ω V) [Module.Finite Ω U] :
    Submodule.span Ω (Set.range fun k => (Module.finBasis Ω U k : V)) = U := by
  have : (Set.range fun k => (Module.finBasis Ω U k : V)) =
      U.subtype '' Set.range (Module.finBasis Ω U) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, (Module.finBasis Ω U).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem lin_indep_eq_of_submodule_lem_2 (U : Submodule Ω V) [Module.Finite Ω U] :
    LinearIndependent Ω fun k => (Module.finBasis Ω U k : V) :=
  (Module.finBasis Ω U).linearIndependent.map' U.subtype U.ker_subtype

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem convex_measure_le_lem_610 (hM : ArtinGaloisStruct332 L t) {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ)
    (h : ∀ b, φ b ≤ ψ b) : integrable_integral_eq_of_tendsto_lem φ ≤ integrable_integral_eq_of_tendsto_lem ψ := by
  have hd : ConvexMeasureNs18 fun b => ψ b - φ b := hM.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have heq : ψ = φ + fun b => ψ b - φ b := by funext b; simp
  rw [heq, hM.val_fld_2324.add _ _ hφ hd]
  have := hM.val_fld_2324.nonneg _ hd (fun b => sub_nonneg.mpr (h b))
  linarith

end MatrixLinearNs1462

open Module MatrixLinearNs1462
open scoped NNReal

theorem matrix_linear_eq_lem_2630 : IsArtinGaloisEqPred2074 := by
  intro h_le_hyp_13532 hM hSub hB h_step_hyp_55636 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W hW
  have hML : ArtinGaloisStruct332 L t := hM L Ω t hb
  rcases isEmpty_or_nonempty (ArtinGaloisDefsNs6 L t) with hE | coeff_ne_zero_of_val_lem
  · refine ⟨0, fun W' _ => ?_⟩
    have h0 : ∀ U : Submodule Ω V, submoduleDef_78 ν U = 0 := by
      intro U
      have hp := hML.product 1 one_ne_zero
      unfold submoduleDef_78
      rw [← hp.2]
      congr 1
      funext b
      exact isEmptyElim b
    simp [h0]
  obtain ⟨matrix_linear_eq_lem_4104⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨s, d, hd, -⟩ := hW.1 matrix_linear_eq_lem_4104
  have h_finite_hyp_196 : FiniteDimensional Ω W := hd ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range d)
  let B := Module.finBasis Ω W
  let e : Fin (finrank Ω W) → V := fun k => (B k : V)
  have h_eq_hyp_1750 : Submodule.span Ω (Set.range e) = W := submodule_eq_lem_458 W
  have h_lin_indep_hyp_22 : LinearIndependent Ω e := lin_indep_eq_of_submodule_lem_2 W
  obtain ⟨-, -, ⟨N, log_height_finrank_le_lem_62⟩, h_step_hyp_2712⟩ :=
    hB L Ω t hb V V V ν (finrank Ω W) e (by rw [h_eq_hyp_1750]; exact hW) h_lin_indep_hyp_22
  let θ : ArtinGaloisDefsNs6 L t → ℝ := fun b => (finrank Ω W : ℝ) * Real.log (IsSumLePred98 b.1 (ν b) e)
  have hθ : ConvexMeasureNs18 θ := by
    refine ⟨⟨N, fun b b' hbb' => ?_⟩, ?_⟩
    · obtain ⟨γ, hγ⟩ := hML.conj N b b' hbb'
      simp only [θ]
      rw [matrix_linear_eq_of_sum_lem_22 b.1 b'.1 (ν b) (ν b') e γ.toEquiv hγ (log_height_finrank_le_lem_62 γ b b' hγ)]
    · obtain ⟨a, ha, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_2712
      exact ⟨a, ha, fun b hb1 => by simp [θ, matrix_linear_eq_lem_11014 (core_arithmetic_eq_lem_7230 b hb1)]⟩
  have hbound : ∀ W' ≤ W, submoduleDef_78 ν W' ≤ integrable_integral_eq_of_tendsto_lem θ := by
    intro W' hW'
    have h_finite_hyp_218 : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have hmn : finrank Ω W' ≤ finrank Ω W := Submodule.finrank_mono hW'
    let B' := Module.finBasis Ω W'
    let f : Fin (finrank Ω W') → V := fun i => (B' i : V)
    have h_submodule_hyp_8 : Submodule.span Ω (Set.range f) = W' := submodule_eq_lem_458 W'
    have h_lin_indep_hyp_64 : LinearIndependent Ω f := lin_indep_eq_of_submodule_lem_2 W'
    have h_nat_deg_eq_hyp_24 : MatrixLinearLocalNs ν W' := hSub L Ω t hb V V V ν W W' hW hW'
    obtain ⟨h_step_hyp_43340, h_nat_deg_le_hyp_6, -, -⟩ :=
      hB L Ω t hb V V V ν (finrank Ω W') f (by rw [h_submodule_hyp_8]; exact h_nat_deg_eq_hyp_24) h_lin_indep_hyp_64
    rw [h_submodule_hyp_8] at h_nat_deg_le_hyp_6
    have h_mem_hyp_3396 : ∀ i, f i ∈ W := fun i => hW' (B' i).2
    let G : Matrix (Fin (finrank Ω W')) (Fin (finrank Ω W)) Ω := fun i k => B.repr ⟨f i, h_mem_hyp_3396 i⟩ k
    have hG : ∀ i, f i = ∑ k, G i k • e k := by
      intro i
      have := congrArg Subtype.val (B.sum_repr ⟨f i, h_mem_hyp_3396 i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have h_inj_hyp_232 : ∀ v : Fin (finrank Ω W') → Ω, (∀ k, ∑ i, v i * G i k = 0) → v = 0 := by
      intro v core_arithmetic_eq_lem_15176
      have h0 : ∑ i, v i • f i = 0 := by
        simp_rw [hG, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, core_arithmetic_eq_lem_15176, zero_smul, Finset.sum_const_zero]
      funext i
      exact Fintype.linearIndependent_iff.mp h_lin_indep_hyp_64 v h0 i
    obtain ⟨S, hS⟩ := det_exists_lem_36 G h_inj_hyp_232
    have hp := hML.product _ hS
    have matrix_linear_exists_lem_288 : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) f) ≤ matrixLinearDef_900 (b.1 (G.submatrix id S).det) + θ b := by
      intro b
      obtain ⟨M, hM⟩ := sum_le_of_lin_indep_submodule_lem_2 b.1 (ν b) e h_lin_indep_hyp_22 (by rw [h_eq_hyp_1750]; exact hW.1 b)
      have hK1 : 1 ≤ IsSumLePred98 b.1 (ν b) e := le_max_left _ _
      exact log_le_lem_1164 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hS)) hK1 hmn
        (det_le_of_matrix_sum_lem b.1 (ν b) e f G hG S _ (zero_lt_one.trans_le hK1)
          (sum_le_lem_1026 b.1 (ν b) e M hM))
    have hsum : ConvexMeasureNs18 fun b => matrixLinearDef_900 (b.1 (G.submatrix id S).det) + θ b :=
      hML.map₂ (fun x y => x + y) _ _ (by simp) hp.1 hθ
    calc submoduleDef_78 ν W' = integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) f) := h_nat_deg_le_hyp_6
      _ ≤ integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (b.1 (G.submatrix id S).det) + θ b := convex_measure_le_lem_610 hML h_step_hyp_43340 hsum matrix_linear_exists_lem_288
      _ = integrable_integral_eq_of_tendsto_lem θ := by
        rw [show (fun b => matrixLinearDef_900 (b.1 (G.submatrix id S).det) + θ b) =
          (fun b => matrixLinearDef_900 (b.1 (G.submatrix id S).det)) + θ from rfl,
          hML.val_fld_2324.add _ _ hp.1 hθ, hp.2, zero_add]
  refine ⟨max 0 (integrable_integral_eq_of_tendsto_lem θ - submoduleDef_78 ν W), fun W' hW' => ?_⟩
  have h_finite_hyp_218 : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
  rcases eq_or_lt_of_le (Submodule.finrank_mono hW') with h | h
  · have : W' = W := Submodule.eq_of_le_of_finrank_eq hW' h
    subst this
    simp
  · have h1 : (1 : ℝ) ≤ (finrank Ω W : ℝ) - finrank Ω W' := by
      have : ((finrank Ω W' + 1 : ℕ) : ℝ) ≤ (finrank Ω W : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    have h2 := hbound W' hW'
    have ha : 0 ≤ max 0 (integrable_integral_eq_of_tendsto_lem θ - submoduleDef_78 ν W) := le_max_left _ _
    have matrix_linear_eq_lem_2406 : integrable_integral_eq_of_tendsto_lem θ - submoduleDef_78 ν W ≤ max 0 (integrable_integral_eq_of_tendsto_lem θ - submoduleDef_78 ν W) := le_max_right _ _
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h1)]

end Arithmetic2.CoreArithmeticNs3662
