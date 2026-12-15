module
public import Proofs.CoreArithmetic.CorollariesAbs250Part2
public import Proofs.CoreArithmetic.CorollariesSumSumEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_mem_hyp_434 h_eq_zero_hyp_44 : ℕ → ℝ} {q : ℚ}

lemma matrix_linear_ne_zero_of_zmod_lem_8 (t : ZMod p) : absDef_250 t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [absDef_250] at this

private lemma matrix_det_zmod_eq_lem (t : ZMod p) : (absDef_250 t).det = t := by
  simp [absDef_250, Matrix.det_fin_two]

private lemma matrix_zmod_exists_lem_2 (k t : ZMod p) : matrixZmodMatrixDef_16 (k • absDef_250 t) (absDef_250 t) = 2 * k * t := by
  rw [matrixZmodMatrixDef_16, Matrix.trace_fin_two]
  simp [absDef_250, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma matrix_linear_ne_zero_of_matrix_zmod_lem (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • absDef_250 t) :
    matrixZmodMatrixDef_16 X (absDef_250 t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [matrix_zmod_exists_lem_2]
  exact mul_ne_zero (mul_ne_zero h2 core_arithmetic_exists_lem_758) ht

private lemma matrix_linear_eq_zero_of_det_zmod_lem_2 {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • absDef_250 t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, matrix_det_zmod_eq_lem, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma matrix_zmod_ne_zero_lem_2 {i n : ℕ} (h : i / 3 = n) : matrixZmodDef_18 i = n + 1 := by
  unfold matrixZmodDef_18
  omega

private lemma matrix_linear_eq_of_matrix_zmod_lem_4 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : CoreArithmeticNs2188 (absDef_250 t) i X)
    (hj : CoreArithmeticNs2188 (absDef_250 t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨h_step_hyp_55344, hX, h_le_hyp_14208⟩ | ⟨h_step_hyp_55344, hX, hk⟩ | ⟨h_step_hyp_55344, hX⟩ <;>
  rcases hj with ⟨h_step_hyp_19028, hY, h_step_hyp_23804⟩ | ⟨h_step_hyp_19028, hY, hk'⟩ | ⟨h_step_hyp_19028, hY⟩ <;>
  first
  | omega
  | exact absurd h_le_hyp_14208 (matrix_linear_ne_zero_of_matrix_zmod_lem hp ht hX hk')
  | exact absurd h_step_hyp_23804 (matrix_linear_ne_zero_of_matrix_zmod_lem hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma matrix_linear_eq_of_matrix_zmod_lem_38 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : CoreArithmeticNs2188 (absDef_250 t) i X) :
    wittSubspaceDef_850 h_mem_hyp_434 h_eq_zero_hyp_44 (absDef_250 t) X (matrixZmodDef_18 i) = matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44 i := by
  obtain ⟨-, h⟩ := h
  unfold wittSubspaceDef_850 matrixZmodDef_12
  rcases h with ⟨hi, hX, h_le_hyp_14208⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • absDef_250 t := fun hk => matrix_linear_ne_zero_of_matrix_zmod_lem hp ht hX hk h_le_hyp_14208
    rw [ite_eq_left h_le_hyp_14208, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (matrix_linear_ne_zero_of_matrix_zmod_lem hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • absDef_250 t :=
      ⟨0, (zero_smul _ _).symm⟩
    have h_le_hyp_14208 : matrixZmodMatrixDef_16 (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (absDef_250 t) = 0 := by simp [matrixZmodMatrixDef_16]
    rw [ite_eq_left h_le_hyp_14208, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma matrix_linear_eq_zero_of_matrix_det_lem_10 {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  val_fld_4140 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem submodule_has_sum_eq_of_matrix_zmod_lem (hp : p ≠ 2)
    (h_sum_hyp_218 : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) →
      ∃ G, CoreArithmeticNs1922 G (matrixDef_28 lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : IsMvpolyPolySuppEqZeroPred (absDef_250 t) h_mem_hyp_434 h_eq_zero_hyp_44) (hO : h_mem_hyp_434 0 = 1) (hq : h_eq_zero_hyp_44 0 = q)
    (f : Module.Dual ℚ (MatrixZmodStruct8 p)) :
    HasSum (fun i => matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44 i *
        (f (Submodule.Quotient.mk (matrixSumZmodDef_6 (absDef_250 t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (matrixDetSumDef q (absDef_250 t))) : ℝ)) := by
  classical
  obtain ⟨lam, h_step_hyp_50790⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p).mkQ, fun _ => rfl⟩
  have val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0 := fun P hP => by
    rw [h_step_hyp_50790, (Submodule.Quotient.mk_eq_zero (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := h_sum_hyp_218 lam val_fld_4140
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun mvpolyPolyProdDef_8 =>
    wittSubspaceDef_850 h_mem_hyp_434 h_eq_zero_hyp_44 (absDef_250 t) mvpolyPolyProdDef_8.2 mvpolyPolyProdDef_8.1 * (lam (Finsupp.single mvpolyPolyProdDef_8 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext mvpolyPolyProdDef_8
      simp [a, matrixDef_28]
  have hb : HasSum (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mvpolyPolyProdDef_8.1 = 0 then a mvpolyPolyProdDef_8 else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mvpolyPolyProdDef_8.1 = 0 then a mvpolyPolyProdDef_8 else 0)
        (∑ mvpolyPolyProdDef_8 ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if mvpolyPolyProdDef_8.1 = 0 then a mvpolyPolyProdDef_8 else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun mvpolyPolyProdDef_8 h_eq_hyp_2828 => ?_
      obtain ⟨m, X⟩ := mvpolyPolyProdDef_8
      have hm : m ≠ 0 := by
        rintro rfl
        simp at h_eq_hyp_2828
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mvpolyPolyProdDef_8.1 = 0 then 0 else a mvpolyPolyProdDef_8)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext mvpolyPolyProdDef_8
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | CoreArithmeticNs2188 (absDef_250 t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (matrixZmodDef_18 q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := matrix_linear_eq_of_matrix_zmod_lem_4 hp ht hi hj
    unfold matrixZmodDef_18 at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if mvpolyPolyProdDef_8.1 = 0 then 0 else a mvpolyPolyProdDef_8) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra coeff_ne_zero_of_val_lem
    apply hx
    have diff_det_eq_of_matrix_lem_6 : X.det = (m : ZMod p) := by
      by_contra hd
      apply coeff_ne_zero_of_val_lem
      simp [a, matrix_linear_eq_zero_of_matrix_det_lem_10 val_fld_4140 (Ne.symm hd)]
    have hw : matrixZmodMatrixDef_16 X (absDef_250 t) = 0 ∨ ∃ k : ZMod p, X = k • absDef_250 t := by
      by_contra hw
      rw [not_or] at hw
      apply coeff_ne_zero_of_val_lem
      simp only [a, wittSubspaceDef_850, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, matrixZmodDef_18 (3 * n + s) = n + 1 := fun s hs =>
      matrix_zmod_ne_zero_lem_2 (by omega)
    by_cases h_step_hyp_61424 : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), diff_det_eq_of_matrix_lem_6], Or.inr (Or.inr ⟨by omega, h_step_hyp_61424⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with h_le_hyp_14208 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), diff_det_eq_of_matrix_lem_6], Or.inl ⟨by omega, h_step_hyp_61424, h_le_hyp_14208⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), diff_det_eq_of_matrix_lem_6], Or.inr (Or.inl ⟨by omega, h_step_hyp_61424, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if mvpolyPolyProdDef_8.1 = 0 then 0 else a mvpolyPolyProdDef_8) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have h_step_hyp_26934 := hc.prod_fiberwise fun i => hasSum_fintype _
  convert h_step_hyp_26934 using 1
  · funext i
    rw [← h_step_hyp_50790]
    simp only [matrixSumZmodDef_6, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [matrixZmodDef_18] at hm
    · simp only [a]
      rw [matrix_linear_eq_of_matrix_zmod_lem_38 hp ht hX]
    · rfl
  · rw [← h_step_hyp_50790, zero_sub, neg_inj]
    simp only [matrixDetSumDef, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • absDef_250 t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [matrix_linear_eq_zero_of_det_zmod_lem_2 ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [wittSubspaceDef_850, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        matrix_linear_eq_zero_of_matrix_det_lem_10 val_fld_4140 (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end Corollaries
