import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceNs1120
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem prod_eq_lem_98 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    finrankSubmoduleMatrixDef (fun a => c a • u a) = (∏ a, c a) • finrankSubmoduleMatrixDef u := by
  funext I
  simp only [finrankSubmoduleMatrixDef, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem det_sum_eq_of_matrix_lem_28 {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    finrankSubmoduleMatrixDef (fun b => ∑ a, P a b • u a) = P.det • finrankSubmoduleMatrixDef u := by
  funext I
  simp only [finrankSubmoduleMatrixDef, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (matrixDef_912 n s I a)) =
      (Matrix.of fun a b => u b (matrixDef_912 n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem prod_eq_lem_16 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    submoduleDef_114 (fun r => m r • L r) J = (∏ a, m (J a)) • submoduleDef_114 L J :=
  prod_eq_lem_98 (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem matrix_linear_eq_lem_12480 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    submoduleDef_86 (fun r => m r • L r) om = submoduleDef_86 L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext matrix_linear_mem_lem_1432
  show (∀ J : Fin k → Fin R, submoduleDef_114 (fun r => m r • L r) J ⬝ᵥ om = 0 →
      submoduleDef_114 (fun r => m r • L r) J ⬝ᵥ matrix_linear_mem_lem_1432 = 0) ↔
    ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ om = 0 → submoduleDef_114 L J ⬝ᵥ matrix_linear_mem_lem_1432 = 0
  simp only [prod_eq_lem_16, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem matrix_linear_eq_lem_9186 {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : submoduleDef_86 L (c • om) = submoduleDef_86 L om := by
  ext matrix_linear_mem_lem_1432
  show (∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ (c • om) = 0 → submoduleDef_114 L J ⬝ᵥ matrix_linear_mem_lem_1432 = 0) ↔
    ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ om = 0 → submoduleDef_114 L J ⬝ᵥ matrix_linear_mem_lem_1432 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem matrix_linear_prop_of_finrank_lin_indep_lem_4 {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : submoduleDef_86 L (finrankSubmoduleMatrixDef u) = Submodule.span K {finrankSubmoduleMatrixDef u}) : IsRigid L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ h_lin_indep_hyp_58 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : finrankSubmoduleSubmoduleDef T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc finrankSubmoduleSubmoduleDef T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have diff_det_eq_of_matrix_lem_6 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, det_sum_eq_of_matrix_lem_28, matrix_linear_eq_lem_9186 L diff_det_eq_of_matrix_lem_6.ne_zero, hE,
    Submodule.span_singleton_smul_eq diff_det_eq_of_matrix_lem_6]

omit [NumberField K] in
theorem submodule_eq_lem_344 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (wittSubspaceDef_278 x k hk)) = complex_analytic_mem_lem x k := by
  unfold complex_analytic_mem_lem wittSubspaceDef_278
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_eq_of_lin_indep_lem {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (complex_analytic_mem_lem x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← submodule_eq_lem_344 x hk, finrank_span_eq_card (b := wittSubspaceDef_278 x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem submodule_le_lem_222 (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : complex_analytic_mem_lem x k ≤ complex_analytic_mem_lem x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem lin_indep_eq_lem_44 (x : Fin n → Fin n → K) : complex_analytic_mem_lem x 0 = ⊥ := by
  simp [complex_analytic_mem_lem]

theorem abs_lt_of_lin_indep_lem {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : complex_analytic_mem_lem x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [complex_analytic_mem_lem, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem matrix_linear_mem_lem_270 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    wittSubspaceDef_278 x k hk a ∈ complex_analytic_mem_lem x k := by
  rw [← submodule_eq_lem_344 x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem matrix_linear_prop_of_lin_indep_submodule_lem_8 {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (schemes_curves_mem_lem_272 : 1 ≤ k)
    (hE : submoduleDef_86 L (finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)) =
      Submodule.span K {finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le)}) : IsRigid L (complex_analytic_mem_lem x k) := by
  have hfr := finrank_eq_of_lin_indep_lem hli hk.le
  refine matrix_linear_prop_of_finrank_lin_indep_lem_4 L hfr (matrix_linear_mem_lem_270 x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem log_le_of_mono_lem {n linear_recurrence_eq_lem_476 : ℕ} (lam : Fin n → ℝ) (combinatorics_graph_ne_zero_lem_98 : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (h_le_hyp_2058 : 1 ≤ linear_recurrence_eq_lem_476) (h_le_hyp_12928 : linear_recurrence_eq_lem_476 ≤ n) (h_step_hyp_3990 : ∀ h : linear_recurrence_eq_lem_476 - 1 < n, lam ⟨linear_recurrence_eq_lem_476 - 1,
        h⟩ ≤ 1)
    {q : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), linear_recurrence_eq_lem_476 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have diff_on_diff_exists_lem_8 : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (h_step_hyp_3990 (by omega))
      simpa using Real.log_nonpos (combinatorics_graph_ne_zero_lem_98 _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < linear_recurrence_eq_lem_476
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (h_step_hyp_3990 (by omega))
        have h2 := Real.log_nonpos (combinatorics_graph_ne_zero_lem_98 _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_eq_lem_1442
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (combinatorics_graph_ne_zero_lem_98 _).ne' (combinatorics_graph_ne_zero_lem_98 _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have h_step_hyp_25618 : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => diff_on_diff_exists_lem_8 j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [h_step_hyp_25618 n]
  rw [h2] at h1
  linarith

theorem matrix_linear_le_lem_874 (c₃ h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (h_computable_hyp_12 : ℝ) + 1 + R * (n + h_computable_hyp_12 + h_computable_hyp_48) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((h_le_hyp_1694 : ℝ) * ((h_computable_hyp_12 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (h_computable_hyp_48 + h_computable_hyp_12 + 1) + (c₃ : ℝ) * ((h_computable_hyp_12 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_eq_hyp_1778 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_le_hyp_3060 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ h_eq_hyp_1778 (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ h_le_hyp_1694 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ h_computable_hyp_12 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ h_computable_hyp_48 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_prod_mem_hyp_4 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have h_exp_hyp_50 : M = ((c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1 → a * ((h_computable_hyp_12 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((h_computable_hyp_12 : ℝ) + 1) ≤ ((c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have matrix_linear_eq_lem_9940 : ((c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) ≤ M := by
      rw [h_exp_hyp_50]
      exact le_mul_of_one_le_right (by positivity) h_prod_mem_hyp_4
    linarith
  have prop_fld_1538 : ((c₃ : ℝ) + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have h_le_hyp_2344 : (h_le_hyp_1694 : ℝ) * ((h_computable_hyp_12 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have h_lt_hyp_2154 : 0 ≤ M := le_trans (by positivity) prop_fld_1538
  have h_le_hyp_10588 : (h_computable_hyp_12 : ℝ) + 1 + R * (n + h_computable_hyp_12 + h_computable_hyp_48) ≤ M := by
    have e1 : 0 ≤ ((h_computable_hyp_12 : ℝ) + 1) * ((h_computable_hyp_48 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((h_computable_hyp_12 : ℝ) + 1 + R * (n + h_computable_hyp_12 + h_computable_hyp_48)) := by
      ring_nf
      positivity
    have g1 : ((h_computable_hyp_48 : ℝ) + 1) * ((h_computable_hyp_12 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((h_computable_hyp_12 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (h_computable_hyp_48 : ℝ) + 1 ≤ (c₃ : ℝ) + h_le_hyp_1694 + h_computable_hyp_48 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have coreArithmeticDef_2204 := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg h_lt_hyp_2154 (by linarith)) h_dvd_hyp_98
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨h_lt_hyp_2154, h_le_hyp_10588, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) h_lt_hyp_2154
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h_le_hyp_2344
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have core_arithmetic_le_lem_4728 : (n : ℝ) * (h_computable_hyp_48 + h_computable_hyp_12 + 1) + (c₃ : ℝ) * ((h_computable_hyp_12 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + h_computable_hyp_48 + 1) * ((h_computable_hyp_12 : ℝ) + 1)) -
          ((n : ℝ) * (h_computable_hyp_48 + h_computable_hyp_12 + 1) + (c₃ : ℝ) * ((h_computable_hyp_12 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_left prop_fld_1538 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have core_arithmetic_le_lem_3670 : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have core_arithmetic_le_lem_3792 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_3670 h_lt_hyp_2154
    have core_arithmetic_le_lem_5370 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4728.trans (core_arithmetic_le_lem_2850.trans core_arithmetic_le_lem_3792))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ExplicitBounds.WittSubspaceNs696
