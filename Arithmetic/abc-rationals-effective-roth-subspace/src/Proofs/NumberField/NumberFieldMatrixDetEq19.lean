import Proofs.NumberField.NumberFieldPlaceMatrixDefs5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem prod_eq_lem_21 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    aux_sym_245 (fun a => c a • u a) = (∏ a, c a) • aux_sym_245 u := by
  funext I
  simp only [aux_sym_245, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem det_sum_eq_of_matrix_lem_17 {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    aux_sym_245 (fun b => ∑ a, P a b • u a) = P.det • aux_sym_245 u := by
  funext I
  simp only [aux_sym_245, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (aux_decl_1017 n s I a)) =
      (Matrix.of fun a b => u b (aux_decl_1017 n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem prod_eq_lem_2 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    auxDef_4515 (fun r => m r • L r) J = (∏ a, m (J a)) • auxDef_4515 L J :=
  prod_eq_lem_21 (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem aux_eq_lem_14721 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    submoduleDef_34 (fun r => m r • L r) om = submoduleDef_34 L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext aux_sym_5885
  show (∀ J : Fin k → Fin R, auxDef_4515 (fun r => m r • L r) J ⬝ᵥ om = 0 →
      auxDef_4515 (fun r => m r • L r) J ⬝ᵥ aux_sym_5885 = 0) ↔
    ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ om = 0 → auxDef_4515 L J ⬝ᵥ aux_sym_5885 = 0
  simp only [prod_eq_lem_2, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem aux_eq_lem_10797 {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : submoduleDef_34 L (c • om) = submoduleDef_34 L om := by
  ext aux_sym_5885
  show (∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ (c • om) = 0 → auxDef_4515 L J ⬝ᵥ aux_sym_5885 = 0) ↔
    ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ om = 0 → auxDef_4515 L J ⬝ᵥ aux_sym_5885 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem of_finrank_submodule_lem_2 {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : submoduleDef_34 L (aux_sym_245 u) = Submodule.span K {aux_sym_245 u}) : auxDef_12003 L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have h_step_21558 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ h_step_21558 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : auxDef_4436 T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc auxDef_4436 T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have aux_sym_6395 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, det_sum_eq_of_matrix_lem_17, aux_eq_lem_10797 L aux_sym_6395.ne_zero, hE,
    Submodule.span_singleton_smul_eq aux_sym_6395]

omit [NumberField K] in
theorem submodule_eq_lem_49 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (auxDef_3289 x k hk)) = aux_sym_140 x k := by
  unfold aux_sym_140 auxDef_3289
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
    (hk : k ≤ n) : Module.finrank K (aux_sym_140 x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← submodule_eq_lem_49 x hk, finrank_span_eq_card (b := auxDef_3289 x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem aux_le_lem_8882 (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : aux_sym_140 x k ≤ aux_sym_140 x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem aux_eq_lem_7739 (x : Fin n → Fin n → K) : aux_sym_140 x 0 = ⊥ := by
  simp [aux_sym_140]

theorem eq_of_lin_indep_lem_4 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : aux_sym_140 x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [aux_sym_140, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem aux_mem_lem_288 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    auxDef_3289 x k hk a ∈ aux_sym_140 x k := by
  rw [← submodule_eq_lem_49 x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem of_submodule_lin_indep_lem_5 {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (aux_sym_6640 : 1 ≤ k)
    (hE : submoduleDef_34 L (aux_sym_245 (auxDef_3289 x k hk.le)) =
      Submodule.span K {aux_sym_245 (auxDef_3289 x k hk.le)}) : auxDef_12003 L (aux_sym_140 x k) := by
  have hfr := finrank_eq_of_lin_indep_lem hli hk.le
  refine of_finrank_submodule_lem_2 L hfr (aux_mem_lem_288 x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem log_sum_le_lem_63 {n aux_sym_5270 : ℕ} (lam : Fin n → ℝ) (aux_sym_2101 : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (h_step_7565 : 1 ≤ aux_sym_5270) (h_step_46517 : aux_sym_5270 ≤ n) (h_step_3503 : ∀ h : aux_sym_5270 - 1 < n, lam ⟨aux_sym_5270 - 1,
        h⟩ ≤ 1)
    {q : ℝ} (aux_sym_2439 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), aux_sym_5270 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have aux_sym_5417 : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (h_step_3503 (by omega))
      simpa using Real.log_nonpos (aux_sym_2101 _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < aux_sym_5270
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (h_step_3503 (by omega))
        have h2 := Real.log_nonpos (aux_sym_2101 _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) aux_sym_2439
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (aux_sym_2101 _).ne' (aux_sym_2101 _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have h_step_22641 : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => aux_sym_5417 j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [h_step_22641 n]
  rw [h2] at h1
  linarith

theorem aux_le_lem_3801 (c₃ h_step_6337 h_step_10889 h_step_28491 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (h_step_10889 : ℝ) + 1 + R * (n + h_step_10889 + h_step_28491) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((h_step_6337 : ℝ) * ((h_step_10889 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (h_step_28491 + h_step_10889 + 1) + (c₃ : ℝ) * ((h_step_10889 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_10213 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_step_11261 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ h_step_10213 (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ h_step_6337 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ h_step_10889 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ h_step_28491 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_12352 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have h_step_14710 : M = ((c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + h_step_6337 + h_step_28491 + 1 → a * ((h_step_10889 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((h_step_10889 : ℝ) + 1) ≤ ((c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have aux_sym_7858 : ((c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) ≤ M := by
      rw [h_step_14710]
      exact le_mul_of_one_le_right (by positivity) h_step_12352
    linarith
  have aux_sym_7333 : ((c₃ : ℝ) + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have h_step_8633 : (h_step_6337 : ℝ) * ((h_step_10889 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have h_step_52482 : 0 ≤ M := le_trans (by positivity) aux_sym_7333
  have h_step_37731 : (h_step_10889 : ℝ) + 1 + R * (n + h_step_10889 + h_step_28491) ≤ M := by
    have e1 : 0 ≤ ((h_step_10889 : ℝ) + 1) * ((h_step_28491 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((h_step_10889 : ℝ) + 1 + R * (n + h_step_10889 + h_step_28491)) := by
      ring_nf
      positivity
    have g1 : ((h_step_28491 : ℝ) + 1) * ((h_step_10889 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((h_step_10889 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (h_step_28491 : ℝ) + 1 ≤ (c₃ : ℝ) + h_step_6337 + h_step_28491 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have aux_sym_8244 := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h_step_21241 : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg h_step_52482 (by linarith)) h_step_21241
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨h_step_52482, h_step_37731, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) h_step_52482
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h_step_8633
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have aux_sym_7635 : (n : ℝ) * (h_step_28491 + h_step_10889 + 1) + (c₃ : ℝ) * ((h_step_10889 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + h_step_28491 + 1) * ((h_step_10889 : ℝ) + 1)) -
          ((n : ℝ) * (h_step_28491 + h_step_10889 + 1) + (c₃ : ℝ) * ((h_step_10889 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have aux_sym_4725 := mul_le_mul_of_nonneg_left aux_sym_7333 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have aux_sym_5959 : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have aux_sym_6145 := mul_le_mul_of_nonneg_right aux_sym_5959 h_step_52482
    have aux_sym_8646 := mul_le_mul_of_nonneg_left (aux_sym_7635.trans (aux_sym_4725.trans aux_sym_6145))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end aux_sym_4781.AuxNs4098
