import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs184Nu2
import Proofs.WittSubspace.MatrixLinearNs184SetupAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Matrix

namespace X

variable {L : Type} [Field L]

lemma det_card_le_of_matrix_lem_26 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ IsAbelianHeightsLePred24 v (Fintype.card ι).factorial * ∏ i, nu_2 v M i :=
  det_card_le_of_matrix_prod_lem v M _ (Finset.prod_nonneg fun i _ => matrix_linear_le_of_matrix_lem_44 v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => matrix_linear_le_of_matrix_lem_72 v M i (σ i)))

lemma matrix_linear_le_lem_2008 (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < IsAbelianHeightsLePred24 v n.factorial :=
  lt_of_lt_of_le one_pos (matrix_linear_le_lem_610 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma matrix_linear_le_lem_334 (v : AbsoluteValue L ℝ) (n : ℕ) :
    IsAbelianHeightsLePred24 v n.factorial ≤ n.factorial := by
  by_cases core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v
  · rw [matrix_linear_eq_lem_10098 core_arithmetic_eq_lem_15176]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [matrix_linear_eq_lem_4392 core_arithmetic_eq_lem_15176]

lemma log_card_le_of_matrix_det_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (IsAbelianHeightsLePred24 v (Fintype.card ι).factorial) ≤ PolynomialRingsNs30 v M := by
  have hP : 0 < ∏ i, nu_2 v M i := Finset.prod_pos fun i _ => matrix_linear_lt_of_matrix_det_lem_2 v M hM i
  have hc := matrix_linear_le_lem_2008 v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (det_card_le_of_matrix_lem_26 v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (matrix_linear_lt_of_matrix_det_lem_2 v M hM i).ne')] at h
  unfold PolynomialRingsNs30
  linarith

lemma log_card_le_of_matrix_det_lem {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ PolynomialRingsNs30 v M :=
  le_trans (neg_le_neg (Real.log_le_log (matrix_linear_le_lem_2008 v _) (matrix_linear_le_lem_334 v _)))
    (log_card_le_of_matrix_det_lem_2 v M hM)

lemma matrix_linear_le_of_matrix_det_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ PolynomialRingsNs30 v M := by
  have h := log_card_le_of_matrix_det_lem_2 v M hM
  rwa [matrix_linear_eq_lem_10098 core_arithmetic_eq_lem_15176, Real.log_one, neg_zero] at h

lemma sum_eq_zero_of_submodule_card_lem {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, mvpoly_poly_submodule_exists_lem_6, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← mvpoly_poly_submodule_exists_lem_6]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem log_prop_of_matrix_det_lem {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (val_fld_1746 : M * S = diagonal la * (M * T)) (h_step_hyp_39964 : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (h_step_hyp_49148 : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ PolynomialRingsNs30 v M + PolynomialRingsNs30 v M' + 2 * Real.log (matrixLinearDef_800 v r) := by
  classical
  have hcf := matrix_linear_le_lem_2008 v r
  have h_le_hyp_8738 : IsAbelianHeightsLePred24 v r.factorial ≤ matrixLinearDef_800 v r := by
    rw [matrix_linear_le_lem_180]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (matrix_linear_le_lem_610 v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := h_step_hyp_49148 ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have val_fld_1682 := Real.log_le_log ha h1
    rw [Real.log_one] at val_fld_1682
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_nonneg h2
    have hD := log_card_le_of_matrix_det_lem_2 v M hM
    have hD' := log_card_le_of_matrix_det_lem_2 v M' hM'
    have hk := Real.log_le_log hcf h_le_hyp_8738
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have h_lin_indep_hyp_102 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have h_eq_hyp_2206 : r' ≤ r := by simpa using h_lin_indep_hyp_102.fintype_card_le_finrank
    have h_ne_zero_hyp_586 : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, matrix_eq_zero_lem_168, h_mem_hyp_1720⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have h_step_hyp_1844 : i ∉ J := fun h => by simpa using matrix_eq_zero_lem_168 h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem h_step_hyp_1844, h_mem_hyp_1720]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert h_step_hyp_1844, hi, map_zero, zero_mul] at h
      linarith
    have h_lin_indep_hyp_12 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← val_fld_1746, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (h_ne_zero_hyp_586 i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := MatrixLinearNs184.PolynomialRingsNs1210 v M M' S T hM hM' h_lin_indep_hyp_12 h_lin_indep_hyp_102 la la'
      (by rw [Matrix.mul_assoc]; exact val_fld_1746) (by rw [Matrix.mul_assoc]; exact h_step_hyp_39964) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact h_step_hyp_49148)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem PolynomialRingsNs1130 {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.PolynomialRingsNs30 w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.PolynomialRingsNs30 v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set mvpoly_poly_le_of_submodule_lem : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with h_step_hyp_34898
  have artin_galois_eq_lem_5610 : 0 ≤ mvpoly_poly_le_of_submodule_lem := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have artin_galois_le_lem_3434 : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have h_step_hyp_10428 : ∀ w ∉ E, ∀ i, X.nu_2 w.1 M i = 1 := by
    intro w hw i
    obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (artin_galois_le_lem_3434 i)
    have : Nonempty ι := ⟨convexMeasureDef_642⟩
    have matrix_linear_le_lem_796 : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (matrix_linear_le_lem_796 l hl).le
    · exact (matrix_linear_le_lem_796 convexMeasureDef_642 h_ne_zero_hyp_608).symm.le.trans (X.matrix_linear_le_of_matrix_lem_72 w.1 M i convexMeasureDef_642)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu_2 v.1 M i) +
        ∑ w ∈ T, Real.log (X.nu_2 w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (artin_galois_le_lem_3434 i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra h_mem_hyp_3222
      exact hw (h_step_hyp_10428 w (fun h => h_mem_hyp_3222 (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.matrix_linear_lt_of_matrix_det_lem_2 v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.matrix_linear_lt_of_matrix_det_lem_2 w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.PolynomialRingsNs30 v.1 M + ∑ w ∈ T, X.PolynomialRingsNs30 w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu_2 v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nu_2 v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.nu_2 w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.nu_2 w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu_2 v.1 M i) +
            ∑ w ∈ T, Real.log (X.nu_2 w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nu_2 v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.nu_2 w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.PolynomialRingsNs30, mul_sub, Finset.sum_sub_distrib]
          linarith
  have h_step_hyp_59190 : ∀ w : FinitePlace L, 0 ≤ X.PolynomialRingsNs30 w.1 M := fun w =>
    X.matrix_linear_le_of_matrix_det_lem_8 (fun x y => FinitePlace.add_le w x y) M hM
  have h_step_hyp_31556 : ∀ v : InfinitePlace L, -mvpoly_poly_le_of_submodule_lem ≤ X.PolynomialRingsNs30 v.1 M := fun v =>
    X.log_card_le_of_matrix_det_lem v.1 M hM
  have h_step_hyp_1150 : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -(Module.finrank ℚ L * mvpoly_poly_le_of_submodule_lem) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.PolynomialRingsNs30 v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-mvpoly_poly_le_of_submodule_lem) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.PolynomialRingsNs30 v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_hyp_31556 v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_step_hyp_1150] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.PolynomialRingsNs30 w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.PolynomialRingsNs30 w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => h_step_hyp_59190 w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have val_fld_2864 : 0 ≤ ∑ w ∈ hE.toFinset, X.PolynomialRingsNs30 w.1 M := Finset.sum_nonneg fun w _ => h_step_hyp_59190 w
    have abs_sum_le_lem_246 : (v0.mult : ℝ) * (X.PolynomialRingsNs30 v0.1 M + mvpoly_poly_le_of_submodule_lem) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.PolynomialRingsNs30 v.1 M + mvpoly_poly_le_of_submodule_lem) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.PolynomialRingsNs30 v.1 M + mvpoly_poly_le_of_submodule_lem))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [h_step_hyp_31556 v])) (Finset.mem_univ v0)
    have matrix_linear_eq_lem_5150 : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.PolynomialRingsNs30 v.1 M + mvpoly_poly_le_of_submodule_lem) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.PolynomialRingsNs30 v.1 M + Module.finrank ℚ L * mvpoly_poly_le_of_submodule_lem := by
      rw [← h_step_hyp_1150, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.PolynomialRingsNs30 v0.1 M + mvpoly_poly_le_of_submodule_lem := by linarith [h_step_hyp_31556 v0]
    have h3 : X.PolynomialRingsNs30 v0.1 M + mvpoly_poly_le_of_submodule_lem ≤ (v0.mult : ℝ) * (X.PolynomialRingsNs30 v0.1 M + mvpoly_poly_le_of_submodule_lem) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem PolynomialRingsNs1896 {L ArtinGaloisNs1088 ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (ArtinGaloisNs1088 → L))
    (g : ι → ArtinGaloisNs1088 → L) (Z Z' : Finset ArtinGaloisNs1088) (h_exp_le_hyp_62 : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (h_step_hyp_33202 : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (artinGaloisDef_56 V Z) ↪ ArtinGaloisNs1088) (c : Fin (artinGaloisDef_56 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : ArtinGaloisNs1088 → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (artinGaloisDef_56 V Z)), I.card = artinGaloisDef_56 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (artinGaloisDef_56 V Z)), I.card = artinGaloisDef_56 V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.PolynomialRingsNs30 v (Matrix.of fun i l => g (c l) (z i)) +
            X.PolynomialRingsNs30 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.matrixLinearDef_800 v (artinGaloisDef_56 V Z)) := by
  classical
  set h_step_hyp_7534 : (ArtinGaloisNs1088 → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → ArtinGaloisNs1088) with h_lin_indep_hyp_18
  have h_step_hyp_40088 : ∀ (φ : ArtinGaloisNs1088 → L) (x : Z), h_step_hyp_7534 φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (d : Fin (artinGaloisDef_56 V Z) → L) (c : Fin (artinGaloisDef_56 V Z) → ι) (p : ArtinGaloisNs1088),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, h_lin_indep_hyp_82, h_step_hyp_20822⟩ := X.sum_eq_zero_of_submodule_card_lem (V.map h_step_hyp_7534) (fun a => h_step_hyp_7534 (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (artinGaloisDef_56 V Z) rfl
  have h_step_hyp_46074 : ∀ φ ∈ V, ∃ d : Fin (artinGaloisDef_56 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : h_step_hyp_7534 φ ∈ Submodule.span L (Set.range ((fun a => h_step_hyp_7534 (g a)) ∘ c)) := by
      rw [h_step_hyp_20822]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have h_diff_hyp : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, h_step_hyp_40088, smul_eq_mul] at h1
      rw [Pi.sub_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have h_step_hyp_20744 := (h_step_hyp_33202 _ hψ).mp h_diff_hyp
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (h_diff_hyp p) (h_step_hyp_20744 p)
    rw [Pi.sub_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, sub_eq_zero] at h0
    exact h0
  have h_step_hyp_38352 : ∀ d : Fin (artinGaloisDef_56 V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp h_lin_indep_hyp_82) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [h_step_hyp_40088, mul_comm] using hd x)
    funext l
    exact h l
  have h_step_hyp_35254 : ∀ d : Fin (artinGaloisDef_56 V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply h_step_hyp_38352
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (h_step_hyp_33202 _ hψ).mpr (fun z hz => (matrix_linear_eq_of_mvpoly_poly_lem_12 d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (matrix_linear_eq_of_mvpoly_poly_lem_12 d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨submoduleDef_176, h_eq_hyp_7932, diff_det_eq_of_matrix_lem_6⟩ :=
    X.matrix_det_ne_zero_of_sum_lem_12 (fun (x : Z) (l : Fin (artinGaloisDef_56 V Z)) => g (c l) x.1) h_step_hyp_38352
  obtain ⟨h_step_hyp_39826, h_step_hyp_37254, hdet'⟩ :=
    X.matrix_det_ne_zero_of_sum_lem_12 (fun (x : Z') (l : Fin (artinGaloisDef_56 V Z)) => g (c l) x.1) h_step_hyp_35254
  let z : Fin (artinGaloisDef_56 V Z) ↪ ArtinGaloisNs1088 := ⟨fun i => (submoduleDef_176 i).1, Subtype.val_injective.comp h_eq_hyp_7932⟩
  let z' : Fin (artinGaloisDef_56 V Z) ↪ ArtinGaloisNs1088 := ⟨fun i => (h_step_hyp_39826 i).1, Subtype.val_injective.comp h_step_hyp_37254⟩
  obtain ⟨σ, h_lin_indep_hyp_8, -⟩ := X.sum_eq_zero_of_submodule_card_lem (V'.map h_step_hyp_7534) (fun φ : V' => h_step_hyp_7534 φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (artinGaloisDef_56 V' Z) rfl
  refine ⟨z, z', c, fun i => (submoduleDef_176 i).2, fun i => (h_step_hyp_39826 i).2, diff_det_eq_of_matrix_lem_6, hdet', ?_⟩
  intro v s t a a' hst ht ha hla h_step_hyp_49148
  have hS : ∀ b : Fin (artinGaloisDef_56 V' Z), ∃ d : Fin (artinGaloisDef_56 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => h_step_hyp_46074 _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (artinGaloisDef_56 V' Z), ∃ d : Fin (artinGaloisDef_56 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => h_step_hyp_46074 _ (hst _ (σ b).2).2
  choose IsZmodEqPred32 h_step_hyp_20084 using hS
  choose deriv_coeff_nat_deg_le_lem_2 h_step_hyp_60940 using hT
  let CoreArithmeticNs3798 : Matrix (Fin (artinGaloisDef_56 V Z)) (Fin (artinGaloisDef_56 V' Z)) L := Matrix.of fun l b => IsZmodEqPred32 b l
  let WittSubspaceNs282 : Matrix (Fin (artinGaloisDef_56 V Z)) (Fin (artinGaloisDef_56 V' Z)) L := Matrix.of fun l b => deriv_coeff_nat_deg_le_lem_2 b l
  have h_step_hyp_1538 : ∀ (w : Fin (artinGaloisDef_56 V Z) → ArtinGaloisNs1088), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * CoreArithmeticNs3798) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * WittSubspaceNs282) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (h_step_hyp_20084 b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (h_step_hyp_60940 b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (artinGaloisDef_56 V Z) → ArtinGaloisNs1088), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * CoreArithmeticNs3798 = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * WittSubspaceNs282) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (h_step_hyp_1538 w hw i b).1, (h_step_hyp_1538 w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have h_inj_hyp_76 : ∀ d, WittSubspaceNs282.mulVec d = 0 → d = 0 := by
    intro d hd
    have h_sum_mem_hyp_42 : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have h_lt_hyp_204 : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * WittSubspaceNs282).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * WittSubspaceNs282).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(h_step_hyp_1538 z (fun i => Or.inl (submoduleDef_176 i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := h_step_hyp_46074 _ (h_exp_le_hyp_62 h_sum_mem_hyp_42)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (submoduleDef_176 i).1 (Or.inl (submoduleDef_176 i).2)).symm.trans (h_lt_hyp_204 i)
    have h_step_hyp_35810 : h_step_hyp_7534 (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [h_step_hyp_40088, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp h_lin_indep_hyp_8) d (by
      refine Eq.trans ?_ h_step_hyp_35810
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.log_prop_of_matrix_det_lem v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) CoreArithmeticNs3798 WittSubspaceNs282
    _ _ a a' diff_det_eq_of_matrix_lem_6 hdet' h_inj_hyp_76 (hdiag z (fun i => Or.inl (submoduleDef_176 i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (h_step_hyp_39826 i).2) (fun i => (ht i).2)) ha hla h_step_hyp_49148

end MatrixLinearNs184
