import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.MatrixLinear.MatrixLinearNs184CoeffEq530
import Proofs.CombinatoricsGraph.MatrixLinearNs184CombinatoricsGraph336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial Height

namespace C.Siegel

variable {L : Type} [Field L]

open Classical in
noncomputable def matrix_exists_lem_184 {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem matrix_linear_eq_lem_8078 {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ matrix_exists_lem_184 S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [matrix_exists_lem_184, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [matrix_exists_lem_184, j.2]

theorem log_height_eq_lem_38 [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (matrix_exists_lem_184 S c) = logHeight c := by
  classical
  have h : matrix_exists_lem_184 S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [matrix_exists_lem_184, j.2]
    | inr j => simp [matrix_exists_lem_184, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (matrix_exists_lem_184 S c), h,
    logHeight_sumElim_zero_eq]

theorem log_height_le_lem_28 [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.Siegel

theorem PolynomialRingsNs1868 {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (matrix_eq_zero_lem_168 : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (det_exists_lem_30 : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := det_exists_lem_30
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_11634, hvs⟩ := Nat.find_spec hP
  have artin_galois_exists_of_submodule_matrix_lem : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have h_mem_hyp_3954 : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem, v ideal_zmod_eventually_lem ≠ 0 := by
    by_contra h
    push Not at h
    exact core_arithmetic_eq_lem_15176 (funext h)
  have h_mem_hyp_3534 : ideal_zmod_eventually_lem ∈ S := (h_mem_hyp_3954 ideal_zmod_eventually_lem).mpr hj0
  have h_step_hyp_45128 : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w ideal_zmod_eventually_lem / v ideal_zmod_eventually_lem) • v := by
    intro w hwk h_step_hyp_60128
    by_contra coeff_ne_zero_of_val_lem
    have hu : w - (w ideal_zmod_eventually_lem / v ideal_zmod_eventually_lem) • v ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
    have h_le_hyp_7606 : ∀ i, R i ⬝ᵥ (w - (w ideal_zmod_eventually_lem / v ideal_zmod_eventually_lem) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, h_step_hyp_11634 i, smul_zero, sub_zero]
    have h1 := artin_galois_exists_of_submodule_matrix_lem _ hu h_le_hyp_7606
    have h2 : supp (w - (w ideal_zmod_eventually_lem / v ideal_zmod_eventually_lem) • v) ⊆ S.erase ideal_zmod_eventually_lem := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra h_mem_hyp_3684
        apply hj
        have h_eq_zero_hyp_56 : v j = 0 := by
          by_contra h'
          exact h_mem_hyp_3684 ((h_mem_hyp_3954 j).mpr h')
        rw [h_step_hyp_60128 j h_mem_hyp_3684, h_eq_zero_hyp_56, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem h_mem_hyp_3534] at h3
    have h4 := Finset.card_pos.mpr ⟨ideal_zmod_eventually_lem, h_mem_hyp_3534⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have h_step_hyp_60040 : C.Siegel.matrix_exists_lem_184 S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.Siegel.matrix_exists_lem_184, h, vS]
    · have h_eq_zero_hyp_56 : v j = 0 := by
        by_contra h'
        exact h ((h_mem_hyp_3954 j).mpr h')
      simp [C.Siegel.matrix_exists_lem_184, h, h_eq_zero_hyp_56]
  have h_step_hyp_28854 : ∀ i (u : S → L), R i ⬝ᵥ C.Siegel.matrix_exists_lem_184 S u = B i ⬝ᵥ u :=
    fun i u => C.Siegel.matrix_linear_eq_lem_8078 S u (R i)
  let h_eq_hyp_1178 : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, h_step_hyp_51856, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent L (Set.range B)
  have h_supp_eq_hyp_14 : b.Finite := h_eq_hyp_1432.setFinite
  have : Fintype b := h_supp_eq_hyp_14.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := h_eq_hyp_1432.comp _ e.symm.injective
  have h_step_hyp_10996 : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have h_mem_hyp_2074 : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [h_step_hyp_10996, h_eq_hyp_8328]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => h_step_hyp_51856 (e.symm k).2
  have h_step_hyp_40132 : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← h_mem_hyp_2074] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (h_eq_hyp_1178 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (h_eq_hyp_1178 c))
    exact LinearMap.mem_ker.mp (hle hu)
  have h_step_hyp_35856 : Fintype.card S = S.card := Fintype.card_coe S
  have h_finrank_hyp_40 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, h_step_hyp_35856]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨ideal_zmod_eventually_lem, h_mem_hyp_3534⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← h_mem_hyp_2074, htop]
      exact Submodule.mem_top
    have hz := h_step_hyp_40132 vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← h_step_hyp_28854, h_step_hyp_60040, h_step_hyp_11634 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, h_finrank_hyp_40] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have h_submodule_le_hyp_2 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h_not_hyp_8 : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have h_ne_zero_hyp_2002 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => h_step_hyp_40132 u h_not_hyp_8 (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := h_step_hyp_45128 (C.Siegel.matrix_exists_lem_184 S u) (fun i => by rw [h_step_hyp_28854]; exact h_ne_zero_hyp_2002 i)
      (fun j hj => by simp [C.Siegel.matrix_exists_lem_184, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.Siegel.matrix_exists_lem_184 S u ideal_zmod_eventually_lem / v ideal_zmod_eventually_lem, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.Siegel.matrix_exists_lem_184 S u j.1 = u j := by simp [C.Siegel.matrix_exists_lem_184, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have h_mem_hyp_2832 : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨ideal_zmod_eventually_lem, h_mem_hyp_3534⟩
  have h_le_hyp_13786 : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono h_submodule_le_hyp_2).trans (finrank_span_singleton h_mem_hyp_2832).le
    rw [h_finrank_hyp_40] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have h_mem_hyp_1054 : Fintype.card S = t + 1 := by rw [h_step_hyp_35856, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq h_mem_hyp_1054).symm
  let MatrixLinearNs1262 : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let MatrixLinearNs2194 : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, MatrixLinearNs2194 (j, x) * MatrixLinearNs1262 x
  let CombinatoricsGraphNs978 : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have diff_det_eq_of_matrix_lem_6 : ∀ u : S → L, u ⬝ᵥ c = (CombinatoricsGraphNs978 u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [MatrixLinearNs2194, MatrixLinearNs1262, CombinatoricsGraphNs978, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have coeff_ne_zero_of_val_lem : ¬ σ l = j := fun h => hj h.symm
      simp [MatrixLinearNs2194, coeff_ne_zero_of_val_lem]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h_step_hyp_34548 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [diff_det_eq_of_matrix_lem_6]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [CombinatoricsGraphNs978]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have h_lin_indep_hyp_158 : LinearIndependent L (fun k => CombinatoricsGraphNs978 u k) := by
      have heq : (fun k => CombinatoricsGraphNs978 u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_158
    have hd : (CombinatoricsGraphNs978 u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← diff_det_eq_of_matrix_lem_6, h0, dotProduct_zero]
  refine ⟨C.Siegel.matrix_exists_lem_184 S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.Siegel.matrix_exists_lem_184, j.2] using this
  · intro i
    rw [h_step_hyp_28854]
    exact h_step_hyp_40132 c h_step_hyp_34548 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.Siegel.log_height_eq_lem_38]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight MatrixLinearNs2194 + logHeight MatrixLinearNs1262 :=
      logHeight_linearMap_apply_le MatrixLinearNs2194 MatrixLinearNs1262
    have h2 : logHeight MatrixLinearNs2194 ≤ 0 := by
      refine C.Siegel.log_height_le_lem_28 MatrixLinearNs2194 (fun p => ?_)
      simp only [MatrixLinearNs2194]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight MatrixLinearNs1262 ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have h_mem_hyp_4330 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have core_arithmetic_eq_lem_23628 : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have h_dvd_hyp_98 := Real.log_le_log hpos core_arithmetic_eq_lem_23628
    rw [NumberField.totalWeight_eq_finrank] at h1
    have h_eq_hyp_32 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 h_eq_hyp_32
    have hA2 := mul_le_mul_of_nonneg_right h7 matrix_eq_zero_lem_168
    linarith

namespace C.Siegel

variable {L : Type} [Field L]

noncomputable def witt_subspace_eq_of_mvpoly_poly_lem (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (c : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) : L[X][X] :=
  ∑ mvpolyPolyAbsDef_78, monomial (mvpolyPolyAbsDef_78.2 : ℕ) (monomial (mvpolyPolyAbsDef_78.1 : ℕ) (c mvpolyPolyAbsDef_78))

theorem submodule_sum_mem_lem_2 (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (c : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) : witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 c ∈ box k matrix_det_ne_zero_of_lin_indep_lem_4 := by
  rw [← MatrixLinearNs184.C.submodule_iff_lem_196]
  refine Submodule.sum_mem _ (fun mvpolyPolyAbsDef_78 _ => ?_)
  rw [MatrixLinearNs184.C.submodule_iff_lem_196]
  exact MatrixLinearNs184.C.matrix_linear_mem_lem_1270 (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.1.2) (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.2.2) _

theorem sum_eq_lem_262 (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (c : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) (x y : L) :
    evalEval x y (witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 c) = ∑ mvpolyPolyAbsDef_78, c mvpolyPolyAbsDef_78 * (x ^ (mvpolyPolyAbsDef_78.1 : ℕ) * y ^ (mvpolyPolyAbsDef_78.2 : ℕ)) := by
  unfold witt_subspace_eq_of_mvpoly_poly_lem
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun mvpolyPolyAbsDef_78 _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem coeff_eq_lem_262 (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (c : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) (i0 : Fin (k + 1))
    (ideal_zmod_eventually_lem : Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ((witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 c).coeff ideal_zmod_eventually_lem).coeff i0 = c (i0, ideal_zmod_eventually_lem) := by
  simp only [witt_subspace_eq_of_mvpoly_poly_lem, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, ideal_zmod_eventually_lem)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = ideal_zmod_eventually_lem
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem matrix_linear_eq_zero_lem_46 {k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ} {c : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L}
    (h : witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 c = 0) : c = 0 := by
  funext mvpolyPolyAbsDef_78
  rw [← coeff_eq_lem_262 k matrix_det_ne_zero_of_lin_indep_lem_4 c mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2, h]
  simp

theorem matrix_linear_eq_lem_7630 (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (f g : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) :
    witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => f mvpolyPolyAbsDef_78 + g mvpolyPolyAbsDef_78) = witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 f + witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 g := by
  simp only [witt_subspace_eq_of_mvpoly_poly_lem, map_add, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_1926 (k matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) (a : L) (f : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) → L) :
    witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => a • f mvpolyPolyAbsDef_78) = a • witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 f := by
  simp only [witt_subspace_eq_of_mvpoly_poly_lem, Finset.smul_sum, smul_monomial]

noncomputable def matrixLinearDef_76 (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (1, mvpolyPolyAbsDef_78)) * (X : L[X][X]) ^ n - witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (0, mvpolyPolyAbsDef_78))
  map_add' c d := by
    simp only [Pi.add_apply, matrix_linear_eq_lem_7630]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, matrix_linear_eq_lem_1926, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem matrix_linear_eq_lem_9408 (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) :
    matrixLinearDef_76 k matrix_det_ne_zero_of_lin_indep_lem_4 n c = witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (1, mvpolyPolyAbsDef_78)) * (X : L[X][X]) ^ n -
      witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (0, mvpolyPolyAbsDef_78)) := rfl

theorem nat_deg_le_lem_168 (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem matrix_linear_mem_lem_1760 (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) :
    matrixLinearDef_76 k matrix_det_ne_zero_of_lin_indep_lem_4 n c ∈ box k (n + matrix_det_ne_zero_of_lin_indep_lem_4) := by
  rw [matrix_linear_eq_lem_9408, ← MatrixLinearNs184.C.submodule_iff_lem_196]
  refine Submodule.sub_mem _ ?_ ?_
  · have := MatrixLinearNs184.C.matrix_linear_mem_lem_1666 (submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (1, mvpolyPolyAbsDef_78))) (nat_deg_le_lem_168 (L := L) n)
    exact MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by omega) (by omega) this
  · exact MatrixLinearNs184.C.matrix_linear_subset_lem_60 le_rfl (by omega) (submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 _)

def matrixLinearDef_1316 (x y : L) (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem matrix_linear_eq_lem_3030 (x y : L) (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) :
    matrixLinearDef_1316 x y k matrix_det_ne_zero_of_lin_indep_lem_4 n ⬝ᵥ c = evalEval x y (matrixLinearDef_76 k matrix_det_ne_zero_of_lin_indep_lem_4 n c) := by
  rw [matrix_linear_eq_lem_9408, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sum_eq_lem_262, sum_eq_lem_262]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun mvpolyPolyAbsDef_78 _ => ?_) <;> simp [matrixLinearDef_1316] <;> ring

theorem matrix_linear_lt_of_prod_lem_2 (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem log_height_sum_prod_le_lem_8 [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun mvpolyPolyAbsDef_78 : Fin (p + 1) × Fin (q + 1) => x ^ (mvpolyPolyAbsDef_78.1 : ℕ) * y ^ (mvpolyPolyAbsDef_78.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun mvpolyPolyAbsDef_78 a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < mvpolyPolyAbsDef_78.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < mvpolyPolyAbsDef_78.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun mvpolyPolyAbsDef_78 : Fin (p + 1) × Fin (q + 1) => x ^ (mvpolyPolyAbsDef_78.1 : ℕ) * y ^ (mvpolyPolyAbsDef_78.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext mvpolyPolyAbsDef_78
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← matrix_linear_lt_of_prod_lem_2 x p mvpolyPolyAbsDef_78.1 (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.1.2),
      ← matrix_linear_lt_of_prod_lem_2 y q mvpolyPolyAbsDef_78.2 (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem log_height_le_lem_70 [NumberField L] (x y : L) (k matrix_det_ne_zero_of_lin_indep_lem_4 n : ℕ) :
    logHeight (matrixLinearDef_1316 x y k matrix_det_ne_zero_of_lin_indep_lem_4 n) ≤ k * logHeight₁ x + ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → Fin (k + 1) × Fin (n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : matrixLinearDef_1316 x y k matrix_det_ne_zero_of_lin_indep_lem_4 n =
      sg * ((fun mvpolyPolyAbsDef_78 : Fin (k + 1) × Fin (n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1) => x ^ (mvpolyPolyAbsDef_78.1 : ℕ) * y ^ (mvpolyPolyAbsDef_78.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [matrixLinearDef_1316, sg, g, h]
    · simp [matrixLinearDef_1316, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := log_height_le_lem_28 sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (log_height_sum_prod_le_lem_8 x y k (n + matrix_det_ne_zero_of_lin_indep_lem_4))
  linarith

theorem log_le_lem_1118 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.Siegel

theorem PolynomialRingsNs2338 {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {towerBound : L[X][X]}
    (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (PolynomialRingsNs988 : Finset (L × L)) (IsConvexMeasureExistsPred82 : ∀ z ∈ PolynomialRingsNs988, z ∈ polyAbsDef towerBound)
    (hh : ∀ z ∈ PolynomialRingsNs988, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < PolynomialRingsNs988.card) :
    ∃ WittSubspaceNs304 : Finset (L × L), WittSubspaceNs304.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ polyAbsDef towerBound, z ∉ WittSubspaceNs304 →
      (natDegDef_22 towerBound : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (polyNatDegDef towerBound : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, polynomial_rings_lt_lem_106, ham, hb1, artin_galois_exists_lem_376⟩ := h_submodule_mem_hyp_12
  have h_step_hyp_7480 : MatrixLinearNs232 m towerBound := ⟨hirr, polynomial_rings_lt_lem_106, ham, hb1, artin_galois_exists_lem_376⟩
  have h_ne_zero_hyp_1024 : towerBound ≠ 0 := hirr.ne_zero
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_6554 : 0 < U := lt_of_lt_of_le core_arithmetic_le_lem_1142 hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ natDegDef_22 towerBound := Nat.cast_nonneg _
    have h2 : 0 ≤ (polyNatDegDef towerBound : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, polyNatDegDef towerBound = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, natDegDef_22 towerBound = b := ⟨_, rfl⟩
  rw [ha] at polynomial_rings_lt_lem_106 ham
  rw [hb] at hb1 artin_galois_exists_lem_376
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, rfl⟩ : ∃ matrix_det_ne_zero_of_lin_indep_lem_4, b = matrix_det_ne_zero_of_lin_indep_lem_4 + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans polynomial_rings_lt_lem_106 ham
  have artin_galois_eq_lem_8704 : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M artin_galois_exists_lem_376
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have core_arithmetic_prop_lem_3428 : matrix_det_ne_zero_of_lin_indep_lem_4 + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let mvpolyPolyIdealDef_138 := C.Siegel.matrixLinearDef_76 (L := L) k matrix_det_ne_zero_of_lin_indep_lem_4 n
  have h_mem_hyp_1406 : ∀ c, towerBound ∣ mvpolyPolyIdealDef_138 c → ∀ z ∈ polyAbsDef towerBound, evalEval z.1 z.2 (mvpolyPolyIdealDef_138 c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 towerBound = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1) - (k + 1 - polyNatDegDef towerBound) * (n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1 - natDegDef_22 towerBound) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1 - (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + matrix_det_ne_zero_of_lin_indep_lem_4 + 1) = d * n + (a * n + (d + a) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have matrix_linear_eq_lem_9940 : a * n = k * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) := by rw [hn, hk]; ring
    have matrix_linear_eq_lem_662 : (d + a) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) = k * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) + (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) := by rw [← hd]; ring
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    generalize k * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) = P
    omega
  obtain ⟨c0, hc0, h_step_hyp_256⟩ := SchemesCurvesNs34 h_ne_zero_hyp_1024 (p := k) (q := n + matrix_det_ne_zero_of_lin_indep_lem_4) (by rw [ha]; exact hak)
    (by rw [hb]; omega) mvpolyPolyIdealDef_138 (C.Siegel.matrix_linear_mem_lem_1760 k matrix_det_ne_zero_of_lin_indep_lem_4 n) hW
  let R : PolynomialRingsNs988 → (Fin 2 × (Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) → L) :=
    fun z => C.Siegel.matrixLinearDef_1316 z.1.1 z.1.2 k matrix_det_ne_zero_of_lin_indep_lem_4 n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ))
  have h_log_height_sum_hyp_2 : J = 2 * U * ((k : ℝ) + ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ)) := rfl
  have matrix_eq_zero_lem_168 : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.Siegel.log_height_le_lem_70 z.1.1 z.1.2 k matrix_det_ne_zero_of_lin_indep_lem_4 n
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_eq_hyp_1548 : (0 : ℝ) ≤ ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_758
    have e2 := mul_le_mul_of_nonneg_left h2 h_eq_hyp_1548
    show logHeight (C.Siegel.matrixLinearDef_1316 z.1.1 z.1.2 k matrix_det_ne_zero_of_lin_indep_lem_4 n) ≤ 2 * U * ((k : ℝ) + ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, h_eq_hyp_9468, hch⟩ := PolynomialRingsNs1868 R J matrix_eq_zero_lem_168 hR ⟨c0, hc0, fun z => by
    show C.Siegel.matrixLinearDef_1316 z.1.1 z.1.2 k matrix_det_ne_zero_of_lin_indep_lem_4 n ⬝ᵥ c0 = 0
    rw [C.Siegel.matrix_linear_eq_lem_3030]
    exact h_mem_hyp_1406 c0 h_step_hyp_256 z.1 (IsConvexMeasureExistsPred82 z.1 z.2)⟩
  have h_card_hyp_132 : m ^ 2 * (k + (n + matrix_det_ne_zero_of_lin_indep_lem_4)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + matrix_det_ne_zero_of_lin_indep_lem_4) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + matrix_det_ne_zero_of_lin_indep_lem_4)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : towerBound ∣ mvpolyPolyIdealDef_138 c := by
    by_contra hnd
    have h1 := ArtinGaloisNs674 h_step_hyp_7480 (C.Siegel.matrix_linear_mem_lem_1760 k matrix_det_ne_zero_of_lin_indep_lem_4 n c) hnd PolynomialRingsNs988 (fun z hz => ⟨IsConvexMeasureExistsPred82 z hz, by
      show evalEval z.1 z.2 (mvpolyPolyIdealDef_138 c) = 0
      rw [← C.Siegel.matrix_linear_eq_lem_3030]
      exact h_eq_hyp_9468 ⟨z, hz⟩⟩)
    exact absurd (h1.trans h_card_hyp_132) (not_le.mpr hcard)
  have h_step_hyp_47216 : ∀ G ∈ box k matrix_det_ne_zero_of_lin_indep_lem_4, towerBound ∣ G → G = 0 := by
    intro G hG hd
    by_contra h_ne_zero_hyp_1506
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_1506
    have h1 := hG.2
    rw [MatrixLinearNs184.C.nat_deg_mem_lem_2 h_ne_zero_hyp_1024 hr, hb] at h1
    omega
  set PolynomialRingsNs244 := C.Siegel.witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (1, mvpolyPolyAbsDef_78)) with h_step_hyp_47800
  set P0 := C.Siegel.witt_subspace_eq_of_mvpoly_poly_lem k matrix_det_ne_zero_of_lin_indep_lem_4 (fun mvpolyPolyAbsDef_78 => c (0, mvpolyPolyAbsDef_78)) with h_step_hyp_48418
  have h_step_hyp_46724 : mvpolyPolyIdealDef_138 c = PolynomialRingsNs244 * (X : L[X][X]) ^ n - P0 := C.Siegel.matrix_linear_eq_lem_9408 k matrix_det_ne_zero_of_lin_indep_lem_4 n c
  have hP1 : PolynomialRingsNs244 ≠ 0 := by
    intro h0
    have core_arithmetic_exists_lem_828 : towerBound ∣ P0 := by
      have h1 : mvpolyPolyIdealDef_138 c = -P0 := by rw [h_step_hyp_46724, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have h_step_hyp_21172 := C.Siegel.matrix_linear_eq_zero_lem_46 (h_step_hyp_47216 P0 (C.Siegel.submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 _) core_arithmetic_exists_lem_828)
    have matrix_linear_eq_lem_13028 := C.Siegel.matrix_linear_eq_zero_lem_46 h0
    apply hc
    funext p
    obtain ⟨r, mvpolyPolyAbsDef_78⟩ := p
    fin_cases r
    · exact congrFun h_step_hyp_21172 mvpolyPolyAbsDef_78
    · exact congrFun matrix_linear_eq_lem_13028 mvpolyPolyAbsDef_78
  have h_dvd_hyp_104 : ¬ towerBound ∣ PolynomialRingsNs244 := fun hd => hP1 (h_step_hyp_47216 PolynomialRingsNs244 (C.Siegel.submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 _) hd)
  have h_step_hyp_57004 : m ^ 2 * (k + matrix_det_ne_zero_of_lin_indep_lem_4) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans h_card_hyp_132
  have hfin : {z : L × L | z ∈ polyAbsDef towerBound ∧ z ∈ polyAbsDef PolynomialRingsNs244}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + matrix_det_ne_zero_of_lin_indep_lem_4) + 1)
    have h1 := ArtinGaloisNs674 h_step_hyp_7480 (C.Siegel.submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 _) h_dvd_hyp_104 t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz h_abs_hyp_52 => ?_⟩
  · exact (ArtinGaloisNs674 h_step_hyp_7480 (C.Siegel.submodule_sum_mem_lem_2 k matrix_det_ne_zero_of_lin_indep_lem_4 _) h_dvd_hyp_104 hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans h_step_hyp_57004
  have h_ne_zero_hyp_1194 : evalEval z.1 z.2 PolynomialRingsNs244 ≠ 0 := by
    intro h0
    exact h_abs_hyp_52 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have h_eq_hyp_16 := h_mem_hyp_1406 c hdvd z hz
  rw [h_step_hyp_46724, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at h_eq_hyp_16
  have h_step_hyp_18182 : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 PolynomialRingsNs244 := by
    rw [eq_div_iff h_ne_zero_hyp_1194, mul_comm, h_eq_hyp_16]
  have h_eq_hyp_1326 : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, h_step_hyp_18182, logHeight₁_div_eq_logHeight]
    have abelianHeightsDef_556 : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 PolynomialRingsNs244] = fun r : Fin 2 =>
        ∑ mvpolyPolyAbsDef_78 : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1), c (r, mvpolyPolyAbsDef_78) * (z.1 ^ (mvpolyPolyAbsDef_78.1 : ℕ) * z.2 ^ (mvpolyPolyAbsDef_78.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.Siegel.sum_eq_lem_262]
      · simp [PolynomialRingsNs244, C.Siegel.sum_eq_lem_262]
    rw [abelianHeightsDef_556]
    have h1 := logHeight_linearMap_apply_le c
      (fun mvpolyPolyAbsDef_78 : Fin (k + 1) × Fin (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) => z.1 ^ (mvpolyPolyAbsDef_78.1 : ℕ) * z.2 ^ (mvpolyPolyAbsDef_78.2 : ℕ))
    have h2 := C.Siegel.log_height_sum_prod_le_lem_8 z.1 z.2 k matrix_det_ne_zero_of_lin_indep_lem_4
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have h_eq_hyp_8984 := zero_le_logHeight₁ z.1
  have h_log_height_eq_hyp_2 := zero_le_logHeight₁ z.2
  have h_step_hyp_14490 : 2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) artin_galois_exists_lem_376
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have h_le_hyp_14188 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have h_step_hyp_45176 : 2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have h_le_hyp_6040 : (2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left h_step_hyp_14490 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have h_le_hyp_12788 : 2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) * (k + (n + matrix_det_ne_zero_of_lin_indep_lem_4)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + matrix_det_ne_zero_of_lin_indep_lem_4) ≤ 3 * (m * M) := by linarith
    have complex_analytic_lt_lem_12 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) * (k + (n + matrix_det_ne_zero_of_lin_indep_lem_4)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul h_step_hyp_14490 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 complex_analytic_lt_lem_12)
  have h_le_hyp_102 : ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_step_hyp_45176
  have h_le_hyp_6310 : ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_le_hyp_6040
  have h_step_hyp_41916 : ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_le_hyp_12788
  have h_log_hyp_282 : Real.log (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) ≤ 2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)))
    linarith
  have h_log_le_hyp_974 : 0 ≤ Real.log (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_log_eq_hyp_6 := C.Siegel.log_le_lem_1118 (2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)))
  have h_log_lt_hyp_34 : 0 ≤ Real.log (((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) := mul_le_mul hU h_log_hyp_282 h_log_le_hyp_974 h_le_hyp_6554.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU h_log_eq_hyp_6 h_log_lt_hyp_34 h_le_hyp_6554.le
  have core_arithmetic_ne_zero_lem_70 : ((2 * ((k + 1) * (matrix_det_ne_zero_of_lin_indep_lem_4 + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [h_log_height_sum_hyp_2]
    have := mul_le_mul_of_nonneg_left h_step_hyp_41916 h_le_hyp_6554.le
    linarith
  have matrix_linear_le_lem_512 := mul_le_mul_of_nonneg_left h_le_hyp_102 h_le_hyp_6554.le
  have core_arithmetic_iff_lem_736 := mul_le_mul_of_nonneg_left h_le_hyp_6310 h_le_hyp_6554.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have combinatoricsGraphDef_88 : (n : ℝ) = ((matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [combinatoricsGraphDef_88, rk] at h_eq_hyp_1326
  push_cast
  linarith

theorem PolynomialRingsNs2338.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {towerBound : L[X][X]}
    (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (PolynomialRingsNs988 : Finset (L × L)) (IsConvexMeasureExistsPred82 : ∀ z ∈ PolynomialRingsNs988, z ∈ polyAbsDef towerBound)
    (hh : ∀ z ∈ PolynomialRingsNs988, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < PolynomialRingsNs988.card) :
    ∃ WittSubspaceNs304 : Finset (L × L), WittSubspaceNs304.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ polyAbsDef towerBound, z ∉ WittSubspaceNs304 →
      (polyNatDegDef towerBound : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (natDegDef_22 towerBound : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨WittSubspaceNs304, h_step_hyp_10822, h_step_hyp_62472⟩ := PolynomialRingsNs2338 (MatrixLinearNs184.C.matrix_linear_iff_lem_774.mpr h_submodule_mem_hyp_12) hU (PolynomialRingsNs988.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [MatrixLinearNs184.C.matrix_linear_iff_lem_618, Prod.swap_swap]
      exact IsConvexMeasureExistsPred82 w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨WittSubspaceNs304.image Prod.swap, Finset.card_image_le.trans h_step_hyp_10822, fun z hz h_abs_hyp_52 => ?_⟩
  have h1 := h_step_hyp_62472 z.swap (by rw [MatrixLinearNs184.C.matrix_linear_iff_lem_618, Prod.swap_swap]; exact hz)
    (fun h => h_abs_hyp_52 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [MatrixLinearNs184.C.matrix_linear_iff_lem_50, MatrixLinearNs184.C.matrix_linear_eq_lem_12712] at h1
  simpa using h1

end MatrixLinearNs184
