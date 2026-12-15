module
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart2
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic1812
public import Proofs.AbelianHeights.Subspace2LogHeightFinrankPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem fin_place_eq_of_inf_place_lem_2 (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem sum_eq_zero_of_fin_place_lem (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sum_eq_zero_lem_116 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, wittSubspaceDef_726 a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [wittSubspaceDef_726, h]

private theorem witt_subspace_prop_of_sum_lem_14 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    IsSumNeZeroPred34 (wittSubspaceDef_726 a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, wittSubspaceDef_726 a x j ≠ 0 := by
    intro J matrix_eq_zero_lem_168 h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (wittSubspaceDef_726 a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [wittSubspaceDef_726, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := matrix_eq_zero_lem_168
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 h_step_hyp_37866
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => h_step_hyp_37866 ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, wittSubspaceDef_726 a x j + ∑ j ∈ Iᶜ, wittSubspaceDef_726 a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sum_eq_zero_lem_116 a x h
    intro witt_subspace_eq_zero_lem_174
    rw [witt_subspace_eq_zero_lem_174, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem witt_subspace_eq_lem_1928 {n : ℕ} (a : Fin n → K) :
    affineHeight (Fin.cons (-1) a : Fin (n + 1) → K) = affineHeight (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      infiniteNorm w (Fin.cons (-1) a : Fin (n + 1) → K) = infiniteNorm w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold infiniteNorm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fin_place_eq_of_inf_place_lem_2]
    · simp
  have core_arithmetic_eq_lem_15176 : ∀ v : FinitePlace K,
      finiteNorm v (Fin.cons (-1) a : Fin (n + 1) → K) = finiteNorm v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold finiteNorm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sum_eq_zero_of_fin_place_lem]
    · simp
  simp only [affineHeight, relativeLogHeight, hw, core_arithmetic_eq_lem_15176]

private theorem witt_subspace_le_lem_1002 {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    formHeight x ≤ affineHeight (wittSubspaceDef_726 a x) + n * formHeight a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (finrank_lt_lem_36 K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      wittSubspaceDef_726 a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [wittSubspaceDef_726]
  rw [e, witt_subspace_eq_lem_1928] at h
  exact h

private theorem witt_subspace_le_lem_728 {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (h_ne_zero_hyp_1506 : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, h_ne_zero_hyp_1506]

private theorem finrank_log_le_of_fin_place_lem_2 {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, IsFinPlaceFinPlaceNeZeroPred T (x i)) (ha : ∀ i, a i ≠ 0) :
    IsFinPlaceIdealNormIdealExistsPred4 (wittSubspaceDef_726 a x) ≤ Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have val_fld_4070 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let artinGaloisDef_1138 : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [val_fld_4070 v, le_rfl]
  have val_fld_2864 : ∀ v, 0 ≤ artinGaloisDef_1138 v := fun v => by
    dsimp only [artinGaloisDef_1138]
    split_ifs
    exacts [val_fld_4070 v, le_rfl]
  have h_ne_zero_hyp_1506 : ∀ v, 0 ≤ artinGaloisDef_1138 v + ∑ i, g i v := fun v =>
    add_nonneg (val_fld_2864 v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact core_arithmetic_eq_lem_15176 (by simp [g, h])
  have hTs : Function.HasFiniteSupport artinGaloisDef_1138 := by
    refine T.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact core_arithmetic_eq_lem_15176 (by simp [artinGaloisDef_1138, h'])
  have h_finite_hyp_40 : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have h_le_hyp_6126 : Function.HasFiniteSupport fun v => artinGaloisDef_1138 v + ∑ i, g i v := hTs.add h_finite_hyp_40
  have key : ∀ v : FinitePlace K, (∃ i j, v (wittSubspaceDef_726 a x i) ≠ v (wittSubspaceDef_726 a x j)) →
      N v ≤ artinGaloisDef_1138 v + ∑ i, g i v := by
    intro v coeff_ne_zero_of_val_lem
    by_cases hT : v ∈ T
    · have e : artinGaloisDef_1138 v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra core_arithmetic_eq_lem_7230
        push_neg at core_arithmetic_eq_lem_7230
        obtain ⟨i, j, hij⟩ := coeff_ne_zero_of_val_lem
        have h1 : ∀ k, v (wittSubspaceDef_726 a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [wittSubspaceDef_726, sum_eq_zero_of_fin_place_lem]
          · simp [wittSubspaceDef_726, core_arithmetic_eq_lem_7230 m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [val_fld_2864 v]
  have h_eq_hyp_538 : ∑ᶠ v, artinGaloisDef_1138 v = Real.log (finPlaceIdealNormIdealDef_4 T) := by
    rw [finsum_eq_sum_of_support_subset artinGaloisDef_1138 (s := T) fun v core_arithmetic_eq_lem_15176 => ?_]
    · rw [finPlaceIdealNormIdealDef_4, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => if_pos core_arithmetic_eq_lem_15176
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact core_arithmetic_eq_lem_15176 (by simp [artinGaloisDef_1138, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * formHeight a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (witt_subspace_eq_lem_386 K).2.2.2.2 (a i) (ha i)
    have hc := core_arithmetic_eq_lem_11962 K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold IsFinPlaceIdealNormIdealExistsPred4
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ h_le_hyp_6126 fun v => witt_subspace_le_lem_728 (key v) (h_ne_zero_hyp_1506 v)) ?_
  · refine h_le_hyp_6126.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    have h0 : artinGaloisDef_1138 v + ∑ i, g i v = 0 := by simpa using h
    apply core_arithmetic_eq_lem_15176
    dsimp only
    split_ifs with hP
    · have := key v hP
      have h_step_hyp_38658 : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [val_fld_4070 v]
    · rfl
  rw [finsum_add_distrib hTs h_finite_hyp_40, h_eq_hyp_538,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * formHeight a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a) * (Module.finrank ℚ K : ℝ) =
      Real.log (finPlaceIdealNormIdealDef_4 T) + n * (2 * formHeight a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem witt_subspace_ne_zero_lem_170 : FinPlaceFinrankLogStruct := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨witt_subspace_prop_of_sum_lem_14 a x hsum hI, finrank_log_le_of_fin_place_lem_2 T a x hx ha,
    witt_subspace_le_lem_1002 a x ha⟩

end Arithmetic2.Roth.Subspace2
