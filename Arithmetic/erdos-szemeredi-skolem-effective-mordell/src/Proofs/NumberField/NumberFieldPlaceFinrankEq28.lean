module
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.NumberField.NumberFieldPlaceValuationEq4
public import Proofs.NumberField.NumberFieldISupLe
public import Proofs.NumberField.NumberFieldFinrankFinsetEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem eq_of_place_lem_86 (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem eq_of_place_lem_102 (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sum_eq_zero_lem_25 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, auxDef_9410 a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [auxDef_9410, h]

private theorem of_finset_sum_lem_5 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    finsetSumDef_128 (auxDef_9410 a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, auxDef_9410 a x j ≠ 0 := by
    intro J aux_sym_5952 h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (auxDef_9410 a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [auxDef_9410, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := aux_sym_5952
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 h_step_33445
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => h_step_33445 ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, auxDef_9410 a x j + ∑ j ∈ Iᶜ, auxDef_9410 a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sum_eq_zero_lem_25 a x h
    intro aux_sym_6647
    rw [aux_sym_6647, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem aux_eq_lem_8937 {n : ℕ} (a : Fin n → K) :
    aux_decl_372 (Fin.cons (-1) a : Fin (n + 1) → K) = aux_decl_372 (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      placeISupDef_2 w (Fin.cons (-1) a : Fin (n + 1) → K) = placeISupDef_2 w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold placeISupDef_2
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [eq_of_place_lem_86]
    · simp
  have aux_sym_6589 : ∀ v : FinitePlace K,
      placeISupDef v (Fin.cons (-1) a : Fin (n + 1) → K) = placeISupDef v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold placeISupDef
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [eq_of_place_lem_102]
    · simp
  simp only [aux_decl_372, auxDef_2074, hw, aux_sym_6589]

private theorem aux_le_lem_7904 {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    aux_sym_9179 x ≤ aux_decl_372 (auxDef_9410 a x) + n * aux_sym_9179 a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (aux_lem_8541 K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      auxDef_9410 a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [auxDef_9410]
  rw [e, aux_eq_lem_8937] at h
  exact h

private theorem aux_le_lem_5786 {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (h_step_41509 : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, h_step_41509]

private theorem finrank_log_le_of_place_lem_3 {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, placeFinsetDef_5 T (x i)) (ha : ∀ i, a i ≠ 0) :
    placeFinrankIdealDef_2 (auxDef_9410 a x) ≤ Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) + 2 * n * aux_sym_9179 a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have aux_sym_6804 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let aux_sym_7642 : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [aux_sym_6804 v, le_rfl]
  have aux_sym_4786 : ∀ v, 0 ≤ aux_sym_7642 v := fun v => by
    dsimp only [aux_sym_7642]
    split_ifs
    exacts [aux_sym_6804 v, le_rfl]
  have h_step_41509 : ∀ v, 0 ≤ aux_sym_7642 v + ∑ i, g i v := fun v =>
    add_nonneg (aux_sym_4786 v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v aux_sym_6589 => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact aux_sym_6589 (by simp [g, h])
  have hTs : Function.HasFiniteSupport aux_sym_7642 := by
    refine T.finite_toSet.subset fun v aux_sym_6589 => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact aux_sym_6589 (by simp [aux_sym_7642, h'])
  have h_step_10697 : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have h_step_22058 : Function.HasFiniteSupport fun v => aux_sym_7642 v + ∑ i, g i v := hTs.add h_step_10697
  have key : ∀ v : FinitePlace K, (∃ i j, v (auxDef_9410 a x i) ≠ v (auxDef_9410 a x j)) →
      N v ≤ aux_sym_7642 v + ∑ i, g i v := by
    intro v aux_sym_8036
    by_cases hT : v ∈ T
    · have e : aux_sym_7642 v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra aux_sym_3246
        push_neg at aux_sym_3246
        obtain ⟨i, j, hij⟩ := aux_sym_8036
        have h1 : ∀ k, v (auxDef_9410 a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [auxDef_9410, eq_of_place_lem_102]
          · simp [auxDef_9410, aux_sym_3246 m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [aux_sym_4786 v]
  have h_step_3337 : ∑ᶠ v, aux_sym_7642 v = Real.log (placeIdealFinsetDef T) := by
    rw [finsum_eq_sum_of_support_subset aux_sym_7642 (s := T) fun v aux_sym_6589 => ?_]
    · rw [placeIdealFinsetDef, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v aux_sym_6589 => if_pos aux_sym_6589
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact aux_sym_6589 (by simp [aux_sym_7642, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * aux_sym_9179 a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (aux_lem_3999 K).2.2.2.2 (a i) (ha i)
    have hc := aux_lem_15498 K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold placeFinrankIdealDef_2
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ h_step_22058 fun v => aux_le_lem_5786 (key v) (h_step_41509 v)) ?_
  · refine h_step_22058.subset fun v aux_sym_6589 => ?_
    by_contra h
    have h0 : aux_sym_7642 v + ∑ i, g i v = 0 := by simpa using h
    apply aux_sym_6589
    dsimp only
    split_ifs with hP
    · have := key v hP
      have h_step_34140 : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [aux_sym_6804 v]
    · rfl
  rw [finsum_add_distrib hTs h_step_10697, h_step_3337,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * aux_sym_9179 a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) + 2 * n * aux_sym_9179 a) * (Module.finrank ℚ K : ℝ) =
      Real.log (placeIdealFinsetDef T) + n * (2 * aux_sym_9179 a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem aux_lem_18694 : numberFieldPlaceFinrankDef_12 := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨of_finset_sum_lem_5 a x hsum hI, finrank_log_le_of_place_lem_3 T a x hx ha,
    aux_le_lem_7904 a x ha⟩

end aux_sym_5167.AuxNs191.AuxNs380
