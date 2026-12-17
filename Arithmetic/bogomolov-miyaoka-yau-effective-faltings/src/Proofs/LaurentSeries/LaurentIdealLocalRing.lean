import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace LaurentIdealNs

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def sum_aux_6 {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def laurentFinsetSumDef {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def AuxNs3962 (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma coeff_sum_eq_of_finset_lem_8 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (laurentFinsetSumDef s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [laurentFinsetSumDef, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma of_finset_lem_72 {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : AuxNs3962 m (laurentFinsetSumDef s e d) := by
  intro i hi
  rw [coeff_sum_eq_of_finset_lem_8]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma of_laurent_lem_11 {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : AuxNs3962 n x) :
    AuxNs3962 m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma of_laurent_lem_36 {n : ℤ} {x y : LaurentSeries k} (hx : AuxNs3962 n x)
    (hy : AuxNs3962 n y) : AuxNs3962 n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma of_laurent_lem_35 {n : ℤ} {x y : LaurentSeries k} (hx : AuxNs3962 n x)
    (hy : AuxNs3962 n y) : AuxNs3962 n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma of_laurent_lem_25 {m n : ℤ} {x y : LaurentSeries k} (hx : AuxNs3962 m x)
    (hy : AuxNs3962 n y) : AuxNs3962 (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma eq_of_laurent_lem_8 {x y : LaurentSeries k} (h : ∀ N, AuxNs3962 N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma of_finset_lem_363 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentFinsetSumDef s e d * laurentFinsetSumDef t e' d' =
      laurentFinsetSumDef (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [laurentFinsetSumDef, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma of_finset_lem_258 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentFinsetSumDef s e d + laurentFinsetSumDef t e' d' =
      laurentFinsetSumDef (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [laurentFinsetSumDef, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : aux_sym_9762 k F)

section AuxNs6470

private lemma aux_sym_210 : P.aux_sym_61 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [aux_sym_9762.aux_sym_61, h0]

private lemma aux_ne_zero_lem_882 {z : F} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [aux_sym_210] at hz
  exact zero_ne_one hz

private lemma aux_lem_27824 {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.aux_decl_218 n a) : P.aux_decl_218 m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [AuxNs699 k F]

private lemma aux_lem_603 (hC : algHomDef_173) : P.aux_sym_61 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma aux_eq_lem_11419 (hM : auxDef_6758) (hC : algHomDef_173) {z : F} (hz : P.aux_sym_61 z = 1) (n : ℤ) :
    P.aux_sym_61 (z ^ n) = n := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  have aux_sym_1276 : ∀ m : ℕ, P.aux_sym_61 (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using aux_lem_603 P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ h_step_18726) h_step_18726, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using aux_sym_1276 m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ h_step_18726)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ h_step_18726) (pow_ne_zero _ h_step_18726)
    rw [h1, aux_lem_603 P hC, aux_sym_1276] at h2
    omega

private lemma aux_sym_1014 (hM : auxDef_6758) {m n : ℤ} {a b : F} (ha : P.aux_decl_218 m a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases aux_sym_3389 : b = 0
  · exact Or.inl (by simp [aux_sym_3389])
  right
  rw [hM k F P a b a0 aux_sym_3389]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left aux_sym_3389
  omega

private lemma alg_hom_lem_216 (hC : algHomDef_173) (c : k) : P.aux_decl_218 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma aux_lem_32590 (hM : auxDef_6758) (hC : algHomDef_173) {z : F} (hz : P.aux_sym_61 z = 1) (n : ℤ) :
    P.aux_decl_218 n (z ^ n) := by
  exact Or.inr (aux_eq_lem_11419 P hM hC hz n).ge

private lemma sum_mem_of_finset_lem_38 (hA : auxDef_4433) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.aux_decl_218 n (x j)) : P.aux_decl_218 n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.aux_decl_218 n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma of_finset_lem_298 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {z : F} (hz : P.aux_sym_61 z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.aux_decl_218 m (sum_aux_6 z s e d) := by
  refine sum_mem_of_finset_lem_38 P hA s _ fun j hj => ?_
  have := aux_sym_1014 P hM (alg_hom_lem_216 P hC (d j)) (aux_lem_32590 P hM hC hz (e j))
  rw [zero_add] at this
  exact aux_lem_27824 P (h j hj) this

private lemma aux_eq_lem_12410 (hM : auxDef_6758) (hC : algHomDef_173) {z : F} (hz : P.aux_sym_61 z = 1) {N : ℤ}
    {a : F} (ha : P.aux_decl_218 N a) : ∃ g, P.aux_decl_218 0 g ∧ a = z ^ N * g := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := aux_sym_1014 P hM (aux_lem_32590 P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ h_step_18726, add_neg_cancel, zpow_zero, one_mul]

end AuxNs6470

private lemma of_finset_lem_26 {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    sum_aux_6 z s e d * sum_aux_6 z t e' d' =
      sum_aux_6 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [sum_aux_6, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma of_finset_lem_137 (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    sum_aux_6 z s e d + sum_aux_6 z t e' d' =
      sum_aux_6 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [sum_aux_6, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma coeff_eq_lem_2 (z f : F) (i : ℤ) : (P.aux_decl_412 z f).coeff i = P.aux_decl_4 z i f := by
  have h : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.aux_sym_61 f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [aux_sym_9762.aux_decl_4, not_le.1 hlt])
  unfold aux_sym_9762.aux_decl_412
  simp only [h, ↓reduceDIte]

private lemma aux_lem_11842 (z f : F) : AuxNs3962 (P.aux_sym_61 f) (P.aux_decl_412 z f) := by
  intro i hi
  rw [coeff_eq_lem_2]
  simp [aux_sym_9762.aux_decl_4, hi]

variable [AuxNs699 k F]

private lemma sum_eq_of_finset_lem_128 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {z : F}
    (hz : P.aux_sym_61 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.aux_decl_218 N (f - sum_aux_6 z s e d)) (i : ℤ) (hi : i < N) :
    P.aux_decl_4 z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have h_step_54061 : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : sum_aux_6 z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [sum_aux_6, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (h_step_54061 j hj.1), hj.2⟩
  have h_step_12352 : P.aux_decl_218 N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine sum_mem_of_finset_lem_38 P hA _ _ fun j hj => ?_
    have := aux_sym_1014 P hM (alg_hom_lem_216 P hC (d j)) (aux_lem_32590 P hM hC hz (e j))
    rw [zero_add] at this
    exact aux_lem_27824 P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, h_step_31969⟩ := aux_eq_lem_12410 P hM hC hz (hA k F P N _ _ h h_step_12352)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← h_step_31969, hsplit]
    ring
  obtain ⟨aux_sym_8976, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases aux_sym_6739 : i < min N m0
  · rw [aux_sym_8976 i aux_sym_6739, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := h_step_54061 j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 aux_sym_6739, hi⟩)

private lemma of_finset_lem_368 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {z : F} (hz : P.aux_sym_61 z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.aux_decl_218 N (f - sum_aux_6 z s e d)) :
    AuxNs3962 N (P.aux_decl_412 z f - laurentFinsetSumDef s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, coeff_eq_lem_2, coeff_sum_eq_of_finset_lem_8, sum_eq_of_finset_lem_128 P hU hM hA hC hz h i hi,
    sub_self]

private lemma eq_of_finset_lem_300 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {z : F}
    (hz : P.aux_sym_61 z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.aux_decl_412 z (sum_aux_6 z s e d) = laurentFinsetSumDef s e d := by
  refine eq_of_laurent_lem_8 fun N => of_finset_lem_368 P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma finset_le_lem_39 (hM : auxDef_6758) (hC : algHomDef_173) (hV : algHomDef_121) {z : F} (hz : P.aux_sym_61 z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.aux_sym_61 f ≤ e j) ∧ P.aux_decl_218 N (f - sum_aux_6 z s e d) := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  have key : ∀ n : ℕ, P.aux_decl_218 0 (P.aux_decl_320 z f n) ∧
      f - sum_aux_6 z (Finset.range n) (fun j => P.aux_sym_61 f + j) (fun j => P.val (P.aux_decl_320 z f j)) =
        z ^ (P.aux_sym_61 f + n) * P.aux_decl_320 z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.aux_decl_218 0 (f * z ^ (-P.aux_sym_61 f))
        by_cases aux_sym_1305 : f = 0
        · exact Or.inl (by simp [aux_sym_1305])
        · have := aux_sym_1014 P hM (Or.inr le_rfl : P.aux_decl_218 (P.aux_sym_61 f) f) (aux_lem_32590 P hM hC hz (-P.aux_sym_61 f))
          rwa [add_neg_cancel] at this
      · simp only [sum_aux_6, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.aux_sym_61 f * (f * z ^ (-P.aux_sym_61 f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.aux_decl_218 0 ((P.aux_decl_320 z f n - algebraMap k F (P.val (P.aux_decl_320 z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := aux_sym_1014 P hM (hV k F P _ hr) (aux_lem_32590 P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : sum_aux_6 z (Finset.range (n + 1)) (fun j => P.aux_sym_61 f + j)
            (fun j => P.val (P.aux_decl_320 z f j)) =
            sum_aux_6 z (Finset.range n) (fun j => P.aux_sym_61 f + j) (fun j => P.val (P.aux_decl_320 z f j)) +
              algebraMap k F (P.val (P.aux_decl_320 z f n)) * z ^ (P.aux_sym_61 f + n) := by
          simp only [sum_aux_6, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.aux_sym_61 f + ((n + 1 : ℕ) : ℤ)) *
          ((P.aux_decl_320 z f n - algebraMap k F (P.val (P.aux_decl_320 z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ h_step_18726]
        field_simp
  refine ⟨Finset.range (N - P.aux_sym_61 f).toNat, fun j => P.aux_sym_61 f + j, fun j => P.val (P.aux_decl_320 z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.aux_sym_61 f).toNat
  rw [heq]
  have := aux_sym_1014 P hM (aux_lem_32590 P hM hC hz (P.aux_sym_61 f + (N - P.aux_sym_61 f).toNat)) hr
  rw [add_zero] at this
  exact aux_lem_27824 P (by omega) this

private lemma aux_eq_lem_8842 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hV : algHomDef_121) {z : F} (hz : P.aux_sym_61 z = 1) (f g : F) :
    P.aux_decl_412 z (f + g) = P.aux_decl_412 z f + P.aux_decl_412 z g := by
  refine eq_of_laurent_lem_8 fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := finset_le_lem_39 P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := finset_le_lem_39 P hM hC hV hz g N
  have hfg : P.aux_decl_218 N (f + g - sum_aux_6 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← of_finset_lem_137]
    have := hA k F P N _ _ hf hg
    rwa [show f - sum_aux_6 z s e d + (g - sum_aux_6 z t e' d') =
      f + g - (sum_aux_6 z s e d + sum_aux_6 z t e' d') by ring] at this
  have h3 := of_finset_lem_368 P hU hM hA hC hz hfg
  rw [← of_finset_lem_258] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentFinsetSumDef s e d) (laurentFinsetSumDef t e' d')]
  exact of_laurent_lem_35 h3 (of_laurent_lem_36 (of_finset_lem_368 P hU hM hA hC hz hf)
    (of_finset_lem_368 P hU hM hA hC hz hg))

private lemma aux_eq_lem_13 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hV : algHomDef_121) {z : F} (hz : P.aux_sym_61 z = 1) (f g : F) :
    P.aux_decl_412 z (f * g) = P.aux_decl_412 z f * P.aux_decl_412 z g := by
  refine eq_of_laurent_lem_8 fun N => ?_
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  obtain ⟨s, e, d, aux_sym_7598, hf⟩ := finset_le_lem_39 P hM hC hV hz f (N - min (P.aux_sym_61 f) (P.aux_sym_61 g))
  obtain ⟨t, e', d', -, hg⟩ := finset_le_lem_39 P hM hC hV hz g (N - min (P.aux_sym_61 f) (P.aux_sym_61 g))
  have hfg : P.aux_decl_218 N (f * g -
      sum_aux_6 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← of_finset_lem_26 h_step_18726]
    have e1 := aux_lem_27824 P (show N ≤ N - min (P.aux_sym_61 f) (P.aux_sym_61 g) + P.aux_sym_61 g by omega) (aux_sym_1014 P hM hf (Or.inr le_rfl : P.aux_decl_218 (P.aux_sym_61 g) g))
    have e2 := aux_lem_27824 P (show N ≤ P.aux_sym_61 f + (N - min (P.aux_sym_61 f) (P.aux_sym_61 g)) by omega) (aux_sym_1014 P hM (of_finset_lem_298 P hM hA hC hz d aux_sym_7598) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - sum_aux_6 z s e d) * g + sum_aux_6 z s e d * (g - sum_aux_6 z t e' d') =
      f * g - sum_aux_6 z s e d * sum_aux_6 z t e' d' by ring] at this
  have h3 := of_finset_lem_368 P hU hM hA hC hz hfg
  rw [← of_finset_lem_363] at h3
  have h1 := of_laurent_lem_11 (show N ≤ N - min (P.aux_sym_61 f) (P.aux_sym_61 g) + P.aux_sym_61 g by omega)
    (of_laurent_lem_25 (of_finset_lem_368 P hU hM hA hC hz hf) (aux_lem_11842 P z g))
  have h2 := of_laurent_lem_11 (show N ≤ P.aux_sym_61 f + (N - min (P.aux_sym_61 f) (P.aux_sym_61 g)) by omega)
    (of_laurent_lem_25 (of_finset_lem_72 d aux_sym_7598) (of_finset_lem_368 P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentFinsetSumDef s e d) (laurentFinsetSumDef t e' d')]
  exact of_laurent_lem_35 h3 (of_laurent_lem_36 h1 h2)

private lemma laurent_alg_hom_eq_lem_12 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {z : F} (hz : P.aux_sym_61 z = 1) (c : k) :
    P.aux_decl_412 z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := eq_of_finset_lem_300 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [sum_aux_6, laurentFinsetSumDef, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma laurent_eq_lem_3 (hU : algHomFinsetSumDef_5) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {z : F} (hz : P.aux_sym_61 z = 1) : P.aux_decl_412 z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := eq_of_finset_lem_300 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [sum_aux_6, laurentFinsetSumDef] using h

end LaurentIdealNs

open LaurentIdealNs in
theorem aux_lem_18695 : auxDef_12960 := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.aux_decl_412 z
            map_one' := ?_
            map_mul' := aux_eq_lem_13 P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := aux_eq_lem_8842 P hU hM hA hC hV hz
            commutes' := laurent_alg_hom_eq_lem_12 P hU hM hA hC hz }, fun _ => rfl,
    laurent_eq_lem_3 P hU hM hA hC hz⟩
  · simpa using laurent_alg_hom_eq_lem_12 P hU hM hA hC hz 1
  · simpa using laurent_alg_hom_eq_lem_12 P hU hM hA hC hz 0

end aux_sym_5167.AuxNs6291
