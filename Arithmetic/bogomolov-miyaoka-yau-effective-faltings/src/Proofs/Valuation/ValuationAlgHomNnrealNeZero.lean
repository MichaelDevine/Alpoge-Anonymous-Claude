import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_sym_3292.aux_lem_375 (hB : AuxNs311 L t) (b : aux_sym_3292 L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.aux_lem_6
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < aux_sym_6360 (b.1 c0) := (iff_of_nnreal_lem_11 hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have h_step_28023 : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : aux_sym_6360 s' < aux_sym_6360 (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((iff_of_nnreal_lem_7 hs1.ne' hs'.ne').mp hh) (not_le.mpr h_step_28023)
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at aux_sym_1386
  rw [lt_div_iff₀ hlr] at aux_sym_5010
  obtain ⟨ξ, hξ⟩ := hB.aux_lem_159 (c0 ^ q.num) q.den_pos
  have h_step_12211 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have aux_sym_10642 : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_12211
  have key : aux_sym_6360 (b.1 ξ) = q * aux_sym_6360 (b.1 c0) := by
    have e := congrArg (fun y => aux_sym_6360 (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, aux_lem_27474, aux_eq_lem_2543] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, h_step_12211, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (iff_of_nnreal_lem_7 hs1.ne' aux_sym_10642).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (iff_of_nnreal_lem_7 aux_sym_10642 hs'.ne').mpr hh
    linarith

end Dense

theorem aux_decl_989 {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (aux_sym_8036 : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have aux_sym_8343 := hs a ha
    have h1 : a ≠ f a := (aux_sym_8036 a ha).symm
    have aux_sym_9805 := lt_trichotomy a (f a)
    have aux_sym_9286 : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, aux_sym_8343, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have aux_sym_1270 : t ⊆ s := Finset.filter_subset _ _
  have aux_sym_4289 : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (aux_sym_1270 hat), (key a (aux_sym_1270 hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (aux_sym_1270 ha), ← hf a' (aux_sym_1270 ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card aux_sym_1270
  rw [aux_sym_4289, Finset.card_image_of_injOn hinj] at hc
  omega

namespace AuxNs4021
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem aux_eq_lem_16600 (h : AuxNs4021 b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem alg_hom_eq_lem_94 (h : AuxNs4021 b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem aux_eq_lem_9648 (h : AuxNs4021 b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.alg_hom_eq_lem_94]

theorem aux_sym_356 (h : AuxNs4021 b w z) : z ≠ 0 := by
  intro hz
  have := h.aux_eq_lem_16600
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem aux_decl_130 (h : AuxNs4021 b w z) : AuxNs4021 b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.aux_sym_356
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.aux_eq_lem_16600, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.aux_eq_lem_16600, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem aux_lem_71 (h : AuxNs4021 b w z) {e : Ω} (he : b e = 1) : AuxNs4021 b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.aux_eq_lem_9648, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem aux_lem_546 (h : AuxNs4021 b w z) {z' : F} (hz : w (z' - z) < 1) : AuxNs4021 b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem alg_hom_eq_lem_238 {x : F} {c : Ω} (hc : c ≠ 0) (h : AuxNs4021 b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end AuxNs4021

namespace AuxNs5357
variable {L : Type} [Field L] (S : AuxNs5357 L)

theorem sum_eq_lem_11 : ∑ i, S.val i = S.aux_decl_114.card := by
  unfold AuxNs5357.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem sum_eq_lem_145 {N : Type} [AddCommMonoid N] (g : S.aux_sym_10325 → N) :
    ∑ β ∈ S.aux_decl_114, g (S.aux_sym_2786 β) = ∑ β ∈ S.aux_decl_114, g β :=
  Finset.sum_nbij' S.aux_sym_2786 S.aux_sym_2786 (fun _ h => S.aux_sym_1375.mpr h) (fun _ h => S.aux_sym_1375.mpr h)
    (fun β _ => S.aux_sym_5386 β) (fun β _ => S.aux_sym_5386 β) (fun _ _ => rfl)

theorem sum_eq_of_finset_lem_35 (E : ∀ i, AuxNs84 L (S.K i)) (T : Finset S.aux_sym_10325)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.aux_sym_10325) ∈ T) :
    ∑ i, (E i).aux_sym_377 = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).aux_sym_377 = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold AuxNs84.aux_sym_377
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end AuxNs5357

namespace AuxStruct121
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

def aux_sym_347 (β : S.aux_sym_10325) (D : AuxNs84 Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem aux_eq_zero_lem_2 {β : S.aux_sym_10325} {D : AuxNs84 Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.aux_sym_347 β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem sum_eq_of_finset_lem_56 (D : AuxNs84 Ω F) (T : Finset S.aux_sym_10325) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.aux_sym_377 = ∑ β ∈ T, M.aux_sym_347 β D := by
  unfold aux_sym_347 AuxNs84.aux_sym_377 Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem sum_eq_lem_873 (D : AuxNs84 Ω F) (β : S.aux_sym_10325) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.aux_sym_347 β D + if β ∈ S.aux_decl_114 then M.aux_sym_347 (S.aux_sym_2786 β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold aux_sym_347 Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have aux_sym_8036 : S.aux_sym_2786 β ≠ β := S.aux_iff_lem_1779.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm aux_sym_8036]
    · by_cases h2 : M.sp x = S.aux_sym_2786 β <;> simp [h1, h2, aux_sym_8036]
  · have ho : S.aux_sym_2786 β = β := S.aux_iff_lem_272.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem aux_eq_lem_8260 (E : AuxNs84 Ω F) (i : S.ι) (P : aux_sym_9762 L (S.K i)) : M.push E i P = M.aux_sym_347 ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : aux_sym_9762 L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [AuxNs84.aux_eq_lem_7444 _ hfin P]
  rfl

theorem aux_eq_zero_lem_553 (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.aux_eq_lem_8260]
  simp [aux_sym_347]

theorem sum_eq_lem_859 (E : AuxNs84 Ω F) : ∑ i, (M.push E i).aux_sym_377 = E.aux_sym_377 := by
  rw [S.sum_eq_of_finset_lem_35 (M.push E) (E.support.image M.sp) ?_,
    M.sum_eq_of_finset_lem_56 E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.aux_eq_lem_8260 E β.1 β.2
  · intro i P hP
    rw [M.aux_eq_lem_8260] at hP
    by_contra hno
    exact hP (M.aux_eq_zero_lem_2 fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [AuxNs699 Ω F]

theorem aux_eq_zero_lem_868 (hC : AuxNs2638) (β : S.aux_sym_10325) : M.aux_sym_4293 β 1 = 0 := by
  have := M.alg_hom_eq_zero_lem_7 hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem sum_prod_eq_of_finset_lem_28 (hC : AuxNs2638) (β : S.aux_sym_10325) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.aux_sym_4293 β (∏ i ∈ s, g i) = ∑ i ∈ s, M.aux_sym_4293 β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.aux_eq_zero_lem_868 hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.aux_lem_11892 hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem sum_prod_eq_lem_40 (hC : AuxNs2638) (β : S.aux_sym_10325) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.aux_sym_4293 β (f.prod g) = f.sum fun a m => M.aux_sym_4293 β (g a m) :=
  M.sum_prod_eq_of_finset_lem_28 hC β _ _ hg

end AuxStruct121

theorem AuxNs270.eq_of_valuation_nnreal_lem_24 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem AuxNs270.lt_of_valuation_nnreal_lem_2 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := AuxNs270.eq_of_valuation_nnreal_lem_24 v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem AuxNs270.lt_of_valuation_nnreal_lem_3 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, AuxNs270.eq_of_valuation_nnreal_lem_24 v h', mul_one]
  exact h

section h_step_20867
variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

theorem aux_sym_9762.aux_eq_zero_lem_2154 (hC : AuxNs2638) {a : F} (h : P.aux_decl_218 1 (a - 1)) : P.aux_sym_61 a = 0 := by
  by_cases aux_sym_4153 : a - 1 = 0
  · rw [sub_eq_zero.mp aux_sym_4153]
    exact P.aux_lem_603 hC.aux_sym_7194
  · have h1 : 1 ≤ P.aux_sym_61 (a - 1) := (P.aux_iff_lem_967 aux_sym_4153).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.aux_lem_25731 hC one_ne_zero (by rw [P.aux_lem_603 hC.aux_sym_7194]; omega), P.aux_lem_603 hC.aux_sym_7194]

theorem aux_sym_9762.aux_ne_zero_lem_919 (hC : AuxNs2638) {a : F} (h : P.aux_decl_218 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.aux_sym_285 hC.aux_sym_7194, P.aux_lem_603 hC.aux_sym_7194] at h
    omega

theorem aux_sym_9762.aux_lem_28293 (hC : AuxNs2638) {a : F} (h : P.aux_decl_218 1 (a - 1)) : P.aux_decl_218 1 (a⁻¹ - 1) := by
  have h0 := P.aux_eq_zero_lem_2154 hC h
  have ha := P.aux_ne_zero_lem_919 hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_7075 hC.aux_sym_7194 h) (P.aux_lem_32867 hC ha h0)

theorem aux_sym_9762.aux_lem_10048 (hC : AuxNs2638) {a a' : F} (h : P.aux_decl_218 1 (a - 1)) (h' : P.aux_decl_218 1 (a' - 1)) :
    P.aux_decl_218 1 (a * a' - 1) := by
  have h0 : P.aux_decl_218 0 a' := Or.inr (P.aux_eq_zero_lem_2154 hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.aux_sym_3120 k F P 1 _ _ (by simpa using P.aux_sym_1014 hC.aux_sym_7194 h h0) h'

end h_step_20867

namespace AuxStruct121
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
variable {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {b : Valuation Ω ℝ≥0} {β : S.aux_sym_10325} {u u' : F}

theorem One.aux_sym_356 (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.aux_eq_lem_3950 (h : M.One b β u) : M.v (S.aux_sym_2786 β).1 u = 1 :=
  (h.2 (S.aux_sym_2786 β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.aux_lem_8092 (h : M.One b β u) : u ∈ M.AuxStruct4 β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.aux_eq_lem_3950.le⟩

theorem One.aux_mem_lem_1746 (hC : AuxNs2638) (h : M.One b β u) : u⁻¹ ∈ M.AuxStruct4 β := by
  have hu := h.aux_sym_356
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.aux_eq_lem_15486 hC.aux_sym_7194 hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.aux_eq_lem_3950, inv_one]

theorem aux_lem_26681 (hC : AuxNs2638) (hV : AuxStruct159 b M.toAuxStruct285) (β : S.aux_sym_10325) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.aux_lem_603 hC.aux_sym_7194, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.aux_lem_319 hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.aux_lem_22769, sub_self]
    exact Or.inl rfl

theorem One.aux_decl_130 (hC : AuxNs2638) (hV : AuxStruct159 b M.toAuxStruct285) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.aux_sym_356
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.aux_eq_lem_15486 hC.aux_sym_7194 hu, h0, neg_zero], ?_⟩
    rw [x.aux_sym_63 hC hu h0]
    exact AuxNs270.lt_of_valuation_nnreal_lem_2 b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.aux_eq_lem_11444 h0]
    exact β'.2.aux_lem_28293 hC h1

theorem One.mul (hC : AuxNs2638) (hV : AuxStruct159 b M.toAuxStruct285) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.aux_sym_356
  have hu' := h'.aux_sym_356
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨h_step_51736, h_step_48525⟩ := h'.1 x hx
    refine ⟨by rw [hC.aux_sym_7194 Ω F x u u' hu hu', h0, h_step_51736, add_zero], ?_⟩
    rw [x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr h0.symm.le) (Or.inr h_step_51736.symm.le)]
    exact AuxNs270.lt_of_valuation_nnreal_lem_3 b h1 h_step_48525
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨h_step_51736, h_step_48525⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, h_step_51736, mul_one], ?_⟩
    rw [hV.aux_sym_6601 β'.1 u u' h0.le h_step_51736.le]
    exact β'.2.aux_lem_10048 hC h1 h_step_48525

theorem aux_iff_lem_86 : M.One b (S.aux_sym_2786 β) u ↔ M.One b β u := by
  unfold One
  simp only [M.aux_sym_5876, S.aux_sym_5386]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.eq_of_valuation_nnreal_lem_31 (hC : AuxNs2638) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.AuxStruct4 β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.aux_lem_8092
  have h2 := hw _ (h.aux_mem_lem_1746 hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.aux_sym_356, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end AuxStruct121

section auxDef_2724
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
variable {S : AuxNs5357 L} {X : Frame Ω F}

theorem AuxNs6188.eq_of_valuation_alg_hom_lem_11 {b : Valuation Ω ℝ≥0} {M : AuxStruct121 Ω F S} (h : AuxNs6188 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.aux_sym_10325} {a : F} (ha : a ∈ M.AuxStruct4 β) :
    β.2.val (M.red β.1 a) = (S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 a) := by
  obtain ⟨x, hx⟩ := h.aux_sym_6565 β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.aux_sym_2786 β) a (by rw [M.aux_lem_29337]; exact ha)).2 x (M.aux_sym_5876.mpr hx)
  by_contra aux_sym_8036
  have hb1 := hb _ (sub_ne_zero.mpr aux_sym_8036)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 a)) =
      (x.val a - algebraMap L Ω ((S.aux_sym_2786 β).2.val (M.red (S.aux_sym_2786 β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem AuxNs6188.ne_zero_of_valuation_nnreal_lem_5 {b : Valuation Ω ℝ≥0} {M : AuxStruct121 Ω F S} (h : AuxNs6188 X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.toAuxStruct159.aux_eq_lem_1998, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem AuxNs6188.finset_ne_zero_of_valuation_nnreal_lem {b : Valuation Ω ℝ≥0} {M : AuxStruct121 Ω F S} (h : AuxNs6188 X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [aux_sym_8999] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.toAuxStruct159.aux_eq_lem_1998]
  rw [e, ← NNReal.mul_finset_sup, aux_sym_8999]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem AuxNs6188.aux_eq_lem_13968 {t : Ω} (hC : AuxNs2638) (hR : GaloisFinrankAlgHomStruct L t) {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S}
    (h : AuxNs6188 X b.1 M) (i : S.ι) (P : aux_sym_9762 L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.aux_sym_61 (M.red i (c • a)) = P.aux_sym_61 (M.red i (c' • a)) := by
  have hV := h.toAuxStruct159
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have aux_sym_5336 := hc
  have aux_sym_5555 := hc'
  rw [hV.aux_eq_lem_1998] at aux_sym_5336 aux_sym_5555
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at aux_sym_5336
    exact zero_ne_one aux_sym_5336
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at aux_sym_5336
    exact zero_ne_one aux_sym_5336
  have h_step_51704 : b.1 c = b.1 c' := mul_right_cancel₀ hva (aux_sym_5336.trans aux_sym_5555.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← h_step_51704, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have h_step_44341 : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have aux_sym_4595 : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [aux_sym_4595, Algebra.smul_def (c' / c), hV.aux_sym_6601 i _ _ (by rw [hV.ext, hbe]) hf,
    hV.alg_hom_eq_lem_282 (b.alg_hom_le_lem e0) he0, P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 h_step_44341]

end auxDef_2724

end aux_sym_5167.AuxNs6291
