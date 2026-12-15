import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem (hB : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.witt_subspace_exists_of_log_prime_lem
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < matrixLinearDef_900 (b.1 c0) := (log_iff_lem_10 hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have h_ne_zero_hyp_1010 : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : matrixLinearDef_900 s' < matrixLinearDef_900 (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((log_iff_lem_6 hs1.ne' hs'.ne').mp hh) (not_le.mpr h_ne_zero_hyp_1010)
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at polynomial_rings_eq_lem_774
  rw [lt_div_iff₀ hlr] at norm_le_lem_540
  obtain ⟨ξ, hξ⟩ := hB.polynomial_rings_ne_zero_lem_2 (c0 ^ q.num) q.den_pos
  have h_ne_zero_hyp_416 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have abs_sum_le_lem_246 : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_416
  have key : matrixLinearDef_900 (b.1 ξ) = q * matrixLinearDef_900 (b.1 c0) := by
    have e := congrArg (fun y => matrixLinearDef_900 (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, card_eq_lem_550, log_iff_lem_4] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, h_ne_zero_hyp_416, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (log_iff_lem_6 hs1.ne' abs_sum_le_lem_246).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (log_iff_lem_6 abs_sum_le_lem_246 hs'.ne').mpr hh
    linarith

end Dense

theorem coreArithmeticDef_2784 {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (coeff_ne_zero_of_val_lem : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have matrix_eq_lem_2288 := hs a ha
    have h1 : a ≠ f a := (coeff_ne_zero_of_val_lem a ha).symm
    have det_eq_lem_342 := lt_trichotomy a (f a)
    have measurable_tendsto_eq_fld : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, matrix_eq_lem_2288, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have primeSpectrumIdealPrimeDef : t ⊆ s := Finset.filter_subset _ _
  have artin_galois_eq_lem_3870 : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (primeSpectrumIdealPrimeDef hat), (key a (primeSpectrumIdealPrimeDef hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (primeSpectrumIdealPrimeDef ha), ← hf a' (primeSpectrumIdealPrimeDef ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card primeSpectrumIdealPrimeDef
  rw [artin_galois_eq_lem_3870, Finset.card_image_of_injOn hinj] at hc
  omega

namespace ArtinGaloisNs1820
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem combinatorics_graph_eq_lem_6374 (h : ArtinGaloisNs1820 b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem combinatorics_graph_eq_lem_1312 (h : ArtinGaloisNs1820 b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem combinatorics_graph_ne_zero_lem_302 (h : ArtinGaloisNs1820 b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.combinatorics_graph_eq_lem_1312]

theorem matrix_linear_ne_zero_lem_18 (h : ArtinGaloisNs1820 b w z) : z ≠ 0 := by
  intro hz
  have := h.combinatorics_graph_eq_lem_6374
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem core_arithmetic_eq_lem_90 (h : ArtinGaloisNs1820 b w z) : ArtinGaloisNs1820 b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.matrix_linear_ne_zero_lem_18
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.combinatorics_graph_eq_lem_6374, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.combinatorics_graph_eq_lem_6374, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem schemes_curves_eq_lem_8 (h : ArtinGaloisNs1820 b w z) {e : Ω} (he : b e = 1) : ArtinGaloisNs1820 b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.combinatorics_graph_ne_zero_lem_302, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem tensor_liouville_prop_lem_4 (h : ArtinGaloisNs1820 b w z) {z' : F} (hz : w (z' - z) < 1) : ArtinGaloisNs1820 b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem combinatorics_graph_eq_lem_3662 {x : F} {c : Ω} (hc : c ≠ 0) (h : ArtinGaloisNs1820 b w (x / algebraMap Ω F c)) (ξ : Ω) :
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

end ArtinGaloisNs1820

namespace MatrixLinearNs2202
variable {L : Type} [Field L] (S : MatrixLinearNs2202 L)

theorem sum_mem_lem_18 : ∑ i, S.val i = S.convexMeasureDef_14.card := by
  unfold MatrixLinearNs2202.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem sum_mem_lem_366 {N : Type} [AddCommMonoid N] (g : S.CoreArithmeticNs3758 → N) :
    ∑ β ∈ S.convexMeasureDef_14, g (S.matrix_linear_eq_lem_3368 β) = ∑ β ∈ S.convexMeasureDef_14, g β :=
  Finset.sum_nbij' S.matrix_linear_eq_lem_3368 S.matrix_linear_eq_lem_3368 (fun _ h => S.artin_galois_ne_zero_lem_92.mpr h) (fun _ h => S.artin_galois_ne_zero_lem_92.mpr h)
    (fun β _ => S.prop_fld_1118 β) (fun β _ => S.prop_fld_1118 β) (fun _ _ => rfl)

theorem sum_mem_lem_520 (E : ∀ i, SchemesCurvesNs8 L (S.K i)) (T : Finset S.CoreArithmeticNs3758)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ T) :
    ∑ i, (E i).deg_ne_lem = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).deg_ne_lem = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold SchemesCurvesNs8.deg_ne_lem
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end MatrixLinearNs2202

namespace ComplexAnalyticNs64
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

def convex_measure_eq_lem_120 (β : S.CoreArithmeticNs3758) (D : SchemesCurvesNs8 Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem supp_sum_eq_zero_lem {β : S.CoreArithmeticNs3758} {D : SchemesCurvesNs8 Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.convex_measure_eq_lem_120 β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem sum_mem_of_supp_lem (D : SchemesCurvesNs8 Ω F) (T : Finset S.CoreArithmeticNs3758) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.deg_ne_lem = ∑ β ∈ T, M.convex_measure_eq_lem_120 β D := by
  unfold convex_measure_eq_lem_120 SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem sum_mem_lem_2022 (D : SchemesCurvesNs8 Ω F) (β : S.CoreArithmeticNs3758) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.convex_measure_eq_lem_120 β D + if β ∈ S.convexMeasureDef_14 then M.convex_measure_eq_lem_120 (S.matrix_linear_eq_lem_3368 β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold convex_measure_eq_lem_120 Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have coeff_ne_zero_of_val_lem : S.matrix_linear_eq_lem_3368 β ≠ β := S.inj_iff_lem_34.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm coeff_ne_zero_of_val_lem]
    · by_cases h2 : M.sp x = S.matrix_linear_eq_lem_3368 β <;> simp [h1, h2, coeff_ne_zero_of_val_lem]
  · have ho : S.matrix_linear_eq_lem_3368 β = β := S.core_arithmetic_iff_lem_156.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem sum_mem_lem_1014 (E : SchemesCurvesNs8 Ω F) (i : S.ι) (P : Place L (S.K i)) : M.push E i P = M.convex_measure_eq_lem_120 ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : Place L (S.K i) =>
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
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin P]
  rfl

theorem core_arithmetic_eq_zero_lem_270 (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.sum_mem_lem_1014]
  simp [convex_measure_eq_lem_120]

theorem supp_sum_eq_zero_lem_10 (E : SchemesCurvesNs8 Ω F) : ∑ i, (M.push E i).deg_ne_lem = E.deg_ne_lem := by
  rw [S.sum_mem_lem_520 (M.push E) (E.support.image M.sp) ?_,
    M.sum_mem_of_supp_lem E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.sum_mem_lem_1014 E β.1 β.2
  · intro i P hP
    rw [M.sum_mem_lem_1014] at hP
    by_contra hno
    exact hP (M.supp_sum_eq_zero_lem fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [MatrixLinearNs232 Ω F]

theorem combinatorics_graph_eq_zero_lem_256 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) : M.card_le_of_mvpoly_poly_lem_20 β 1 = 0 := by
  have := M.core_arithmetic_ne_zero_lem_214 hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem sum_prod_mem_lem_204 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.card_le_of_mvpoly_poly_lem_20 β (∏ i ∈ s, g i) = ∑ i ∈ s, M.card_le_of_mvpoly_poly_lem_20 β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.combinatorics_graph_eq_zero_lem_256 hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.core_arithmetic_eq_lem_9190 hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem combinatorics_graph_eq_of_supp_lem (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.card_le_of_mvpoly_poly_lem_20 β (f.prod g) = f.sum fun a m => M.card_le_of_mvpoly_poly_lem_20 β (g a m) :=
  M.sum_prod_mem_lem_204 hC β _ _ hg

end ComplexAnalyticNs64

theorem CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem CombinatoricsGraphDenseNs.combinatorics_graph_lt_lem_552 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem CombinatoricsGraphDenseNs.combinatorics_graph_lt_lem_638 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 v h', mul_one]
  exact h

section h_step_hyp_23552
variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

theorem Place.combinatorics_graph_eq_zero_lem_632 (hC : LinearRecurrenceNs64) {a : F} (h : P.suppSumProdDef 1 (a - 1)) : P.nat_deg_exists_lem a = 0 := by
  by_cases polynomial_rings_lt_lem_106 : a - 1 = 0
  · rw [sub_eq_zero.mp polynomial_rings_lt_lem_106]
    exact P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308
  · have h1 : 1 ≤ P.nat_deg_exists_lem (a - 1) := (P.matrix_linear_iff_lem_570 polynomial_rings_lt_lem_106).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.core_arithmetic_eq_lem_19856 hC one_ne_zero (by rw [P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]; omega), P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]

theorem Place.abs_ne_zero_lem_268 (hC : LinearRecurrenceNs64) {a : F} (h : P.suppSumProdDef 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.artin_galois_eq_lem_102 hC.val_eq_lem_308, P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308] at h
    omega

theorem Place.combinatorics_graph_eq_lem_5392 (hC : LinearRecurrenceNs64) {a : F} (h : P.suppSumProdDef 1 (a - 1)) : P.suppSumProdDef 1 (a⁻¹ - 1) := by
  have h0 := P.combinatorics_graph_eq_zero_lem_632 hC h
  have ha := P.abs_ne_zero_lem_268 hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 h) (P.core_arithmetic_ne_zero_lem_790 hC ha h0)

theorem Place.combinatorics_graph_prop_lem_452 (hC : LinearRecurrenceNs64) {a a' : F} (h : P.suppSumProdDef 1 (a - 1)) (h' : P.suppSumProdDef 1 (a' - 1)) :
    P.suppSumProdDef 1 (a * a' - 1) := by
  have h0 : P.suppSumProdDef 0 a' := Or.inr (P.combinatorics_graph_eq_zero_lem_632 hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.artinGaloisDef_482 k F P 1 _ _ (by simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h h0) h'

end h_step_hyp_23552

namespace ComplexAnalyticNs64
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
variable {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {b : Valuation Ω ℝ≥0} {β : S.CoreArithmeticNs3758} {u u' : F}

theorem One.matrix_linear_ne_zero_lem_18 (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.combinatorics_graph_mem_lem_92 (h : M.One b β u) : M.v (S.matrix_linear_eq_lem_3368 β).1 u = 1 :=
  (h.2 (S.matrix_linear_eq_lem_3368 β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.core_arithmetic_iff_lem_306 (h : M.One b β u) : u ∈ M.CoreArithmeticNs16 β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.combinatorics_graph_mem_lem_92.le⟩

theorem One.combinatorics_graph_mem_lem_262 (hC : LinearRecurrenceNs64) (h : M.One b β u) : u⁻¹ ∈ M.CoreArithmeticNs16 β := by
  have hu := h.matrix_linear_ne_zero_lem_18
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.combinatorics_graph_mem_lem_92, inv_one]

theorem combinatorics_graph_eq_lem_5022 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (β : S.CoreArithmeticNs3758) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.tensor_liouville_eq_zero_lem_2 hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.ideal_iff_lem_106, sub_self]
    exact Or.inl rfl

theorem One.core_arithmetic_eq_lem_90 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.matrix_linear_ne_zero_lem_18
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hu, h0, neg_zero], ?_⟩
    rw [x.abs_ne_zero_lem hC hu h0]
    exact CombinatoricsGraphDenseNs.combinatorics_graph_lt_lem_552 b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.core_arithmetic_ne_zero_lem_542 h0]
    exact β'.2.combinatorics_graph_eq_lem_5392 hC h1

theorem One.mul (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.matrix_linear_ne_zero_lem_18
  have hu' := h'.matrix_linear_ne_zero_lem_18
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490⟩ := h'.1 x hx
    refine ⟨by rw [hC.val_eq_lem_308 Ω F x u u' hu hu', h0, h_deriv_hyp_28, add_zero], ?_⟩
    rw [x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr h0.symm.le) (Or.inr h_deriv_hyp_28.symm.le)]
    exact CombinatoricsGraphDenseNs.combinatorics_graph_lt_lem_638 b h1 h_eq_hyp_8490
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, h_deriv_hyp_28, mul_one], ?_⟩
    rw [hV.zmod_le_lem_74 β'.1 u u' h0.le h_deriv_hyp_28.le]
    exact β'.2.combinatorics_graph_prop_lem_452 hC h1 h_eq_hyp_8490

theorem combinatorics_graph_iff_lem_12 : M.One b (S.matrix_linear_eq_lem_3368 β) u ↔ M.One b β u := by
  unfold One
  simp only [M.core_arithmetic_iff_lem_572, S.prop_fld_1118]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.combinatorics_graph_eq_lem_5522 (hC : LinearRecurrenceNs64) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.core_arithmetic_iff_lem_306
  have h2 := hw _ (h.combinatorics_graph_mem_lem_262 hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.matrix_linear_ne_zero_lem_18, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end ComplexAnalyticNs64

section IsArtinGaloisExistsPred90
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
variable {S : MatrixLinearNs2202 L} {X : Frame Ω F}

theorem IsModel.combinatorics_graph_eq_lem_5750 {b : Valuation Ω ℝ≥0} {M : ComplexAnalyticNs64 Ω F S} (h : IsModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ∈ M.CoreArithmeticNs16 β) :
    β.2.val (M.red β.1 a) = (S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 a) := by
  obtain ⟨x, hx⟩ := h.core_arithmetic_le_of_exp_norm_lem β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.matrix_linear_eq_lem_3368 β) a (by rw [M.artin_galois_iff_lem_772]; exact ha)).2 x (M.core_arithmetic_iff_lem_572.mpr hx)
  by_contra coeff_ne_zero_of_val_lem
  have hb1 := hb _ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 a)) =
      (x.val a - algebraMap L Ω ((S.matrix_linear_eq_lem_3368 β).2.val (M.red (S.matrix_linear_eq_lem_3368 β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem IsModel.combinatorics_graph_ne_zero_lem_158 {b : Valuation Ω ℝ≥0} {M : ComplexAnalyticNs64 Ω F S} (h : IsModel X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IsModel.combinatorics_graph_ne_zero_lem_60 {b : Valuation Ω ℝ≥0} {M : ComplexAnalyticNs64 Ω F S} (h : IsModel X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [matrix_linear_eq_zero_lem_1390] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.toCoreArithmeticNs1792.core_arithmetic_le_lem_834]
  rw [e, ← NNReal.mul_finset_sup, matrix_linear_eq_zero_lem_1390]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IsModel.combinatorics_graph_eq_lem_5320 {t : Ω} (hC : LinearRecurrenceNs64) (hR : ArtinGaloisStruct332 L t) {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S}
    (h : IsModel X b.1 M) (i : S.ι) (P : Place L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.nat_deg_exists_lem (M.red i (c • a)) = P.nat_deg_exists_lem (M.red i (c' • a)) := by
  have hV := h.toCoreArithmeticNs1792
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have linear_recurrence_eq_lem_486 := hc
  have linear_recurrence_eq_lem_500 := hc'
  rw [hV.core_arithmetic_le_lem_834] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at linear_recurrence_eq_lem_486
    exact zero_ne_one linear_recurrence_eq_lem_486
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at linear_recurrence_eq_lem_486
    exact zero_ne_one linear_recurrence_eq_lem_486
  have h_ne_zero_hyp_1932 : b.1 c = b.1 c' := mul_right_cancel₀ hva (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← h_ne_zero_hyp_1932, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have h_ne_zero_hyp_1622 : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, Algebra.smul_def (c' / c), hV.zmod_le_lem_74 i _ _ (by rw [hV.ext, hbe]) hf,
    hV.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 e0) he0, P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 h_ne_zero_hyp_1622]

end IsArtinGaloisExistsPred90

end Arithmetic2.CoreArithmeticNs3662
