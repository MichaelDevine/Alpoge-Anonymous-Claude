import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section h_step_hyp_15904

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem abs_exists_lem_64 (s : ι → F) (P : Place Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = n}.Finite :=
  (Set.finite_range fun i => P.nat_deg_exists_lem (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem artin_galois_exists_lem_370 {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) : ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = n}) ⟨_, i, hi, rfl⟩ (abs_exists_lem_64 s P).bddBelow
  exact h

theorem artin_galois_le_lem_2892 {s : ι → F} (P : Place Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.nat_deg_exists_lem (s i) :=
  csInf_le (abs_exists_lem_64 s P).bddBelow ⟨i, hi, rfl⟩

theorem supp_ne_zero_lem (s : ι → F) (P : Place Ω F) (i : ι) : P.suppSumProdDef (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (artin_galois_le_lem_2892 P hi)

theorem supp_eq_lem_26 (hC : LinearRecurrenceNs64) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : Place Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : Place Ω F | s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.val_fld_6160 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := artin_galois_exists_lem_370 hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem artin_galois_ne_zero_lem_94 (hC : LinearRecurrenceNs64) {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) : matrix_eq_of_mvpoly_poly_lem_14 Ω s P = -low s P := by
  unfold matrix_eq_of_mvpoly_poly_lem_14
  rw [CoreArithmeticNs3662.SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (supp_eq_lem_26 hC hs)]

theorem artin_galois_ne_zero_lem_70 (hC : LinearRecurrenceNs64) {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) (b : Valuation Ω ℝ≥0) :
    core_arithmetic_eq_lem_236 s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := artin_galois_exists_lem_370 hs P
  obtain ⟨-, -, h3⟩ := artin_galois_ne_zero_lem_326 hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P))) (Finset.mem_univ i))).ne'

theorem abs_ne_zero_lem_80 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : matrixLinearDef_900 (x ⊔ y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (log_sum_prod_ne_zero_lem hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (log_sum_prod_ne_zero_lem hy h)]

theorem artin_galois_ne_zero_lem_150 (hm : ArtinGaloisStruct332 L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := ConvexMeasureNs18.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg ConvexMeasureNs18 (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact abs_ne_zero_lem_80 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem artin_galois_ne_zero_lem_600 {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem artin_galois_eq_lem_6264 (k : ArtinGaloisNs206) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) :
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1)) := by
  obtain ⟨i, hi, e⟩ := artin_galois_exists_lem_370 hs P
  obtain ⟨-, -, h3⟩ := artin_galois_ne_zero_lem_326 k.polynomial_rings_mem_of_has_deriv_deriv_lem P hi
  rw [e] at h3
  have h := artin_galois_ne_zero_lem_150 (k.artin_galois_eq_lem_4804 ht) (fun i => P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.polynomial_rings_exists_lem_18 ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg ConvexMeasureNs18 (funext fun b => ?_)).mpr h
  exact congrArg matrixLinearDef_900 (artin_galois_ne_zero_lem_600 b.1 (fun i => P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P)))

theorem artin_galois_le_lem_1266 (k : ArtinGaloisNs206) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) :
    0 ≤ affineHeight L s t P := by
  obtain ⟨i, hi, e⟩ := artin_galois_exists_lem_370 hs P
  obtain ⟨-, -, h3⟩ := artin_galois_ne_zero_lem_326 k.polynomial_rings_mem_of_has_deriv_deriv_lem P hi
  rw [e] at h3
  have hm := k.artin_galois_eq_lem_4804 ht
  have hp := hm.product _ h3
  have hle := hm.val_fld_2324.mono hm.both (artin_galois_eq_lem_6264 k ht hs P) hp.1 fun b => log_sum_prod_ne_zero_lem
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P))) (Finset.mem_univ i))
  unfold affineHeight
  linarith [hp.2]

theorem artin_galois_le_lem_332 (k : ArtinGaloisNs206) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (core_arithmetic_eq_lem_300 Ω (s i) + matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (core_arithmetic_eq_lem_300 Ω (s i) + matrix_eq_of_mvpoly_poly_lem_14 Ω s) P
    rw [Finsupp.add_apply, CoreArithmeticNs3662.supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 hi, artin_galois_ne_zero_lem_94 k.polynomial_rings_mem_of_has_deriv_deriv_lem hs]
    linarith [artin_galois_le_lem_2892 P hi]
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6542 Ω F (s i) hi] at h
  linarith

theorem artin_galois_eq_zero_lem_560 (k : ArtinGaloisNs206) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : convex_measure_mem_of_norm_lem_2 Ω s l ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s) := by
  rw [k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F (matrix_eq_of_mvpoly_poly_lem_14 Ω s) (convex_measure_mem_of_norm_lem_2 Ω s l)]
  intro P
  rw [artin_galois_ne_zero_lem_94 k.polynomial_rings_mem_of_has_deriv_deriv_lem hs, neg_neg]
  unfold convex_measure_mem_of_norm_lem_2
  refine P.sum_mem_lem_1008 k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_482 _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [IsAbelianHeightsLePred24, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [IsAbelianHeightsLePred24, P.matrix_linear_eq_lem_1704 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 hl (s i)]
      exact artin_galois_le_lem_2892 P hi

theorem artin_galois_iff_lem_146 (k : ArtinGaloisNs206) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (polynomial_rings_eq_lem_776 Ω s σ).deg_ne_lem = (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by
  rw [polynomial_rings_eq_lem_776, SchemesCurvesNs8.witt_subspace_le_lem_1044, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6542 Ω F σ hσ, zero_add]

theorem artin_galois_iff_lem_652 (k : ArtinGaloisNs206) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s) ↔ 0 ≤ polynomial_rings_eq_lem_776 Ω s σ := by
  rw [k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F (matrix_eq_of_mvpoly_poly_lem_14 Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.matrix_linear_iff_lem_570 hσ]
  simp only [polynomial_rings_eq_lem_776, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    CoreArithmeticNs3662.supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 hσ, artin_galois_ne_zero_lem_94 k.polynomial_rings_mem_of_has_deriv_deriv_lem hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem artin_galois_exists_lem_464 (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem artin_galois_exists_lem_236 (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem artin_galois_eq_lem_7234 (h : Set.range s' = Set.range s) (P : Place Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_464 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_236 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem artin_galois_eq_lem_1638 {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem artin_galois_eq_lem_2416 (h : Set.range s' = Set.range s) : matrix_eq_of_mvpoly_poly_lem_14 Ω s' = matrix_eq_of_mvpoly_poly_lem_14 Ω s := by
  simp only [matrix_eq_of_mvpoly_poly_lem_14, artin_galois_eq_lem_7234 h]

theorem artin_galois_eq_lem_2504 (h : Set.range s' = Set.range s) (P : Place Ω F) (b : Valuation Ω ℝ≥0) :
    core_arithmetic_eq_lem_236 s' P b = core_arithmetic_eq_lem_236 s P b := by
  unfold core_arithmetic_eq_lem_236
  rw [artin_galois_eq_lem_7234 h P]
  exact artin_galois_eq_lem_1638 h fun a => b (P.val (a / P.polynomial_rings_exists_lem_18 ^ low s P))

theorem artin_galois_eq_lem_8094 (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    IsAbsExistsPred84 s' n b φ = IsAbsExistsPred84 s n b φ := by
  unfold IsAbsExistsPred84
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := artin_galois_exists_lem_464 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := artin_galois_exists_lem_236 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem artin_galois_eq_lem_1846 (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : CoreArithmeticNs150 Φ s) : CoreArithmeticNs150 Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := artin_galois_exists_lem_236 h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := artin_galois_exists_lem_464 h a
  obtain ⟨c', hc'⟩ := artin_galois_exists_lem_464 h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem artin_galois_prop_lem_288 (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : CoreArithmeticNs3170 L t Φ s σ) :
    CoreArithmeticNs3170 L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [artin_galois_eq_lem_2416 h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, core_arithmetic_eq_lem_15176⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [core_arithmetic_eq_lem_15176 i]
  congr 1
  exact (artin_galois_eq_lem_1638 h fun a => M.v i a).symm

end Range

end h_step_hyp_15904

theorem artin_galois_eq_lem_9228 : IsAnalyticDerivSumEqPred := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨artin_galois_ne_zero_lem_94 k.polynomial_rings_mem_of_has_deriv_deriv_lem hs P, supp_ne_zero_lem s P, artin_galois_exists_lem_370 hs P,
    fun b => artin_galois_ne_zero_lem_70 k.polynomial_rings_mem_of_has_deriv_deriv_lem hs P b.1, artin_galois_eq_lem_6264 k ht hs P, artin_galois_le_lem_1266 k ht hs P⟩,
    artin_galois_le_lem_332 k hs, artin_galois_eq_zero_lem_560 k hs, fun σ hσ => ⟨artin_galois_iff_lem_146 k s hσ, artin_galois_iff_lem_652 k hs hσ⟩,
    fun κ _ s' h => ⟨artin_galois_eq_lem_2416 h, funext fun P => by simp only [affineHeight, artin_galois_eq_lem_2504 h],
      fun n b => funext (artin_galois_eq_lem_8094 h n b), fun Φ => ⟨artin_galois_eq_lem_1846 h, fun σ hσ => artin_galois_prop_lem_288 h hσ⟩⟩⟩

end Arithmetic2.Parshin.Inter
