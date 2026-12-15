module

public import Proofs.MatrixLinear.CoreArithmeticNs154PolyTotDeg
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart8

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem matrix_linear_iff_lem_682 {S : M.Sub Unit} {u : Module.End K M.W} : S.CoreArithmeticNs50 u ↔ ∀ w ∈ linearRecurrenceDef S, u w ∈ linearRecurrenceDef S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem matrix_linear_iff_lem_248 {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} : S.CoreArithmeticNs50 u.1 ↔ S.matrixLinearDef_58 u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem matrix_linear_iff_lem_26 {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ linearRecurrenceDef P ↔ q w = w)
    (hq : ∀ w, q w ∈ linearRecurrenceDef P) (h : IsCompl P N) (hN : N.CoreArithmeticNs50 q) (w : M.W) : w ∈ linearRecurrenceDef N ↔ q w = 0 := by
  have zero : ∀ w ∈ linearRecurrenceDef N, q w = 0 := fun w hw => matrix_iff_lem_126.1 (h.inf_eq_bot ▸ ⟨hq w, matrix_linear_iff_lem_682.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_72.1 (h.sup_eq_top ▸ matrix_linear_iff_lem_564 w)
  rw [map_add, zero v core_arithmetic_eq_lem_15176, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem matrix_linear_prop_lem_672 {P N : M.Sub Unit} {q u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hq : q * q = q)
    (hP : ∀ w, w ∈ linearRecurrenceDef P ↔ q.1 w = w) (hN : ∀ w, w ∈ linearRecurrenceDef N ↔ q.1 w = 0) (h : P.CoreArithmeticNs50 u.1) (h' : N.CoreArithmeticNs50 u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (matrix_linear_iff_lem_682.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (matrix_linear_iff_lem_682.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem convex_measure_eq_lem_2758 (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.convex_measure_prop_lem_1492 c.convex_measure_eq_lem_2568
  rw [c.matrix_linear_eq_lem_3368] at box
  constructor
  · have := box 1
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace ArtinGaloisNs1612
theorem matrix_linear_prop_of_abs_lem_26 (F : ArtinGaloisNs1612 M I) {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).CoreArithmeticNs50 (F.p A)) : F.CoreArithmeticNs42 c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.convex_measure_eq_lem_2568.1]
    have h := convex_measure_eq_lem_2758 c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := matrix_linear_iff_lem_26 (fun _ => F.combinatorics_graph_iff_lem_114) (F.poly_ideal_prime_mem_lem_2 _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (matrix_linear_iff_lem_1138 fun w hw => matrix_linear_mem_lem_448 (F.combinatorics_graph_iff_lem_114.2 (F.matrix_linear_eq_zero_lem_878 w)) ((e w).1 hw) (by tiles))
      (matrix_linear_iff_lem_1138 fun w hw => (e w).2 (prime_eq_zero_lem_26 hw (by tiles)))
theorem abs_mem_lem_410 (F : ArtinGaloisNs1612 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.ArtinGaloisNs1492 m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_) (F.submodule_le_lem_128 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.matrix_linear_eq_zero_lem_878 w, ← F.abs_sum_mem_lem_42 m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ linearRecurrenceDef (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.poly_ideal_prime_mem_lem_2 _ w⟩
    rw [h, ← matrix_linear_eq_lem_10636] at this
    exact matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (matrix_linear_le_lem_1746 (Set.singleton_subset_iff.2 hk)) (matrix_linear_le_lem_1746 (Set.singleton_subset_iff.2 rfl))
theorem submodule_eq_lem_240 (F : ArtinGaloisNs1612 M I) {S : M.Sub Unit} (h : ∀ k, S.CoreArithmeticNs50 (F.pr k).1) (A : Set I) : S.CoreArithmeticNs50 (F.p A) := by
  refine matrix_linear_iff_lem_682.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [matrix_linear_iff_lem_682.1 (h k) w hw, Submodule.zero_mem _]
theorem matrix_linear_eq_lem_760 (F : ArtinGaloisNs1612 M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def sum_prod_mem_of_mvpoly_poly_lem (F : ArtinGaloisNs1612 M I) (G : ArtinGaloisNs1612 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : ArtinGaloisNs1612 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  matrix_linear_eq_zero_lem_1342 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.matrix_linear_eq_zero_lem_1342 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.matrix_linear_eq_zero_lem_1342 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem abs_lt_lem_192 (F : ArtinGaloisNs1612 M I) (G : ArtinGaloisNs1612 M J) (h) (A : Set I) : (F.sum_prod_mem_of_mvpoly_poly_lem G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, sum_prod_mem_of_mvpoly_poly_lem, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem abs_eq_zero_lem_68 (F : ArtinGaloisNs1612 M I) (G : ArtinGaloisNs1612 M J) (h) (B : Set J) : (F.sum_prod_mem_of_mvpoly_poly_lem G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, sum_prod_mem_of_mvpoly_poly_lem, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def matrixLinearDef_514 (Q : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    ArtinGaloisNs1612 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  matrix_linear_eq_zero_lem_1342 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem abs_le_lem_2192 (Q : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (matrixLinearDef_514 Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, matrixLinearDef_514, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end ArtinGaloisNs1612

theorem deriv_exists_of_mvpoly_poly_lem_14 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (t : ℝ) :
    ∃ (q : M.toCoreArithmeticNs170.matrixLinearDef_1282) (y : M.F), q * q = q ∧ (∀ w, w ∈ linearRecurrenceDef (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ linearRecurrenceDef (y.step 0) ↔ q.1 w = 0) ∧ FilteredRingGrading.WittSubspacePointsNs4 α α' y ∧
      (∀ u u', FilteredRingGrading.ConvexMeasureShiftNs u u' → FilteredRingGrading.WittSubspacePointsNs4 u u' α → FilteredRingGrading.WittSubspacePointsNs4 u u' α' → FilteredRingGrading.WittSubspacePointsNs4 u u' y) ∧
      ∀ x, FilteredRingGrading.WittSubspacePointsNs4 α α' x → ∀ b, (x.step b).CoreArithmeticNs50 q.1 := by
  let c := convexMeasureDef_230 p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.convex_measure_eq_lem_58
  have st : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 α α' x → ∀ b, (x.step b).CoreArithmeticNs50 (π 1).1 := fun x hx b =>
    matrix_linear_iff_lem_248.2 ((keep _).1 (convex_measure_eq_lem_3668 h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (convex_measure_eq_lem_7418 h (prime_ne_zero_lem_14 p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [convex_measure_eq_lem_5248, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.convex_measure_eq_lem_2568.2.1
  have hP : ∀ w, w ∈ linearRecurrenceDef (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← matrix_linear_iff_lem_1044 (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := convex_measure_eq_lem_2758 c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, matrix_linear_iff_lem_26 hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (convex_measure_eq_lem_5530 h 0 (1 - t) 1).2 0), (convex_measure_eq_lem_5530 h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (convex_measure_prop_lem_816 h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure ComplexAnalyticNs64 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends ArtinGaloisNs1612 M I where
  m : I → ℤ
  a : I → ℝ
  combinatorics_graph_le_lem_680 : ∀ k, |m k| ≤ e.R
  core_arithmetic_mem_lem_340 : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  matrix_linear_eq_lem_12658 : ∀ k, toArtinGaloisNs1612.E {l | m l = m k} = abs_exists_lem_108 e (m k)
  polynomial_rings_prop_lem_2038 : ∀ n S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 (toArtinGaloisNs1612.P {l | m l = n}) ≤ S
  le : ∀ s, toArtinGaloisNs1612.E {k | s ≤ a k} ≤ (α.convex_measure_le_lem_8 ϱ).step s
  good : ∀ t ∈ Γ, toArtinGaloisNs1612.E {k | t ≤ a k} = (α.convex_measure_le_lem_8 ϱ).step t
  schemes_curves_eq_lem_248 : ∀ x : M.F, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' x → FilteredRingGrading.WittSubspacePointsNs4 α α' x → ∀ t A, (x.step t).CoreArithmeticNs50 (toArtinGaloisNs1612.p A)

theorem matrix_linear_eq_lem_7014 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) : ∃ F : ArtinGaloisNs1612 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = abs_exists_lem_108 e k) ∧ ∀ k S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.CoreArithmeticNs50 (F.pr k).1 := by
  obtain ⟨π, idem, matrix_linear_eq_zero_lem_1342, sum, im, -, -, keep⟩ := e.convex_measure_eq_lem_58
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => matrix_linear_eq_zero_lem_1342 k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => matrix_linear_iff_lem_248.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [ArtinGaloisNs1612.E, ArtinGaloisNs1612.matrix_linear_eq_lem_760]; exact im k

theorem convex_measure_exists_lem_444 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ t, CoreArithmeticNs170.Sub.matrixLinearDef_58 (q t) ⊤ = (α.convex_measure_le_lem_8 ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, FilteredRingGrading.WittSubspacePointsNs4 α α' x → ∀ t b, (x.step b).CoreArithmeticNs50 (q t).1) ∧
      ∀ (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (u : M.toCoreArithmeticNs170.matrixLinearDef_1282), FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' →
        (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.CoreArithmeticNs50 u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using deriv_exists_of_mvpoly_poly_lem_14 p h
  have self : FilteredRingGrading.WittSubspacePointsNs4 α α' α := (h.polynomial_rings_iff_lem_330 α).2 (convex_measure_eq_lem_1828 h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    matrix_linear_prop_lem_672 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (matrix_linear_le_lem_818 (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toCoreArithmeticNs170.matrixLinearDef_1282 := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have convex_measure_eq_lem_4422 := (mul' t t le_rfl).1
    refine CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_1044 convex_measure_eq_lem_4422 (w := x ())).trans ?_
    simp only [q', FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans matrix_iff_lem_126.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, matrix_linear_prop_lem_672 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.matrix_linear_eq_lem_3368 h₁ h₂ 0)), Commute.zero_right u]

theorem abs_exists_lem_258 {q : ℝ → M.toCoreArithmeticNs170.matrixLinearDef_1282} {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : ArtinGaloisNs1612 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self h_lt_hyp_82)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282 := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have h_le_hyp_5348 : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have h_card_lt_hyp_10 : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have CoreArithmeticNs3418 : Q 0 = 1 := (h_le_hyp_5348 ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have h_step_hyp_35596 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [h_le_hyp_5348 ⟨i, hi⟩, h_le_hyp_5348 ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (h_le_hyp_5348 _).symm
      · rw [h_card_lt_hyp_10 j hj, h_card_lt_hyp_10 (max i j) (by omega), mul_zero]
    · rw [h_card_lt_hyp_10 i hi, h_card_lt_hyp_10 (max i j) (by omega), zero_mul]
  refine ⟨_, ArtinGaloisNs1612.matrixLinearDef_514 Q T.card CoreArithmeticNs3418 (h_card_lt_hyp_10 _ (lt_irrefl _)) h_step_hyp_35596, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [ArtinGaloisNs1612.abs_le_lem_2192, h_le_hyp_5348]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (h_le_hyp_5348 i) (h_le_hyp_5348 ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (h_le_hyp_5348 i) (h_card_lt_hyp_10 _ hi)).trans (sub_zero _))⟩

theorem convex_measure_exists_lem_112 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (ϱ : ℕ) (e : ConvexMeasureNs2026.ConvexMeasureNs20 M)
    (h₁ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (ComplexAnalyticNs64 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := matrix_linear_eq_lem_7014 e
  obtain ⟨q, im, one, mul, st, comm⟩ := convex_measure_exists_lem_444 p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := abs_exists_lem_258 ϱ.cast_nonneg one mul hΓ
  have h_step_hyp_2628 : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.abs_lt_lem_192 G h_step_hyp_2628
  have right := F.abs_eq_zero_lem_68 G h_step_hyp_2628
  have pr : ∀ k, (F.sum_prod_mem_of_mvpoly_poly_lem G h_step_hyp_2628).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.sum_prod_mem_of_mvpoly_poly_lem G h_step_hyp_2628 = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.convex_measure_le_lem_8 ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.submodule_eq_lem_240 fun k => ?_⟩⟩⟩
  · rw [← hF, ArtinGaloisNs1612.E, ArtinGaloisNs1612.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.submodule_eq_lem_240 (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [ArtinGaloisNs1612.p, ← left] at this
    exact matrix_linear_iff_lem_248.1 this
  · refine H.submodule_le_lem_128 fun k hk => le_trans (ArtinGaloisNs1612.matrix_linear_le_lem_1746 ?_) ((cut k.2).le.trans ((α.convex_measure_le_lem_8 ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.matrix_linear_eq_lem_2566 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.matrix_linear_eq_lem_12980 fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ linearRecurrenceDef (x.step b), (q s).1 w ∈ linearRecurrenceDef (x.step b) := fun s => matrix_linear_iff_lem_682.1 (st x hx' s b)
    refine matrix_linear_iff_lem_682.2 fun w hw => pr k ▸ matrix_linear_iff_lem_682.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
