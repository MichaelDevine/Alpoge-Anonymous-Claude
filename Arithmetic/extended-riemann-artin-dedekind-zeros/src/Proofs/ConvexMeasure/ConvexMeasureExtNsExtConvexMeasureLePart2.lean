module

public import Proofs.TensorLiouville.ConvexMeasureExtNsTensorLiouvilleEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {G : Type} [Group G]
theorem convex_measure_le_lem_92 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section ConvexMeasureNs2184
variable {O : ℕ → ConvexMeasureNs4 K G} (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a)
def abs_le_lem_10 {n m : ℕ} (h : n ≤ m) : ConvexMeasureNs552 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => ConvexMeasureNs552 (O n).a (O m).a) (ConvexMeasureNs142.core_arithmetic_eq_lem_114 _).core_arithmetic_le_of_poly_lem_2
    (fun k _ D => D.trans (d k)) h
theorem convex_measure_le_lem_3600 (n : ℕ) (x) : (abs_le_lem_10 d (le_refl n)).convexMeasureDef_370 x = x := by
  simp [abs_le_lem_10, Nat.leRec_self]
theorem convex_measure_eq_lem_3058 {n m : ℕ} (h : n ≤ m) (x) :
    (abs_le_lem_10 d (h.trans m.le_succ)).convexMeasureDef_370 x = (d m).convexMeasureDef_370 ((abs_le_lem_10 d h).convexMeasureDef_370 x) := by
  simp only [abs_le_lem_10, Nat.leRec_succ _ _ h]; rfl
theorem convex_measure_eq_lem_3346 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (abs_le_lem_10 d h).convexMeasureDef_370 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_le_lem_3600]
  | succ m h ih => rw [convex_measure_eq_lem_3058, hx m h, ih]
theorem convex_measure_eq_lem_2914 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (abs_le_lem_10 d (n.le_succ.trans h)).convexMeasureDef_370 x = (abs_le_lem_10 d h).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_eq_lem_3058 d le_rfl, convex_measure_le_lem_3600, convex_measure_le_lem_3600]
  | succ m h ih => rw [convex_measure_eq_lem_3058 d (n.le_succ.trans h), convex_measure_eq_lem_3058 d h, ih]

end ConvexMeasureNs2184

theorem matrix_exists_of_card_lem (O : ℕ → ConvexMeasureNs4 K G) (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a) :
    ∃ (Ω : ConvexMeasureNs4 K G) (l : ∀ n, ConvexMeasureNs552 (O n).a Ω.a),
      (∀ n x, (l (n + 1)).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) = (l n).convexMeasureDef_370 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m) ∧ y (m + 1) = (d m).convexMeasureDef_370 (y m) ∧ tensorLiouvilleDef_126 (x m) (y m) = t) →
        tensorLiouvilleDef_126 ((l n).convexMeasureDef_370 (x n)) ((l n).convexMeasureDef_370 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) O
  choose l hl using fun n => U.tensor_liouville_mem_lem_14 (convex_measure_le_lem_92 n) fun m hm => abs_le_lem_10 d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (abs_le_lem_10 d hm).convexMeasureDef_370 x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (convex_measure_eq_lem_2914 d hm x)
  · obtain ⟨core_arithmetic_eq_lem_9912, hx⟩ := hl n (x n) x fun m hm => convex_measure_eq_lem_3346 d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => convex_measure_eq_lem_3346 d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toTensorLiouvilleNs96.tendsto_eq_lem_540 (fun m => (O m).one) core_arithmetic_eq_lem_9912 ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [convex_measure_le_lem_92 n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → MatrixLinearNs1402 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def convexMeasureDef_758 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.core_arithmetic_eq_lem_114 _) (fun k _ D => D.trans (E k)) h
theorem convex_measure_le_lem_2002 (n : ℕ) : convexMeasureDef_758 E (le_refl n) = Ext.core_arithmetic_eq_lem_114 _ := by
  simp [convexMeasureDef_758, Nat.leRec_self]
theorem convex_measure_le_lem_2804 {n m : ℕ} (h : n ≤ m) :
    convexMeasureDef_758 E (h.trans m.le_succ) = (convexMeasureDef_758 E h).trans (E m) := by
  simp only [convexMeasureDef_758, Nat.leRec_succ _ _ h]
theorem abs_exists_lem_218 {n m : ℕ} (h : n + 1 ≤ m) :
    convexMeasureDef_758 E (n.le_succ.trans h) = (E n).trans (convexMeasureDef_758 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_le_lem_2804 E le_rfl, convex_measure_le_lem_2002, convex_measure_le_lem_2002]; rfl
  | succ m h ih => rw [convex_measure_le_lem_2804 E (n.le_succ.trans h), convex_measure_le_lem_2804 E h, ih]; rfl

end Ext

theorem convex_measure_exists_lem_478 (S : ℕ → MatrixLinearNs1402 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MatrixLinearNs1402 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, h_eq_hyp_1016⟩ :=
    U.toTensorLiouvilleNs96.tensor_liouville_eq_lem_868 (fun n => (S n).src.one) U'.toTensorLiouvilleNs96 fun n => (S n).d.toConvexMeasureNs2184
  have zmod_eq_lem_226 : ∀ g ι [Fintype ι] A,
      D.matrixLinearDef_1292 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.matrixLinearDef_1292 ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.zmod_eq_lem_226 g ι (B n))
  let T : MatrixLinearNs1402 K G := ⟨P, P', { D with zmod_eq_lem_226 }⟩
  choose J matrix_eq_zero_lem_168 using fun n => U.tensor_liouville_mem_lem_6 (convex_measure_le_lem_92 n) fun m hm => (convexMeasureDef_758 E hm).i
  choose J' hJ' using fun n => U'.tensor_liouville_mem_lem_6 (convex_measure_le_lem_92 n) fun m hm => (convexMeasureDef_758 E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (convexMeasureDef_758 E hm).i.convexMeasureDef_370 x else 0
    obtain ⟨ty, hy⟩ := (matrix_eq_zero_lem_168 n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.convexMeasureDef_370 hy).trans ((h_eq_hyp_1016 y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((convexMeasureDef_758 E hm).comm x)
  · rw [(matrix_eq_zero_lem_168 n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (matrix_eq_zero_lem_168 (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [abs_exists_lem_218]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [abs_exists_lem_218]; rfl)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
