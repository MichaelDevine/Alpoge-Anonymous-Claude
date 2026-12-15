module

public import Proofs.TensorLiouville.ConvexMeasureExtNsTensorLiouvilleEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {G : Type} [Group G]

theorem convex_measure_le_lem_92 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section ConvexMeasureNs2184
variable {O : ℕ → ConvexMeasureNs4 K G} (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a)
def abs_le_lem_10 {n m : ℕ} (h : n ≤ m) : ConvexMeasureNs552 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => ConvexMeasureNs552 (O n).a (O m).a) (ConvexMeasureNs142.core_arithmetic_eq_lem_114 _).core_arithmetic_le_of_poly_lem_2 (fun k _ D => D.trans (d k)) h
theorem convex_measure_le_lem_3600 (n : ℕ) (x) : (abs_le_lem_10 d (le_refl n)).convexMeasureDef_370 x = x := by
  rw [abs_le_lem_10, Nat.leRec_self]; rfl
theorem convex_measure_eq_lem_3058 {n m : ℕ} (h : n ≤ m) (x) :
    (abs_le_lem_10 d (h.trans m.le_succ)).convexMeasureDef_370 x = (d m).convexMeasureDef_370 ((abs_le_lem_10 d h).convexMeasureDef_370 x) := by
  rw [abs_le_lem_10, Nat.leRec_succ (h1 := h)]; rfl
theorem convex_measure_eq_lem_3346 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (abs_le_lem_10 d h).convexMeasureDef_370 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_le_lem_3600]
  | succ m h ih => rw [convex_measure_eq_lem_3058 d h, ← ih, hx m h]
theorem convex_measure_eq_lem_2914 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (abs_le_lem_10 d (n.le_succ.trans h)).convexMeasureDef_370 x = (abs_le_lem_10 d h).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_le_lem_3600, convex_measure_eq_lem_3058 d (le_refl n), convex_measure_le_lem_3600]
  | succ m h ih => rw [convex_measure_eq_lem_3058 d h, ← ih, convex_measure_eq_lem_3058 d (n.le_succ.trans h)]
end ConvexMeasureNs2184

theorem matrix_exists_of_card_lem (O : ℕ → ConvexMeasureNs4 K G) (d : ∀ n, ConvexMeasureNs552 (O n).a (O (n + 1)).a) :
    ∃ (Ω : ConvexMeasureNs4 K G) (l : ∀ n, ConvexMeasureNs552 (O n).a Ω.a), (∀ n x, (l (n + 1)).convexMeasureDef_370 ((d n).convexMeasureDef_370 x) = (l n).convexMeasureDef_370 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).convexMeasureDef_370 (x m) ∧ y (m + 1) = (d m).convexMeasureDef_370 (y m) ∧ tensorLiouvilleDef_126 (x m) (y m) = t) →
        tensorLiouvilleDef_126 ((l n).convexMeasureDef_370 (x n)) ((l n).convexMeasureDef_370 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) O
  choose l hl using fun n => U.tensor_liouville_mem_lem_14 (convex_measure_le_lem_92 n) fun m (h : n ≤ m) => abs_le_lem_10 d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := convex_measure_nonempty_lem (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (abs_le_lem_10 d h).convexMeasureDef_370 x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (convex_measure_eq_lem_2914 d h x)).2
  · obtain ⟨core_arithmetic_eq_lem_9912, ex⟩ := hl n (x n) x fun m => convex_measure_eq_lem_3346 d fun k hk => (h k hk).1
    obtain ⟨ty, mvpolyPolyMvpolyDef_202⟩ := hl n (y n) y fun m => convex_measure_eq_lem_3346 d fun k hk => (h k hk).2.1
    rw [ex, mvpolyPolyMvpolyDef_202]
    refine tendsto_nhds_unique (U.toTensorLiouvilleNs96.tendsto_eq_lem_540 (fun m => (O m).one) core_arithmetic_eq_lem_9912 ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [convex_measure_le_lem_92 n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → MatrixLinearNs1402 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def convexMeasureDef_758 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.core_arithmetic_eq_lem_114 _) (fun k _ D => D.trans (E k)) h
theorem convex_measure_le_lem_2002 (n : ℕ) : convexMeasureDef_758 E (le_refl n) = Ext.core_arithmetic_eq_lem_114 _ := Nat.leRec_self _ _
theorem convex_measure_le_lem_2804 {n m : ℕ} (h : n ≤ m) : convexMeasureDef_758 E (h.trans m.le_succ) = (convexMeasureDef_758 E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem abs_exists_lem_218 {n m : ℕ} (h : n + 1 ≤ m) : convexMeasureDef_758 E (n.le_succ.trans h) = (E n).trans (convexMeasureDef_758 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [convex_measure_le_lem_2002, convex_measure_le_lem_2804 E (le_refl n), convex_measure_le_lem_2002]; rfl
  | succ m h ih => rw [convex_measure_le_lem_2804 E h, convex_measure_le_lem_2804 E (n.le_succ.trans h), ih]; rfl
end Ext

theorem convex_measure_exists_lem_478 (S : ℕ → MatrixLinearNs1402 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MatrixLinearNs1402 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := tensor_liouville_exists_lem_102 (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, matrixLinearDef_1292, convexMeasureDef_370⟩ := U.toTensorLiouvilleNs96.tensor_liouville_eq_lem_868 (fun m => (S m).src.one) U'.toTensorLiouvilleNs96 fun m => (S m).d.toConvexMeasureNs2184
  have zmod_eq_lem_226 : ∀ g ι [Fintype ι] A, D.matrixLinearDef_1292 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.matrixLinearDef_1292 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, matrixLinearDef_1292, ConvexMeasureNs552.zmod_eq_lem_226]
  choose j app lim using fun n => U.tensor_liouville_mem_lem_6 (convex_measure_le_lem_92 n) fun m (h : n ≤ m) => (convexMeasureDef_758 E h).i
  choose j' app' lim' using fun n => U'.tensor_liouville_mem_lem_6 (convex_measure_le_lem_92 n) fun m (h : n ≤ m) => (convexMeasureDef_758 E h).i'
  have comm : ∀ n x, D.convexMeasureDef_370 ((j n).convexMeasureDef_370 x) = (j' n).convexMeasureDef_370 ((S n).d.convexMeasureDef_370 x) := fun n x => by
    obtain ⟨y, hy⟩ := convex_measure_nonempty_lem (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (convexMeasureDef_758 E h).i.convexMeasureDef_370 x
    obtain ⟨matrix_linear_eq_zero_lem_1696, e⟩ := lim n x y hy
    rw [e, convexMeasureDef_370 y matrix_linear_eq_zero_lem_1696]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (convexMeasureDef_758 E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, zmod_eq_lem_226⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := convex_measure_nonempty_lem (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (convexMeasureDef_758 E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), abs_exists_lem_218 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := convex_measure_nonempty_lem (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (convexMeasureDef_758 E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), abs_exists_lem_218 E h]; rfl).trans
      (app' n ι A T hT).symm

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExtNs
