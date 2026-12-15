module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs266ContIntegrableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs266
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false

section ConvexMeasureNs564
variable {N : Type} [ConvexMeasureTypeclass N] {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N} {x x' : ConvexMeasureNs406 N}

theorem convex_measure_eq_lem_7456 (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem convex_measure_eq_lem_5596 (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x (-ϑ)) := by
  have r := h.raise (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x (-ϑ)) ϑ (convex_measure_eq_lem_7456 hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := convex_measure_eq_lem_7456 hx' hx (-ϑ)
  have v' := convex_measure_eq_lem_7456 hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_232]
    | intro i j; cases i <;> cases j <;> simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_232]
variable (f x x') in
def abelian_heights_eq_lem_3072 (ϑ : ℝ) : ℝ := (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)

private theorem computable_eq_lem_996 (φ : ConvexMeasureNs406 N → ConvexMeasureNs406 N) (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).convexMeasureDef_724 φ = WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (φ x) (φ x') ϑ := by
  unfold WittSubspaceNs1120.convexMeasureDef_724 WittSubspaceNs1120.mvpoly_poly_eq_lem_28
  congr 1
  funext b
  cases b <;> rfl

theorem convex_measure_eq_lem_7590 : abelian_heights_eq_lem_3072 f x x' = abelian_heights_eq_lem_3072 f x' x :=
  funext fun _ => add_comm _ _
theorem convex_measure_eq_lem_1558 (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (ConvexMeasureStruct2 N)}
    (hg : ConvexMeasureNs1526 g) : abelian_heights_eq_lem_3072 f (x.move g) (x'.move g) = abelian_heights_eq_lem_3072 f x x' := by
  funext ϑ
  simp only [abelian_heights_eq_lem_3072, ← h.move _ g (convex_measure_eq_lem_7456 hx hx' ϑ) hg, ← h.move _ g (convex_measure_eq_lem_7456 hx' hx ϑ) hg,
    computable_eq_lem_996]
theorem convex_measure_eq_of_disjoint_lem_38 (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.ConvexMeasureNs1992 I)
    (hI' : x'.ConvexMeasureNs1992 I) {w : ConvexMeasureNs406 N} (hw : Q w) (hw' : w.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    abelian_heights_eq_lem_3072 f (x.add w) (x'.add w) = abelian_heights_eq_lem_3072 f x x' := by
  funext ϑ
  simp only [abelian_heights_eq_lem_3072, ← h.context _ I I' w (convex_measure_eq_lem_7456 hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (convex_measure_eq_lem_7456 hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    computable_eq_lem_996]
variable [DecidableEq N]

theorem convex_measure_eq_lem_6880 (R : ConvexMeasureNs1674 Q f) (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    Chain2.coeffAbsSumDef n n' ϑ = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ := by
  have p : R.T.tensorPower (-ϑ) (R.U x') = (ConvexMeasureNs1242.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.prop_fld_156, neg_neg]
    try rfl
  rw [← R.core_arithmetic_eq_lem_324 hx hx' h, ← hn, p, ConvexMeasureNs1682.convex_measure_eq_lem_6992,
    ENNReal.toReal_ofReal (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
  rfl
theorem convex_measure_eq_lem_6916 (R : ConvexMeasureNs1674 Q f) (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    abelian_heights_eq_lem_3072 f x x' = fun ϑ => Chain2.coeffAbsSumDef n n' ϑ + Chain2.coeffAbsSumDef n' n ϑ := by
  funext ϑ
  simp only [abelian_heights_eq_lem_3072, convex_measure_eq_lem_6880 R h hx hx' hn hn', convex_measure_eq_lem_6880 R h hx' hx hn' hn]
end ConvexMeasureNs564

section CoreArithmeticNs2426
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L] (F G : Chain2 L)
theorem convex_measure_le_lem_4006 (r : ℝ) : 0 ≤ Chain2.coeffAbsSumDef F G r := ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _
theorem integral_eq_lem_276 : Antitone (Chain2.coeffAbsSumDef F G) :=
  fun _ _ hr => ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (G.mono_eq_lem_100 hr)
theorem integral_eq_lem_258 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (Chain2.coeffAbsSumDef F G r + Chain2.coeffAbsSumDef G F r) := by
  rw [Chain2.integral_eq_lem_128, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (convex_measure_le_lem_4006 F G r) (convex_measure_le_lem_4006 G F r)))]
end CoreArithmeticNs2426

section Cube
variable {q : ℕ} {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16}

variable (x) in
def convexMeasureDef_696 (A : Finset (Fin q)) (s : Fin q → Bool) : ConvexMeasureNs406 CombinatoricsGraphNs16 :=
  ConvexMeasureNs406.core_arithmetic_prop_lem_8 A fun i => (x (s i)).IsSumEqPred i

variable (I) in
def disjointDef (A : Finset (Fin q)) : Finset CombinatoricsGraphNs16 := A.biUnion fun i => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)

private theorem disjoint_eq_lem_8 {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm)
theorem disjoint_prop_lem_20 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)) (disjointDef I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => disjoint_eq_lem_8 (j := j) fun e => h (e ▸ hj)
theorem convex_measure_eq_lem_6900 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    convexMeasureDef_696 x (insert i A) s = ((x (s i)).IsSumEqPred i).add (convexMeasureDef_696 x A s) :=
  ConvexMeasureNs406.convex_measure_eq_lem_114 A i _
theorem convex_measure_eq_lem_2392 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    convexMeasureDef_696 x A (Function.update s i b) = convexMeasureDef_696 x A s := by
  unfold convexMeasureDef_696 ConvexMeasureNs406.core_arithmetic_prop_lem_8
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).IsSumEqPred j t = (x (s j)).IsSumEqPred j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).ConvexMeasureNs1992 I)
include hx

theorem convex_measure_eq_lem_484 (A : Finset (Fin q)) (s : Fin q → Bool) : (convexMeasureDef_696 x A s).ConvexMeasureNs1992 (disjointDef I A) :=
  ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 A _ _ (fun i _ => (hx _).IsSumEqPred i) fun _ _ _ _ => disjoint_eq_lem_8
variable {f : MatrixStruct66 CombinatoricsGraphNs16} (h : CoreArithmeticNs134 ConvexMeasureNs406.CombinatoricsGraphNs34 f)
include h

theorem convex_measure_eq_lem_3266 (c : ℕ) (b : Bool) :
    abelian_heights_eq_lem_3072 f ((x b).IsSumEqPred c) ((x !b).IsSumEqPred c) = abelian_heights_eq_lem_3072 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
  rw [hg _ (hx b), hg _ (hx !b), convex_measure_eq_lem_1558 h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [convex_measure_eq_lem_7590, rfl]
theorem convex_measure_eq_lem_3924 (s : Fin q → Bool) (i : Fin q) :
    abelian_heights_eq_lem_3072 f (convexMeasureDef_696 x Finset.univ s) (convexMeasureDef_696 x Finset.univ (Function.update s i !s i)) =
      abelian_heights_eq_lem_3072 f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), convex_measure_eq_lem_6900, convex_measure_eq_lem_6900, Function.update_self,
    convex_measure_eq_lem_2392 hi, convex_measure_eq_of_disjoint_lem_38 h ⟨_, (hx _).IsSumEqPred i⟩ ⟨_, (hx _).IsSumEqPred i⟩ ((hx _).IsSumEqPred i)
      ((hx _).IsSumEqPred i) ⟨_, convex_measure_eq_lem_484 hx _ s⟩ (convex_measure_eq_lem_484 hx _ s) (disjoint_prop_lem_20 hi)]
  exact convex_measure_eq_lem_3266 hx h i (s i)
end Cube

section Zero
variable (Z : Full) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem convex_measure_eq_lem_5966 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 (Z.F x) (Z.F x') = convexMeasureDef_62 p q r :=
    FilteredRingGrading.convex_measure_eq_lem_4226 fun a b => by rw [FilteredRingGrading.tendsto_eq_lem_66, convex_measure_eq_lem_5330, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_174, law, integral_eq_lem_18]
  rw [Z.rep.convex_measure_eq_of_prime_lem_54 convex_measure_eq_lem_7592 Z.model hx hx' ϑ, law, integral_eq_lem_142 hd]
theorem convex_measure_eq_lem_5960 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    abelian_heights_eq_lem_3072 Z.J x x' = fun ϑ => 2 * integralDef_20 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [abelian_heights_eq_lem_3072, convex_measure_eq_lem_5966 Z hx hx', convex_measure_eq_lem_5966 Z hx' hx, dist_comm]
  ring
theorem convex_measure_eq_of_disjoint_lem_78 {I I' : Finset CombinatoricsGraphNs16} {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I)
    (hy : y.ConvexMeasureNs1992 I') (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (Z.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 Z.model ⟨I, hx'⟩).1.symm)
theorem integrable_integral_eq_lem_14 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) : IntegrableOn (abelian_heights_eq_lem_3072 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 Z.J x x' ϑ :=
  Z.rep.abs_le_lem_16 convex_measure_eq_lem_7592 Z.model hx hx'
theorem card_eq_lem_234 {q : ℕ} {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ b, (x b).ConvexMeasureNs1992 I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (convexMeasureDef_696 x A s)) (Z.F (convexMeasureDef_696 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [convexMeasureDef_696, ConvexMeasureNs406.convex_measure_eq_lem_6]
  | insert i A hi ih =>
    simp only [convex_measure_eq_lem_6900]
    rw [convex_measure_eq_of_disjoint_lem_78 Z ((hx (s i)).IsSumEqPred i) ((hx !s i).IsSumEqPred i) (convex_measure_eq_lem_484 hx A s)
      (convex_measure_eq_lem_484 hx A _) (disjoint_prop_lem_20 hi), ih,
      (integrable_integral_eq_lem_14 Z ⟨_, (hx (s i)).IsSumEqPred i⟩ ⟨_, (hx !s i).IsSumEqPred i⟩).2,
      convex_measure_eq_lem_3266 hx Z.model.witt_subspace_eq_of_mvpoly_poly_lem_350 i (s i), ← (integrable_integral_eq_lem_14 Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}
include hℓ

theorem log_le_lem_1524 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ}
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) {C : ℝ} (hC : ∀ sh w, MatrixStruct68 s.v sh w → matrixDef_120 s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.convex_measure_prop_of_prime_lem.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem convex_measure_le_lem_4144 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    abelian_heights_eq_lem_3072 Z.J x x' ϑ - 2 ≤ abelian_heights_eq_lem_3072 (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hy : y.CombinatoricsGraphNs34) (hy' : y'.CombinatoricsGraphNs34) =>
    log_le_lem_1524 Z hℓ (convex_measure_eq_lem_7456 hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have artinGaloisDef_934 := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at artinGaloisDef_934
      simpa [matrixDef_120, WittSubspaceNs1120.mvpoly_poly_eq_lem_28, Fintype.sum_bool, Finset.univ_unique] using artinGaloisDef_934
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have h_step_hyp_66 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [abelian_heights_eq_lem_3072]
  nlinarith
variable (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ))
include R

theorem integrable_integral_le_lem_4 : ∃ n : {x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} → R.T.X, ∀ x x',
    IntegrableOn (abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt matrix_linear_exists_lem_288 using fun y : {x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} =>
    R.convex_measure_eq_zero_lem_962 convex_measure_eq_lem_7592 Z.model (Z.model.convex_measure_eq_of_prime_lem_4 hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [convex_measure_eq_lem_6916 R (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ) y.2 y'.2 (matrix_linear_exists_lem_288 y).1 (matrix_linear_exists_lem_288 y').1]
  exact ⟨(Chain2.integrable_eq_lem_38 _ _).add (Chain2.integrable_eq_lem_38 _ _),
    (integral_eq_lem_276 _ _).add (integral_eq_lem_276 _ _), fun _ => add_nonneg (convex_measure_le_lem_4006 _ _ _)
      (convex_measure_le_lem_4006 _ _ _), integral_eq_lem_258 _ _⟩
theorem integral_le_lem_130 {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ b, (x b).ConvexMeasureNs1992 I) :
    ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨matrix_linear_nonempty_lem_12, h_mem_hyp_2430⟩ := integrable_integral_le_lem_4 Z hℓ R
  have plus : ∀ b, (x b).CombinatoricsGraphNs34 := fun b => ⟨I, hx b⟩
  have cont : Continuous (abelian_heights_eq_lem_3072 Z.J (x true) (x false)) := by
    rw [convex_measure_eq_lem_5960 Z (plus true) (plus false)]
    exact continuous_const.mul (cont_integrable_eq_lem_4 _)
  refine integral_le_of_integrable_lem_2 (integrable_integral_eq_lem_14 Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have polynomial_rings_exists_of_coeff_lem_6 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (convexMeasureDef_696 x Finset.univ s).CombinatoricsGraphNs34 :=
    fun s => ⟨_, convex_measure_eq_lem_484 hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, abelian_heights_eq_lem_3072 Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (matrix_linear_nonempty_lem_12 ⟨_, pc s⟩) (matrix_linear_nonempty_lem_12 ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := h_mem_hyp_2430 ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have supp_coeff_eq_lem_16 : dist (Z.F (convexMeasureDef_696 x Finset.univ s)) (Z.F (convexMeasureDef_696 x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg polynomial_rings_exists_of_coeff_lem_6.le dist_nonneg)).1 (by
        rw [card_eq_lem_234 Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := integral_le_of_cont_integrable_lem cont int nn polynomial_rings_exists_of_coeff_lem_6 hξ fun t => by
      have g := convex_measure_le_lem_4144 Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [convex_measure_eq_lem_5960 Z (pc _) (pc _), supp_coeff_eq_lem_16, tendsto_eq_lem_250 polynomial_rings_exists_of_coeff_lem_6.le] at g
      simp only [convex_measure_eq_lem_5960 Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((CoreArithmeticNs176.sum_le_lem_418 _ fun s => matrix_linear_nonempty_lem_12 ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(h_mem_hyp_2430 ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, convex_measure_eq_lem_3924 hx (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ)]))
  simp at key
  nlinarith
theorem convex_measure_eq_lem_3752 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) :
    Z.Δ ℓ (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) := by
  obtain ⟨I, hI⟩ := ConvexMeasureNs406.CoreArithmeticStruct82 (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨matrix_linear_nonempty_lem_12, h_mem_hyp_2430⟩ := integrable_integral_le_lem_4 Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ _ (convex_measure_eq_lem_7456 hx hx' t))
    (Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ _ (convex_measure_eq_lem_7456 hx' hx t))
  have e := convex_measure_eq_of_cont_integrable_lem (h_mem_hyp_2430 ⟨x, hx⟩ ⟨x', hx'⟩).1 (integrable_integral_eq_lem_14 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_le_lem_130 Z hℓ R hI) (h_mem_hyp_2430 ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [convex_measure_eq_lem_5960 Z hx hx']
      exact continuous_const.mul (cont_integrable_eq_lem_4 _)) val_fld_2606
  have := le ϑ
  simp only [abelian_heights_eq_lem_3072] at e
  linarith [this.1, this.2]
end Prime

end PlacedTensorLiouville.ConvexMeasureNs266
