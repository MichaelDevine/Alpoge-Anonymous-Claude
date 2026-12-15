module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs266ContIntegrableEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsIntegral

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
  have le : ∀ {x x' : ConvexMeasureNs406 N}, Q x → Q x' → ∀ ϑ, f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have core_arithmetic_eq_lem_15176 := convex_measure_eq_lem_7456 hx' hx (-ϑ)
      have raise := h.raise _ ϑ core_arithmetic_eq_lem_15176
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2⟩ (convex_measure_eq_lem_7456 hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_232]
      · rintro (_ | _) (_ | _) <;> simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_232]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def abelian_heights_eq_lem_3072 (ϑ : ℝ) : ℝ := (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)

theorem convex_measure_eq_lem_7590 : abelian_heights_eq_lem_3072 f x x' = abelian_heights_eq_lem_3072 f x' x := funext fun _ => add_comm _ _

theorem convex_measure_eq_lem_1558 (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) :
    abelian_heights_eq_lem_3072 f (x.move g) (x'.move g) = abelian_heights_eq_lem_3072 f x x' := by
  have e : ∀ {x x' : ConvexMeasureNs406 N}, Q x → Q x' → ∀ ϑ, f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.move g) (x'.move g) ϑ) = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (convex_measure_eq_lem_7456 hx hx' ϑ) hg]
      simp only [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_724, apply_ite (ConvexMeasureNs406.move g)]
  funext ϑ
  rw [abelian_heights_eq_lem_3072, e hx hx', e hx' hx, abelian_heights_eq_lem_3072]

theorem convex_measure_eq_of_disjoint_lem_38 (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.ConvexMeasureNs1992 I) (hI' : x'.ConvexMeasureNs1992 I)
    {w : ConvexMeasureNs406 N} (hw : Q w) (hw' : w.ConvexMeasureNs1992 I') (hd : Disjoint I I') : abelian_heights_eq_lem_3072 f (x.add w) (x'.add w) = abelian_heights_eq_lem_3072 f x x' := by
  have e : ∀ {x x' : ConvexMeasureNs406 N}, Q x → Q x' → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I → ∀ ϑ,
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.add w) (x'.add w) ϑ) = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (convex_measure_eq_lem_7456 hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_724, apply_ite fun y : ConvexMeasureNs406 N => y.add w]
  funext ϑ
  rw [abelian_heights_eq_lem_3072, e hx hx' hI hI', e hx' hx hI' hI, abelian_heights_eq_lem_3072]

variable [DecidableEq N]

theorem convex_measure_eq_lem_6880 (R : ConvexMeasureNs1674 Q f) (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : Chain2.coeffAbsSumDef n n' ϑ = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ := by
  have shift : (ConvexMeasureNs1242.shift ϑ n'.pt).1 = R.T.tensorPower (-ϑ) n'.pt.1 := by
    rw [R.T.prop_fld_156, neg_neg]
    rfl
  have idx := Closed2.convex_measure_eq_lem_4834 n.pt.2 (n.pt ⊓ ConvexMeasureNs1242.shift ϑ n'.pt).2
  rw [Closed2.IsArtinGaloisLtPred2, Sublattice.coe_inf, R.T.prop_fld_2318, R.T.convex_measure_eq_zero_lem_766 inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.core_arithmetic_eq_lem_324 hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem convex_measure_eq_lem_6916 (R : ConvexMeasureNs1674 Q f) (h : CoreArithmeticNs134 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : abelian_heights_eq_lem_3072 f x x' = fun ϑ => Chain2.coeffAbsSumDef n n' ϑ + Chain2.coeffAbsSumDef n' n ϑ :=
  funext fun ϑ => by rw [convex_measure_eq_lem_6880 R h hx hx' hn hn', convex_measure_eq_lem_6880 R h hx' hx hn' hn, abelian_heights_eq_lem_3072]
end ConvexMeasureNs564

section CoreArithmeticNs2426
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L] (F G : Chain2 L)
theorem convex_measure_le_lem_4006 (r : ℝ) : 0 ≤ Chain2.coeffAbsSumDef F G r := ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _
theorem integral_eq_lem_276 : Antitone (Chain2.coeffAbsSumDef F G) := fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (G.mono_eq_lem_100 h)
theorem integral_eq_lem_258 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (Chain2.coeffAbsSumDef F G r + Chain2.coeffAbsSumDef G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (convex_measure_le_lem_4006 F G r) (convex_measure_le_lem_4006 G F r)))
end CoreArithmeticNs2426

section Cube
variable {q : ℕ} {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16}

variable (x) in
def convexMeasureDef_696 (A : Finset (Fin q)) (s : Fin q → Bool) : ConvexMeasureNs406 CombinatoricsGraphNs16 := ConvexMeasureNs406.core_arithmetic_prop_lem_8 A fun i => (x (s i)).IsSumEqPred i

variable (I) in
def disjointDef (A : Finset (Fin q)) : Finset CombinatoricsGraphNs16 := A.biUnion fun i => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)

private theorem disjoint_eq_lem_8 {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1).symm

theorem disjoint_prop_lem_20 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 i)) (disjointDef I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_eq_lem_8 fun e => h (e ▸ hj)

theorem convex_measure_eq_lem_6900 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    convexMeasureDef_696 x (insert i A) s = ((x (s i)).IsSumEqPred i).add (convexMeasureDef_696 x A s) := ConvexMeasureNs406.convex_measure_eq_lem_114 A i _

theorem convex_measure_eq_lem_2392 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    convexMeasureDef_696 x A (Function.update s i b) = convexMeasureDef_696 x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).IsSumEqPred j t = (x (s j)).IsSumEqPred j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [convexMeasureDef_696, ConvexMeasureNs406.core_arithmetic_prop_lem_8, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).ConvexMeasureNs1992 I)
include hx

theorem convex_measure_eq_lem_484 (A : Finset (Fin q)) (s : Fin q → Bool) : (convexMeasureDef_696 x A s).ConvexMeasureNs1992 (disjointDef I A) :=
  ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 A _ _ (fun _ _ => (hx _).IsSumEqPred _) fun _ _ _ _ => disjoint_eq_lem_8

variable {f : MatrixStruct66 CombinatoricsGraphNs16} (h : CoreArithmeticNs134 ConvexMeasureNs406.CombinatoricsGraphNs34 f)
include h

theorem convex_measure_eq_lem_3266 (c : ℕ) (b : Bool) : abelian_heights_eq_lem_3072 f ((x b).IsSumEqPred c) ((x !b).IsSumEqPred c) = abelian_heights_eq_lem_3072 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := convex_measure_eq_lem_6410 c I
  rw [hg _ (hx _), hg _ (hx _), convex_measure_eq_lem_1558 h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [convex_measure_eq_lem_7590, rfl]

theorem convex_measure_eq_lem_3924 (s : Fin q → Bool) (i : Fin q) :
    abelian_heights_eq_lem_3072 f (convexMeasureDef_696 x Finset.univ s) (convexMeasureDef_696 x Finset.univ (Function.update s i !s i)) = abelian_heights_eq_lem_3072 f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), convex_measure_eq_lem_6900, convex_measure_eq_lem_6900, convex_measure_eq_lem_2392 out, Function.update_self,
    convex_measure_eq_of_disjoint_lem_38 h ⟨_, (hx _).IsSumEqPred _⟩ ⟨_, (hx _).IsSumEqPred _⟩ ((hx _).IsSumEqPred _) ((hx _).IsSumEqPred _) ⟨_, convex_measure_eq_lem_484 hx _ s⟩
      (convex_measure_eq_lem_484 hx _ s) (disjoint_prop_lem_20 out), convex_measure_eq_lem_3266 hx h]
end Cube

section Zero
variable (Z : Full) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem convex_measure_eq_lem_5966 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 (Z.F x) (Z.F x') = convexMeasureDef_62 p q r :=
    FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => (convex_measure_eq_lem_5330 p q r a b).trans (h a b).symm
  rw [Z.rep.convex_measure_eq_of_prime_lem_54 convex_measure_eq_lem_7592 Z.model hx hx', law, integral_eq_lem_142]
  rw [FilteredRingGrading.integral_eq_lem_174, law, integral_eq_lem_18]

theorem convex_measure_eq_lem_5960 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    abelian_heights_eq_lem_3072 Z.J x x' = fun ϑ => 2 * integralDef_20 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [abelian_heights_eq_lem_3072, convex_measure_eq_lem_5966 Z hx hx', convex_measure_eq_lem_5966 Z hx' hx, dist_comm (Z.F x')]
  ring

theorem convex_measure_eq_of_disjoint_lem_78 {I I' : Finset CombinatoricsGraphNs16} {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I')
    (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset CombinatoricsGraphNs16} {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 A → ∀ a,
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (Z.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 Z.model ⟨I, hx'⟩).1.symm)

theorem integrable_integral_eq_lem_14 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) : IntegrableOn (abelian_heights_eq_lem_3072 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 Z.J x x' ϑ := Z.rep.abs_le_lem_16 convex_measure_eq_lem_7592 Z.model hx hx'

theorem card_eq_lem_234 {q : ℕ} {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ b, (x b).ConvexMeasureNs1992 I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (convexMeasureDef_696 x A s)) (Z.F (convexMeasureDef_696 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [convexMeasureDef_696, ConvexMeasureNs406.convex_measure_eq_lem_6]
  | insert i A hi ih =>
    rw [convex_measure_eq_lem_6900, convex_measure_eq_lem_6900, convex_measure_eq_of_disjoint_lem_78 Z ((hx _).IsSumEqPred _) ((hx _).IsSumEqPred _) (convex_measure_eq_lem_484 hx _ _) (convex_measure_eq_lem_484 hx _ _)
      (disjoint_prop_lem_20 hi), ih, (integrable_integral_eq_lem_14 Z ⟨_, (hx _).IsSumEqPred _⟩ ⟨_, (hx _).IsSumEqPred _⟩).2,
      convex_measure_eq_lem_3266 hx Z.model.witt_subspace_eq_of_mvpoly_poly_lem_350, ← (integrable_integral_eq_lem_14 Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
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
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.convex_measure_prop_of_prime_lem.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem convex_measure_le_lem_4144 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) : abelian_heights_eq_lem_3072 Z.J x x' ϑ - 2 ≤ abelian_heights_eq_lem_3072 (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - Z.Δ ℓ (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_le_lem_1524 Z hℓ (convex_measure_eq_lem_7456 hx hx' ϑ) fun _ _ => log_le_of_matrix_lem_2).trans (Real.log_le_log two_pos two)
  rw [abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072]
  linarith [one hx hx', one hx' hx]

variable (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ))
include R

theorem integrable_integral_le_lem_4 : ∃ n : {x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} → R.T.X, ∀ x x', IntegrableOn (abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.convex_measure_eq_of_prime_lem_4 hℓ
  choose n hn _ using fun x : {x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} => R.convex_measure_eq_zero_lem_962 convex_measure_eq_lem_7592 Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [convex_measure_eq_lem_6916 R hf.witt_subspace_eq_of_mvpoly_poly_lem_350 x.2 x'.2 (hn x) (hn x')]
  exact ⟨(Chain2.integrable_eq_lem_38 _ _).add (Chain2.integrable_eq_lem_38 _ _), (integral_eq_lem_276 _ _).add (integral_eq_lem_276 _ _),
    fun _ => add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _), integral_eq_lem_258 _ _⟩

theorem integral_le_lem_130 {I : Finset CombinatoricsGraphNs16} {x : Bool → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ b, (x b).ConvexMeasureNs1992 I) :
    ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := integrable_integral_le_lem_4 Z hℓ R
  have plus : ∀ b, (x b).CombinatoricsGraphNs34 := fun b => ⟨I, hx b⟩
  refine integral_le_of_integrable_lem_2 (integrable_integral_eq_lem_14 Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} :=
    fun s => ⟨convexMeasureDef_696 x Finset.univ s, _, convex_measure_eq_lem_484 hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, abelian_heights_eq_lem_3072 Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), card_eq_lem_234 Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (integral_le_of_cont_integrable_lem ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact convex_measure_eq_lem_5960 Z (plus _) (plus _) ▸ (cont_integrable_eq_lem_4 _).const_mul 2
    · refine le_of_eq_of_le ?_ (convex_measure_le_lem_4144 Z hℓ (y s).2 (y _).2 _)
      simp only [convex_measure_eq_lem_5960 Z (plus _) (plus _), convex_measure_eq_lem_5960 Z (y _).2 (y _).2, dist, tendsto_eq_lem_250 pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, abelian_heights_eq_lem_3072 (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, convex_measure_eq_lem_3924 hx (Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ)]
  have convexMeasureDef_696 := (Finset.sum_le_sum fun s _ => diag s).trans (sum_le_lem_418 (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at convexMeasureDef_696
  linarith [le_of_mul_le_mul_left convexMeasureDef_696 (Nat.cast_pos.2 Fintype.card_pos)]

theorem convex_measure_eq_lem_3752 (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) :
    Z.Δ ℓ (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) := by
  have le : ∀ {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → ∀ ϑ, Z.Δ ℓ (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ _ (convex_measure_eq_lem_7456 hx hx' ϑ)
  obtain ⟨I, hI⟩ := ConvexMeasureNs406.CoreArithmeticStruct82 (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := integrable_integral_le_lem_4 Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := convex_measure_eq_of_cont_integrable_lem int (integrable_integral_eq_lem_14 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_le_lem_130 Z hℓ R hI) anti (convex_measure_eq_lem_5960 Z hx hx' ▸ (cont_integrable_eq_lem_4 _).const_mul 2) val_fld_2606
  rw [abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end PlacedTensorLiouville.ConvexMeasureNs266
