module
public import Proofs.CoreArithmetic.CoreArithmeticNs786ArtinGaloisStruct12Part2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {N : ConvexMeasureNs1682.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem core_arithmetic_le_lem_4036 {M : CoreArithmeticNs3730.{0} ℤ} (X Y Z : M.toCoreArithmeticNs170.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.convex_measure_eq_zero_lem_766 (le_sup_left : Y ≤ Y ⊔ Z)] using M.convex_measure_le_lem_2974 X Y (Y ⊔ Z)

variable (N ι) in
structure CoreArithmeticNs2202 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, coreArithmeticDef_1892 N q ι ≤ a q

namespace CoreArithmeticNs2202
variable (A B : CoreArithmeticNs2202 N ι) (C : CoreArithmeticNs2202 N κ)

theorem core_arithmetic_eq_lem_22624 : MatrixLinearNs1514 (ArtinGaloisStruct12 N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (core_arithmetic_eq_lem_24300 q).le.trans (A.ge q)⟩

def coreArithmeticDef_2340 (a : ℕ → N.L ι) (h : Antitone a) : CoreArithmeticNs2202 N ι where
  a q := a q ⊔ coreArithmeticDef_1892 N q ι
  anti _ _ hq := sup_le_sup (h hq) (core_arithmetic_eq_lem_3852 (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def IsWittSubspaceLePred2 : CoreArithmeticNs2202 N ι := ⟨fun q => coreArithmeticDef_1892 N q ι, fun _ _ hq => core_arithmetic_eq_lem_3852 (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def IsCoreArithmeticMemPred30 (D : N.L ι) : CoreArithmeticNs2202 N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def matrixDef_342 {s : ℕ → N.toCoreArithmeticNs170.Sub ι} (hs : MatrixLinearNs1514 (ArtinGaloisStruct12 N) s) (mem : ∀ q, s q ∈ N.L ι) : CoreArithmeticNs2202 N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((core_arithmetic_eq_lem_24300 q).ge.trans (hs.ge q))⟩

theorem matrix_eq_lem_268 (t : Matrix κ ι ℤ) : MatrixLinearNs1514 (ArtinGaloisStruct12 N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (matrix_le_lem_6 t (A.core_arithmetic_eq_lem_22624.anti h)) (C.core_arithmetic_eq_lem_22624.anti h), fun q => le_sup_of_le_right (C.core_arithmetic_eq_lem_22624.ge q)⟩

def matrixMatrixDef_66 (t : Matrix κ ι ℤ) : CoreArithmeticNs2202 N κ :=
  matrixDef_342 (A.matrix_eq_lem_268 C t) fun q => N.matrix_mem_fld t _ (A.a q).2 _ (C.a q).2

def IsMatrixIffPred12 (t : Matrix κ ι ℤ) : CoreArithmeticNs2202 N ι :=
  matrixDef_342 (A.core_arithmetic_eq_lem_22624.convex_measure_prop_lem_8 (C.core_arithmetic_eq_lem_22624.tensorLiouvilleDef_10 t)) fun q => N.core_arithmetic_prop_of_matrix_lem_134 t _ (A.a q).2 _ (C.a q).2

variable (r : CoreArithmeticNs42 N.toCoreArithmeticNs3730 (ArtinGaloisStruct12 N))

def convexMeasureDef_2 : r.N.toCoreArithmeticNs170.Sub ι := r.lim fun q => (A.a q).1

theorem core_arithmetic_eq_lem_6942 (a : ℕ → N.L ι) (h : Antitone a) : (coreArithmeticDef_2340 a h).convexMeasureDef_2 r = r.lim fun q => (a q).1 := by
  have e := CoreArithmeticNs42.core_arithmetic_eq_lem_23708 core_arithmetic_eq_lem_822 r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [core_arithmetic_eq_lem_24300] at e
  exact e

theorem core_arithmetic_eq_lem_18834 : (IsWittSubspaceLePred2 : CoreArithmeticNs2202 N ι).convexMeasureDef_2 r = ⊥ := by
  have e := CoreArithmeticNs42.core_arithmetic_eq_lem_23708 core_arithmetic_eq_lem_822 r (A := fun _ => (⊥ : N.toCoreArithmeticNs170.Sub ι)) antitone_const
  simp only [bot_sup_eq, core_arithmetic_eq_lem_24300, r.bot] at e
  exact e

theorem matrix_eq_lem_1096 (D : N.L ι) : (A.IsCoreArithmeticMemPred30 D).convexMeasureDef_2 r = A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r D.1 :=
  r.sup A.core_arithmetic_eq_lem_22624.anti antitone_const

theorem matrix_eq_lem_604 (t : Matrix κ ι ℤ) : (A.matrixMatrixDef_66 C t).convexMeasureDef_2 r = (A.convexMeasureDef_2 r).map t ⊔ C.convexMeasureDef_2 r :=
  (r.sup (fun _ _ h => matrix_le_lem_6 t (A.core_arithmetic_eq_lem_22624.anti h)) C.core_arithmetic_eq_lem_22624.anti).trans
    (congrArg (· ⊔ C.convexMeasureDef_2 r) (r.map t A.core_arithmetic_eq_lem_22624.anti))

theorem core_arithmetic_eq_of_matrix_lem_662 (t : Matrix κ ι ℤ) : (A.IsMatrixIffPred12 C t).convexMeasureDef_2 r = A.convexMeasureDef_2 r ⊓ (C.convexMeasureDef_2 r).tensorLiouvilleDef_10 t :=
  (r.inf A.core_arithmetic_eq_lem_22624 (C.core_arithmetic_eq_lem_22624.tensorLiouvilleDef_10 t)).trans (congrArg (A.convexMeasureDef_2 r ⊓ ·) (r.comap t C.core_arithmetic_eq_lem_22624))

theorem core_arithmetic_eq_lem_16936 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def IsCoreArithmeticLePred444 (s : ℝ) : r.N.toCoreArithmeticNs170.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem core_arithmetic_exists_lem_800 (s : ℝ) (h : A.convexMeasureDef_2 r ≤ B.convexMeasureDef_2 r) : A.IsCoreArithmeticLePred444 r s ≤ B.IsCoreArithmeticLePred444 r s := by
  refine r.core_arithmetic_prop_of_tendsto_lem (A.core_arithmetic_eq_lem_16936 s) (B.core_arithmetic_eq_lem_16936 s) fun q => ?_
  have t := r.tendsto_eq_lem_154 A.core_arithmetic_eq_lem_22624.anti B.core_arithmetic_eq_lem_22624.anti h q
  rw [B.core_arithmetic_eq_lem_22624.core_arithmetic_eq_lem_23708 q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (core_arithmetic_le_lem_4036 _ _ _).trans (N.prop_fld_192 s ι _ _).le

theorem tensor_liouville_eq_lem_190 (D : N.L ι) : ∃ b ∈ N.L ι, IsCoreArithmeticEqPred10 r b = A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r D.1 := by
  have anti := (A.IsCoreArithmeticMemPred30 D).core_arithmetic_eq_lem_22624.anti
  obtain ⟨b, hb, le, lim⟩ :=
    convex_measure_exists_lem_48 (fun n => ((A.IsCoreArithmeticMemPred30 D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.core_arithmetic_prop_of_tendsto_lem anti antitone_const fun q => ?_)).trans (A.matrix_eq_lem_1096 r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => core_arithmetic_le_lem_4036 _ _ _

theorem core_arithmetic_eq_lem_12744 : r.N.rel (A.convexMeasureDef_2 r) (B.convexMeasureDef_2 r) = ⨆ φ : ℕ, r.N.rel (A.convexMeasureDef_2 r) (B.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι)) := by
  refine le_antisymm ((r.rel A.core_arithmetic_eq_lem_22624.anti B.core_arithmetic_eq_lem_22624.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => core_arithmetic_le_lem_4036 _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.convexMeasureDef_204 q ι := fun _ _ h => sup_le_sup_right (B.core_arithmetic_eq_lem_22624.anti h) _
  have e : B.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 q ι) = r.lim fun q' => (B.a q').1 ⊔ N.convexMeasureDef_204 q ι :=
    (r.sup B.core_arithmetic_eq_lem_22624.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.core_arithmetic_eq_lem_22624.anti hB).symm
  beta_reduce
  rw [core_arithmetic_eq_lem_24300, sup_assoc, sup_idem]
end CoreArithmeticNs2202

variable (r : CoreArithmeticNs42 N.toCoreArithmeticNs3730 (ArtinGaloisStruct12 N))

theorem core_arithmetic_eq_lem_26 : SupClosed (Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨CoreArithmeticNs2202.coreArithmeticDef_2340 (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ _).trans (r.sup A.core_arithmetic_eq_lem_22624.anti B.core_arithmetic_eq_lem_22624.anti)⟩

theorem core_arithmetic_eq_lem_52 : InfClosed (Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.core_arithmetic_eq_lem_22624 B.core_arithmetic_eq_lem_22624⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toCoreArithmeticNs170.Sub ι) :=
  ⟨Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r, core_arithmetic_eq_lem_26 r, core_arithmetic_eq_lem_52 r⟩

private theorem matrix_mem_lem_26 (D : N.L ι) : IsCoreArithmeticEqPred10 r D.1 ∈ imC r ι :=
  ⟨_, CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r (fun _ => D) antitone_const⟩

theorem core_arithmetic_mem_of_matrix_lem_32 (t : Matrix κ ι ℤ) {S : r.N.toCoreArithmeticNs170.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrixMatrixDef_66 CoreArithmeticNs2202.IsWittSubspaceLePred2 t, (A.matrix_eq_lem_604 _ r t).trans (by rw [CoreArithmeticNs2202.core_arithmetic_eq_lem_18834, sup_bot_eq])⟩

open Classical in
def tensorPower (t : ℝ) (S : r.N.toCoreArithmeticNs170.Sub ι) : r.N.toCoreArithmeticNs170.Sub ι :=
  if h : ∃ A : CoreArithmeticNs2202 N ι, A.convexMeasureDef_2 r = S then h.choose.IsCoreArithmeticLePred444 r (-t) else S

theorem core_arithmetic_exists_lem_186 (t : ℝ) (A : CoreArithmeticNs2202 N ι) : tensorPower r t (A.convexMeasureDef_2 r) = A.IsCoreArithmeticLePred444 r (-t) := by
  have h : ∃ B : CoreArithmeticNs2202 N ι, B.convexMeasureDef_2 r = A.convexMeasureDef_2 r := ⟨A, rfl⟩
  simp only [tensorPower, h, ↓reduceDIte]
  exact le_antisymm (CoreArithmeticNs2202.core_arithmetic_exists_lem_800 r _ h.choose_spec.le) (CoreArithmeticNs2202.core_arithmetic_exists_lem_800 r _ h.choose_spec.ge)

private theorem core_arithmetic_le_lem_746 (c : ℝ) : r.lim (fun q : ℕ => N.convexMeasureDef_204 (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.core_arithmetic_le_lem_28 (fun _ _ h => core_arithmetic_eq_lem_3852 (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, core_arithmetic_eq_lem_24300]
  exact core_arithmetic_eq_lem_3852 (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem core_arithmetic_eq_lem_14378 (t : ℝ) (A : N.L ι) : tensorPower r t (IsCoreArithmeticEqPred10 r A.1) = IsCoreArithmeticEqPred10 r (N.shift (-t) ι A).1 := by
  have e : IsCoreArithmeticEqPred10 r A.1 = (CoreArithmeticNs2202.coreArithmeticDef_2340 (fun _ => A) antitone_const).convexMeasureDef_2 r := (CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ _).symm
  rw [e, core_arithmetic_exists_lem_186]
  refine (congrArg r.lim (funext fun q => core_arithmetic_eq_lem_7198 (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => core_arithmetic_eq_lem_3852 (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [core_arithmetic_le_lem_746, sup_bot_eq]
  rfl

theorem convex_measure_mem_lem_80 (φ : ℝ) : tensorPower r φ ((IsCoreArithmeticEqPred10 r N.o).pow ι) = IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι) := by
  rw [← core_arithmetic_eq_lem_4720]
  exact core_arithmetic_eq_lem_14378 r φ ⟨_, N.matrix_mem_lem_52 ι⟩

theorem core_arithmetic_eq_lem_20178 (t φ : ℝ) (A : CoreArithmeticNs2202 N ι) :
    tensorPower r t (A.convexMeasureDef_2 r) ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι) = tensorPower r t (A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 (φ - t) ι)) := by
  have e := A.matrix_eq_lem_1096 r (coreArithmeticDef_1892 N (φ - t) ι)
  rw [core_arithmetic_mem_lem_768] at e
  rw [← e, core_arithmetic_exists_lem_186, core_arithmetic_exists_lem_186]
  refine (r.sup (A.core_arithmetic_eq_lem_16936 (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (core_arithmetic_eq_lem_7198 (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.ArtinGaloisNs2378)
include h

theorem core_arithmetic_eventually_lem_4 (S : ℕ → r.N.toCoreArithmeticNs170.Sub ι) (hS : ∀ n, S n ∈ coreArithmeticDef_2772 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.convexMeasureDef_204 n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (core_arithmetic_mem_lem_930 (n : ℝ))
    have e' : IsCoreArithmeticEqPred10 r (D n) = IsCoreArithmeticEqPred10 r (D (n + 1) ⊔ N.convexMeasureDef_204 n ι) := by rw [matrix_eq_lem_2882, e, e]; exact step n
    exact le_antisymm ((core_arithmetic_iff_lem_732 r (matrix_eq_lem_1252 h m)).1 e'.le) ((core_arithmetic_iff_lem_732 r (matrix_eq_lem_1252 h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.convexMeasureDef_204 n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(CoreArithmeticNs2202.matrixDef_342 (s := D) ⟨anti, fun q => (core_arithmetic_eq_lem_24300 q).trans_le (ge q)⟩ hD).convexMeasureDef_2 r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.convexMeasureDef_204 n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (core_arithmetic_eq_lem_3852 (Nat.cast_le.2 hq) : N.convexMeasureDef_204 q ι ≤ N.convexMeasureDef_204 n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.core_arithmetic_eq_lem_8302 (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def submodule_mem_lem_6 : Closed2 where
  toConvexMeasureNs1682 := norm r h
  C ι _ := imC r ι
  prop_fld_1106 ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact matrix_mem_lem_26 r ⟨D, hD⟩
  bot_mem' ι _ := ⟨CoreArithmeticNs2202.IsWittSubspaceLePred2, CoreArithmeticNs2202.core_arithmetic_eq_lem_18834 r⟩
  matrix_mem_fld_2 t _ := core_arithmetic_mem_of_matrix_lem_32 r t
  convex_measure_prop_of_matrix_lem_4 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.IsMatrixIffPred12 B t, A.core_arithmetic_eq_of_matrix_lem_662 B r t⟩
  prop_fld_1370 S hS T hT := by
    classical
    rw [matrix_eq_lem_1318]
    exact (imC r _).sup_mem (core_arithmetic_mem_of_matrix_lem_32 r _ hS) (core_arithmetic_mem_of_matrix_lem_32 r _ hT)
  tensorPower t _ _ := tensorPower r t
  submodule_lt_lem_10 t ι _ := by
    rintro _ ⟨A, rfl⟩
    show tensorPower r t (A.convexMeasureDef_2 r) ∈ imC r ι
    rw [core_arithmetic_exists_lem_186]
    exact ⟨_, CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ (A.core_arithmetic_eq_lem_16936 (-t))⟩
  prop_fld_156 t ι _ S := by
    obtain ⟨D, rfl⟩ := (surjDef_2 r h ι).surjective S
    show tensorPower r t (surjDef_2 r h ι D).1 = (coreArithmeticDef_716 r h (-t) ι (surjDef_2 r h ι D)).1
    rw [core_arithmetic_eq_lem_10094, core_arithmetic_eq_lem_9566, core_arithmetic_eq_lem_9566]
    exact core_arithmetic_eq_lem_14378 r t D
  polynomial_rings_le_lem_388 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show tensorPower r t (A.convexMeasureDef_2 r) ≤ A.convexMeasureDef_2 r
    rw [core_arithmetic_exists_lem_186]
    exact r.mono (A.core_arithmetic_eq_lem_16936 _) A.core_arithmetic_eq_lem_22624.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, convex_measure_eq_lem_4136])
  core_arithmetic_eq_lem_20178 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [convex_measure_mem_lem_80, convex_measure_mem_lem_80]
    exact core_arithmetic_eq_lem_20178 r t φ A
  prop_fld_1992 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.tensor_liouville_eq_lem_190 r (coreArithmeticDef_1892 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (convex_measure_mem_lem_80 r φ).symm)⟩
  card_eq_of_matrix_lem_10 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.convexMeasureDef_2 r) (B.convexMeasureDef_2 r) = ⨆ φ : ℕ, r.N.rel (A.convexMeasureDef_2 r ⊔ B.convexMeasureDef_2 r ⊔ tensorPower r φ ((IsCoreArithmeticEqPred10 r N.o).pow ι))
      (B.convexMeasureDef_2 r ⊔ tensorPower r φ ((IsCoreArithmeticEqPred10 r N.o).pow ι))
    refine (A.core_arithmetic_eq_lem_12744 B r).trans (iSup_congr fun φ => ?_)
    rw [convex_measure_mem_lem_80, sup_assoc, CoreArithmeticNs3730.matrix_linear_eq_lem_12718]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [convex_measure_mem_lem_80] at step ⊢
    exact core_arithmetic_eventually_lem_4 r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [convex_measure_mem_lem_80, convex_measure_mem_lem_80, core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h (core_arithmetic_mem_lem_930 _)), core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h hD)]

end PlacedTensorLiouville.CoreArithmeticNs786
