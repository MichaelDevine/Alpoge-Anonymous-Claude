module

public import Proofs.CoreArithmetic.CoreArithmeticNs786ArtinGaloisStruct12

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {N : ConvexMeasureNs1682.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure CoreArithmeticNs2202 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, coreArithmeticDef_1892 N q ι ≤ a q

namespace CoreArithmeticNs2202
variable (A B : CoreArithmeticNs2202 N ι) (C : CoreArithmeticNs2202 N κ)

theorem core_arithmetic_eq_lem_22624 : MatrixLinearNs1514 (ArtinGaloisStruct12 N) fun q => (A.a q).1 := ⟨A.anti, fun q => (core_arithmetic_eq_lem_24300 q).trans_le (A.ge q)⟩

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
  ⟨fun _ _ hq => sup_le_sup (matrix_le_lem_6 t (A.core_arithmetic_eq_lem_22624.anti hq)) (C.core_arithmetic_eq_lem_22624.anti hq),
    fun q => (C.core_arithmetic_eq_lem_22624.ge q).trans le_sup_right⟩

def matrixMatrixDef_66 (t : Matrix κ ι ℤ) : CoreArithmeticNs2202 N κ :=
  matrixDef_342 (A.matrix_eq_lem_268 C t) fun q => N.matrix_mem_fld t _ (A.a q).2 _ (C.a q).2

def IsMatrixIffPred12 (t : Matrix κ ι ℤ) : CoreArithmeticNs2202 N ι :=
  matrixDef_342 (A.core_arithmetic_eq_lem_22624.convex_measure_prop_lem_8 (C.core_arithmetic_eq_lem_22624.tensorLiouvilleDef_10 t)) fun q => N.core_arithmetic_prop_of_matrix_lem_134 t _ (A.a q).2 _ (C.a q).2

variable (r : CoreArithmeticNs42 N.toCoreArithmeticNs3730 (ArtinGaloisStruct12 N))

def convexMeasureDef_2 : r.N.toCoreArithmeticNs170.Sub ι := r.lim fun q => (A.a q).1

theorem core_arithmetic_eq_lem_6942 (a : ℕ → N.L ι) (h : Antitone a) : (coreArithmeticDef_2340 a h).convexMeasureDef_2 r = r.lim fun q => (a q).1 := by
  rw [← r.core_arithmetic_eq_lem_23708 core_arithmetic_eq_lem_822 (A := fun q => (a q).1) h]
  simp only [core_arithmetic_eq_lem_24300]
  rfl

theorem core_arithmetic_eq_lem_18834 : (IsWittSubspaceLePred2 : CoreArithmeticNs2202 N ι).convexMeasureDef_2 r = ⊥ := by
  rw [← r.bot, ← r.core_arithmetic_eq_lem_23708 core_arithmetic_eq_lem_822 antitone_const]
  simp only [core_arithmetic_eq_lem_24300, bot_sup_eq]
  rfl

theorem matrix_eq_lem_1096 (D : N.L ι) : (A.IsCoreArithmeticMemPred30 D).convexMeasureDef_2 r = A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r D.1 := r.sup A.core_arithmetic_eq_lem_22624.anti antitone_const

theorem matrix_eq_lem_604 (t : Matrix κ ι ℤ) : (A.matrixMatrixDef_66 C t).convexMeasureDef_2 r = (A.convexMeasureDef_2 r).map t ⊔ C.convexMeasureDef_2 r := by
  rw [convexMeasureDef_2, convexMeasureDef_2, convexMeasureDef_2, ← r.map t A.core_arithmetic_eq_lem_22624.anti]
  exact r.sup (fun _ _ hq => matrix_le_lem_6 t (A.core_arithmetic_eq_lem_22624.anti hq)) C.core_arithmetic_eq_lem_22624.anti

theorem core_arithmetic_eq_of_matrix_lem_662 (t : Matrix κ ι ℤ) : (A.IsMatrixIffPred12 C t).convexMeasureDef_2 r = A.convexMeasureDef_2 r ⊓ (C.convexMeasureDef_2 r).tensorLiouvilleDef_10 t := by
  rw [convexMeasureDef_2, convexMeasureDef_2, convexMeasureDef_2, ← r.comap t C.core_arithmetic_eq_lem_22624]
  exact r.inf A.core_arithmetic_eq_lem_22624 (C.core_arithmetic_eq_lem_22624.tensorLiouvilleDef_10 t)

theorem core_arithmetic_eq_lem_16936 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def IsCoreArithmeticLePred444 (s : ℝ) : r.N.toCoreArithmeticNs170.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem core_arithmetic_exists_lem_800 (s : ℝ) (h : A.convexMeasureDef_2 r ≤ B.convexMeasureDef_2 r) : A.IsCoreArithmeticLePred444 r s ≤ B.IsCoreArithmeticLePred444 r s := by
  refine r.core_arithmetic_prop_of_tendsto_lem (A.core_arithmetic_eq_lem_16936 s) (B.core_arithmetic_eq_lem_16936 s) fun q => ?_
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 (r.tendsto_eq_lem_154 A.core_arithmetic_eq_lem_22624.anti B.core_arithmetic_eq_lem_22624.anti h q) (.of_forall fun q' => ?_)
  rw [B.core_arithmetic_eq_lem_22624.core_arithmetic_eq_lem_23708, ← N.prop_fld_192 s]
  exact N.convex_measure_le_lem_3936 _ le_sup_left

theorem tensor_liouville_eq_lem_190 (D : N.L ι) : ∃ b ∈ N.L ι, IsCoreArithmeticEqPred10 r b = A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := convex_measure_exists_lem_48 (fun q => ((A.IsCoreArithmeticMemPred30 D).a q).2) (A.IsCoreArithmeticMemPred30 D).core_arithmetic_eq_lem_22624.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← matrix_eq_lem_1096]
  exact le_antisymm (r.mono antitone_const (A.IsCoreArithmeticMemPred30 D).core_arithmetic_eq_lem_22624.anti le)
    (r.core_arithmetic_prop_of_tendsto_lem (A.IsCoreArithmeticMemPred30 D).core_arithmetic_eq_lem_22624.anti antitone_const fun q =>
      CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 lim (.of_forall fun _ => N.convex_measure_le_lem_3936 _ le_sup_left))

theorem core_arithmetic_eq_lem_12744 : r.N.rel (A.convexMeasureDef_2 r) (B.convexMeasureDef_2 r) = ⨆ φ : ℕ, r.N.rel (A.convexMeasureDef_2 r) (B.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.convex_measure_le_lem_3936 _ le_sup_left)
  rw [convexMeasureDef_2, convexMeasureDef_2, r.rel A.core_arithmetic_eq_lem_22624.anti B.core_arithmetic_eq_lem_22624.anti]
  refine iSup_mono fun q => ?_
  rw [IsCoreArithmeticEqPred10, ← r.sup B.core_arithmetic_eq_lem_22624.anti antitone_const,
    r.rel A.core_arithmetic_eq_lem_22624.anti fun _ _ h => sup_le_sup_right (B.core_arithmetic_eq_lem_22624.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.convex_measure_le_lem_3936 _ ?_)
  simp only [core_arithmetic_eq_lem_24300, sup_assoc, sup_idem, le_refl]
end CoreArithmeticNs2202

variable (r : CoreArithmeticNs42 N.toCoreArithmeticNs3730 (ArtinGaloisStruct12 N))

theorem core_arithmetic_eq_lem_26 : SupClosed (Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.matrixMatrixDef_66 B 1, by simp only [CoreArithmeticNs2202.matrix_eq_lem_604, Sub.matrix_eq_lem]⟩

theorem core_arithmetic_eq_lem_52 : InfClosed (Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.IsMatrixIffPred12 B 1, by simp only [CoreArithmeticNs2202.core_arithmetic_eq_of_matrix_lem_662, matrix_eq_lem_2506]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toCoreArithmeticNs170.Sub ι) :=
  ⟨Set.range fun A : CoreArithmeticNs2202 N ι => A.convexMeasureDef_2 r, core_arithmetic_eq_lem_26 r, core_arithmetic_eq_lem_52 r⟩

theorem core_arithmetic_mem_of_matrix_lem_32 (t : Matrix κ ι ℤ) {S : r.N.toCoreArithmeticNs170.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrixMatrixDef_66 .IsWittSubspaceLePred2 t, by simp only [CoreArithmeticNs2202.matrix_eq_lem_604, CoreArithmeticNs2202.core_arithmetic_eq_lem_18834, sup_bot_eq]⟩

open Classical in
def tensorPower (t : ℝ) (S : r.N.toCoreArithmeticNs170.Sub ι) : r.N.toCoreArithmeticNs170.Sub ι :=
  if h : ∃ A : CoreArithmeticNs2202 N ι, A.convexMeasureDef_2 r = S then h.choose.IsCoreArithmeticLePred444 r (-t) else S

theorem core_arithmetic_exists_lem_186 (t : ℝ) (A : CoreArithmeticNs2202 N ι) : tensorPower r t (A.convexMeasureDef_2 r) = A.IsCoreArithmeticLePred444 r (-t) := by
  have h : ∃ B : CoreArithmeticNs2202 N ι, B.convexMeasureDef_2 r = A.convexMeasureDef_2 r := ⟨A, rfl⟩
  rw [tensorPower, dite_eq_left h]
  exact le_antisymm (CoreArithmeticNs2202.core_arithmetic_exists_lem_800 r _ h.choose_spec.le) (CoreArithmeticNs2202.core_arithmetic_exists_lem_800 r _ h.choose_spec.ge)

theorem core_arithmetic_eq_lem_14378 (t : ℝ) (A : N.L ι) : tensorPower r t (IsCoreArithmeticEqPred10 r A.1) = IsCoreArithmeticEqPred10 r (N.shift (-t) ι A).1 := by
  let B : CoreArithmeticNs2202 N ι := .coreArithmeticDef_2340 (fun _ => A) antitone_const
  rw [show IsCoreArithmeticEqPred10 r A.1 = B.convexMeasureDef_2 r from (CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ _).symm, core_arithmetic_exists_lem_186]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.convexMeasureDef_204 (q - -t) ι :=
    fun q => core_arithmetic_eq_lem_7198 _ _ A
  refine le_antisymm (r.core_arithmetic_le_lem_28 (B.core_arithmetic_eq_lem_16936 _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.core_arithmetic_eq_lem_16936 _) fun q => le_sup_left.trans (e q).ge)
  rw [e, core_arithmetic_eq_lem_24300]
  refine sup_le_sup_left (core_arithmetic_eq_lem_3852 ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem convex_measure_mem_lem_80 (φ : ℝ) : tensorPower r φ ((IsCoreArithmeticEqPred10 r N.o).pow ι) = IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι) := by
  rw [← core_arithmetic_eq_lem_4720]
  exact core_arithmetic_eq_lem_14378 r φ ⟨_, N.matrix_mem_lem_52 ι⟩

theorem core_arithmetic_eq_lem_20178 (t φ : ℝ) (A : CoreArithmeticNs2202 N ι) :
    tensorPower r t (A.convexMeasureDef_2 r) ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 φ ι) = tensorPower r t (A.convexMeasureDef_2 r ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 (φ - t) ι)) := by
  rw [← core_arithmetic_mem_lem_768 (φ - t), ← CoreArithmeticNs2202.matrix_eq_lem_1096, core_arithmetic_exists_lem_186, core_arithmetic_exists_lem_186, CoreArithmeticNs2202.IsCoreArithmeticLePred444, CoreArithmeticNs2202.IsCoreArithmeticLePred444, IsCoreArithmeticEqPred10,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.core_arithmetic_eq_lem_16936 _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.IsCoreArithmeticMemPred30 (coreArithmeticDef_1892 N (φ - t) ι)).a q = A.a q ⊔ coreArithmeticDef_1892 N (φ - t) ι from rfl, core_arithmetic_eq_lem_7198,
    show φ - t - -t = φ by ring]

variable (h : N.ArtinGaloisNs2378)
include h

theorem core_arithmetic_eventually_lem_4 (S : ℕ → r.N.toCoreArithmeticNs170.Sub ι) (hS : ∀ n, S n ∈ coreArithmeticDef_2772 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ IsCoreArithmeticEqPred10 r (N.convexMeasureDef_204 n ι) = S n := by
  choose a ha e using hS
  have abs_le_lem_2412 : ∀ n, a n = a (n + 1) ⊔ N.convexMeasureDef_204 n ι := fun n => by
    have e' : IsCoreArithmeticEqPred10 r (a n) = IsCoreArithmeticEqPred10 r (a (n + 1) ⊔ N.convexMeasureDef_204 n ι) := by rw [matrix_eq_lem_2882, e, e, ← step]
    exact le_antisymm
      ((core_arithmetic_iff_lem_732 r (matrix_eq_lem_1252 h ((N.L ι).supClosed (ha _) (core_arithmetic_mem_lem_930 _)))).1 e'.le)
      ((core_arithmetic_iff_lem_732 r (matrix_eq_lem_1252 h (ha n))).1 e'.ge)
  have tow : MatrixLinearNs1514 (ArtinGaloisStruct12 N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (abs_le_lem_2412 q).ge,
    fun q => (core_arithmetic_eq_lem_24300 q).le.trans (le_sup_right.trans (abs_le_lem_2412 q).ge)⟩
  let A : CoreArithmeticNs2202 N ι := .matrixDef_342 tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← core_arithmetic_mem_lem_768, ← CoreArithmeticNs2202.matrix_eq_lem_1096, ← e]
  refine r.core_arithmetic_eq_lem_8302 (A.IsCoreArithmeticMemPred30 _).core_arithmetic_eq_lem_22624.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.convexMeasureDef_204 n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((core_arithmetic_eq_lem_24300 n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, abs_le_lem_2412 q, sup_assoc, sup_eq_right.2 (core_arithmetic_eq_lem_3852 (Nat.cast_le.2 hq))]

def submodule_mem_lem_6 : Closed2 where
  toConvexMeasureNs1682 := norm r h
  C ι _ := imC r ι
  prop_fld_1106 ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.coreArithmeticDef_2340 (fun _ => ⟨A, hA⟩) antitone_const, CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ _⟩
  bot_mem' ι _ := ⟨.IsWittSubspaceLePred2, CoreArithmeticNs2202.core_arithmetic_eq_lem_18834 r⟩
  matrix_mem_fld_2 t _ := core_arithmetic_mem_of_matrix_lem_32 r t
  convex_measure_prop_of_matrix_lem_4 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.IsMatrixIffPred12 B t, A.core_arithmetic_eq_of_matrix_lem_662 B r t⟩
  prop_fld_1370 S hS T hT := by
    classical
    rw [matrix_eq_lem_1318]
    exact (imC r _).supClosed (core_arithmetic_mem_of_matrix_lem_32 r _ hS) (core_arithmetic_mem_of_matrix_lem_32 r _ hT)
  tensorPower t _ _ := tensorPower r t
  submodule_lt_lem_10 t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.coreArithmeticDef_2340 _ (A.core_arithmetic_eq_lem_16936 (-t)), (CoreArithmeticNs2202.core_arithmetic_eq_lem_6942 r _ _).trans (core_arithmetic_exists_lem_186 r t A).symm⟩
  prop_fld_156 t ι _ S := by
    obtain ⟨A, rfl⟩ := (surjDef_2 r h ι).surjective S
    exact (core_arithmetic_eq_lem_14378 r t A).trans (core_arithmetic_eq_lem_7684 r h (-t) A rfl).symm
  polynomial_rings_le_lem_388 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (core_arithmetic_exists_lem_186 r t A).trans_le (r.mono (A.core_arithmetic_eq_lem_16936 _) A.core_arithmetic_eq_lem_22624.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, convex_measure_eq_lem_4136] at this
  core_arithmetic_eq_lem_20178 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (convex_measure_mem_lem_80 r φ)).trans ((core_arithmetic_eq_lem_20178 r t φ A).trans (congrArg (fun X => tensorPower r t (_ ⊔ X)) (convex_measure_mem_lem_80 r _).symm))
  prop_fld_1992 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.tensor_liouville_eq_lem_190 r (coreArithmeticDef_1892 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (convex_measure_mem_lem_80 r φ).symm)⟩
  card_eq_of_matrix_lem_10 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.core_arithmetic_eq_lem_12744 B r).trans (iSup_congr fun φ => ?_)
    rw [← convex_measure_mem_lem_80, ← r.N.matrix_linear_eq_lem_12718, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := core_arithmetic_eventually_lem_4 r h S hS fun n => (step n).trans (congrArg _ (convex_measure_mem_lem_80 r n))
    exact ⟨T, hT, fun n => (congrArg _ (convex_measure_mem_lem_80 r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← core_arithmetic_eq_lem_25196 r A (matrix_eq_lem_1252 h (core_arithmetic_mem_lem_930 _)), ← core_arithmetic_eq_lem_25196 r _ (matrix_eq_lem_1252 h hA), ← convex_measure_mem_lem_80, ← convex_measure_mem_lem_80]
    rfl

end PlacedTensorLiouville.CoreArithmeticNs786
