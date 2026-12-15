module

public import Proofs.CoreArithmetic.FieldMatrix8
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

structure CoreArithmeticNs3722 where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  IsDetNormEqPred : ℕ
  prop_fld_1298 : 2 ≤ P
  prop_fld_66 : 0 < w
  prop_fld_2116 : 1 ≤ r
  val_fld_2972 : 0 < IsDetNormEqPred

namespace CoreArithmeticNs3722

variable (S : CoreArithmeticNs3722)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def IsSubmoduleIffPred60 (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def cardSumZmodDef : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance h_step_hyp_34054 : NeZero S.P := ⟨by have := S.prop_fld_1298; omega⟩

instance h_step_hyp_16458 : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.prop_fld_66).ne'⟩

instance h_step_hyp_48610 (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance h_step_hyp_40038 (j : ℕ) : NeZero (S.IsSubmoduleIffPred60 j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.prop_fld_66) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance h_step_hyp_5750 : NeZero S.cardSumZmodDef := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance h_step_hyp_53604 : NeZero S.IsDetNormEqPred := ⟨S.val_fld_2972.ne'⟩

instance h_step_hyp_4316 (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end CoreArithmeticNs3722

variable {D : Type} [Fintype D] [DecidableEq D]

structure CoreArithmeticNs2822 (S : CoreArithmeticNs3722) (D : Type) [Fintype D] [DecidableEq D] where
  IsAbsLePred26 : towerBound → convexMeasureDef_696 D S.Ω
  V : towerBound → convexMeasureDef_696 D S.cardSumZmodDef
  A : towerBound → (j : Fin S.r) → convexMeasureDef_696 D (S.N (j + 1))
  U : towerBound → Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => (IsAbsLePred26 ω, V ω, A ω, U ω)

def zmodDef_106 (q : ℕ) {n : ℕ} (x : convexMeasureDef_696 D n) : convexMeasureDef_696 D q := fun c => (((x c).val : ℕ) : ZMod q)

def abelian_heights_ne_zero_lem_374 (P m : ℕ) {n : ℕ} (x : convexMeasureDef_696 D n) : convexMeasureDef_696 D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def TensorLiouvilleStruct26 (j : ℕ) : ℤ := (-1) ^ j

def IsCombinatoricsGraphIffPred (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace CoreArithmeticNs2822

variable {S : CoreArithmeticNs3722} (L : CoreArithmeticNs2822 S D)

def IsAbsEqZeroPred22 (j : ℕ) (ω : towerBound) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → towerBound → D → ℤ
  | 0 => fun ω c => ((L.IsAbsLePred26 ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - IsCombinatoricsGraphIffPred S.P j (L.IsAbsEqZeroPred22 j ω c) (T j ω c)) / S.P

def X (j : ℕ) : towerBound → convexMeasureDef_696 D (S.N j) := fun ω c => ((L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : towerBound → convexMeasureDef_696 D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : towerBound → convexMeasureDef_696 D S.P := fun ω c => ((L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : towerBound → convexMeasureDef_696 D (S.IsSubmoduleIffPred60 j) := fun ω c => ((L.IsAbsEqZeroPred22 j ω c / S.P + L.IsAbsEqZeroPred22 (j + 1) ω c : ℤ) : ZMod (S.IsSubmoduleIffPred60 j))

def tensor_liouville_le_lem_2 (k : ℕ) : towerBound → convexMeasureDef_696 D (S.P ^ k) := fun ω => zmodDef_106 (S.P ^ k) (L.IsAbsLePred26 ω)

end CoreArithmeticNs2822

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248
