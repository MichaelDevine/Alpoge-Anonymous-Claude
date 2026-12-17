module

public import Proofs.NumberField.NumberFieldMatrixFinrank49
public import Proofs.Measure.MeasureZmodFilter

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

structure AuxNs6424 where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  aux_sym_3030 : ℕ
  fld_1652 : 2 ≤ P
  aux_sym_717 : 0 < w
  fld_2639 : 1 ≤ r
  fld_1331 : 0 < aux_sym_3030

namespace AuxNs6424

variable (S : AuxNs6424)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def aux_sym_11007 (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def aux_sym_2654 : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance h_step_30011 : NeZero S.P := ⟨by have := S.fld_1652; omega⟩

instance h_step_14498 : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.aux_sym_717).ne'⟩

instance h_step_43016 (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance h_step_35328 (j : ℕ) : NeZero (S.aux_sym_11007 j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.aux_sym_717) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance h_step_5040 : NeZero S.aux_sym_2654 := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance h_step_47449 : NeZero S.aux_sym_3030 := ⟨S.fld_1331.ne'⟩

instance h_step_3794 (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end AuxNs6424

variable {D : Type} [Fintype D] [DecidableEq D]

structure AuxNs4832 (S : AuxNs6424) (D : Type) [Fintype D] [DecidableEq D] where
  aux_sym_1535 : aux_sym_1797 → aux_sym_8728 D S.Ω
  V : aux_sym_1797 → aux_sym_8728 D S.aux_sym_2654
  A : aux_sym_1797 → (j : Fin S.r) → aux_sym_8728 D (S.N (j + 1))
  U : aux_sym_1797 → Fin S.r → aux_sym_8728 D S.aux_sym_3030
  aux_sym_4795 : AuxNs2909 fun ω => (aux_sym_1535 ω, V ω, A ω, U ω)

def zmodDef_91 (q : ℕ) {n : ℕ} (x : aux_sym_8728 D n) : aux_sym_8728 D q := fun c => (((x c).val : ℕ) : ZMod q)

def aux_decl_1007 (P m : ℕ) {n : ℕ} (x : aux_sym_8728 D n) : aux_sym_8728 D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def aux_sym_6061 (j : ℕ) : ℤ := (-1) ^ j

def aux_sym_102 (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace AuxNs4832

variable {S : AuxNs6424} (L : AuxNs4832 S D)

def aux_sym_7132 (j : ℕ) (ω : aux_sym_1797) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → aux_sym_1797 → D → ℤ
  | 0 => fun ω c => ((L.aux_sym_1535 ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - aux_sym_102 S.P j (L.aux_sym_7132 j ω c) (T j ω c)) / S.P

def X (j : ℕ) : aux_sym_1797 → aux_sym_8728 D (S.N j) := fun ω c => ((L.aux_sym_7132 j ω c + aux_sym_6061 j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : aux_sym_1797 → aux_sym_8728 D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : aux_sym_1797 → aux_sym_8728 D S.P := fun ω c => ((L.aux_sym_7132 j ω c + aux_sym_6061 j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : aux_sym_1797 → aux_sym_8728 D (S.aux_sym_11007 j) := fun ω c => ((L.aux_sym_7132 j ω c / S.P + L.aux_sym_7132 (j + 1) ω c : ℤ) : ZMod (S.aux_sym_11007 j))

def aux_sym_81 (k : ℕ) : aux_sym_1797 → aux_sym_8728 D (S.P ^ k) := fun ω => zmodDef_91 (S.P ^ k) (L.aux_sym_1535 ω)

end AuxNs4832

end aux_sym_10207.aux_sym_141.AuxNs5544
