module
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def aux_decl_305 {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2

def row {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) : Matrix Unit D R :=
  fun _ c => f (b c)

def matrixDef_116 {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

def matrixAlgHomDef_6 {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* aux_sym_7243 P

def Pair.aux_decl_50 (p : Pair O) : Ideal O := RingHom.ker p.ι

theorem ring_hom_mem_lem_6 {P : Nat.Primes} (ι : O →+* aux_sym_7243 P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

def aux_sym_8606 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

def aux_sym_504 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

abbrev aux_sym_8728 (D : Type) (q : ℕ) : Type := D → ZMod q

def aux_sym_1850 (b : Module.Basis D ℤ O) {q : ℕ} (x : aux_sym_8728 D q) : O := ∑ c, ((x c).val : ℤ) • b c

def matrixDef_145 (A : aux_sym_279) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (aux_sym_7243 P)) (S : A.M.Sub κ),
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map t)

end aux_sym_9833.Field
