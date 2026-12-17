module
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

structure AuxNs1686 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends AuxStruct6 L where
  aux_sym_9065 : ℝ
  m0 : ℕ
  fld_2853 : AuxNs263 toAuxStruct6 aux_sym_9065 m0
  aux_sym_545 : auxDef_5356
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, AuxNs413 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → aux_sym_4249.AuxNs4096.aux_sym_10109 (digits P)
  aux_sym_5458 : Set Nat.Primes
  fld_1709 : ∀ P ∈ aux_sym_5458, aux_sym_8606 L P
  ι : ∀ P : Nat.Primes, P ∈ aux_sym_5458 → 𝓞 L →+* aux_sym_7243 P
  ring_hom_zmod_fld : ∀ P : Nat.Primes, P ∈ aux_sym_5458 → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  fld_290 : ∀ (P : Nat.Primes) (hP : P ∈ aux_sym_5458) (n : ℕ) (a : 𝓞 L),
    (((ring_hom_zmod_fld P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = ring_hom_zmod_fld P hP n a
  fld_2554 : ∀ (P : Nat.Primes) (hP : P ∈ aux_sym_5458) (a : 𝓞 L), ι P hP a = (((ring_hom_zmod_fld P hP 1 a).val : ℕ) : aux_sym_7243 P)


namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def aux_sym_345 : aux_sym_9833.AuxNs1686 := ⟨w.A, w.deg, w.aux_sym_8186, w.exact, w.aux_sym_545, w.core, w.digits, w.sys⟩

open Classical in
def aux_sym_3555 (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.aux_sym_5458 then (w.ring_hom_zmod_fld P hP n).toAddMonoidHom else 0

open Classical in
def aux_sym_27 (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.aux_sym_5458 then w.auxDef_6224 ⟨⟨P, w.ι P hP⟩, w.fld_1709 P hP⟩ y else 0

def auxDef_7721 (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) : aux_sym_360 L := ⟨⟨P, w.ι P hP⟩, w.fld_1709 P hP⟩

abbrev algHomDef_175 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 w.D q) : aux_sym_1797 → 𝓞 L := fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)

abbrev auxDef_6287 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 w.D q) (t : aux_sym_1797 → 𝓞 L) : aux_sym_1797 → aux_sym_8728 w.D q :=
  fun o => auxDef_3892 (w.aux_decl_33 β) (X o) (t o)



def AuxStruct101 (ω : AuxNs26) : Prop := ↑ω.S ⊆ w.aux_sym_5458

def AuxNs4512 (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (V : aux_sym_1797 → 𝓞 L) : Prop :=
  AuxNs2909 E ∧ aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (V o)) ≤ τ

def AuxNs5963 (ω : AuxNs26) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : aux_sym_1797 → aux_sym_8728 w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.AuxNs6603 ε fun P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ E (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) →
    dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P n a E) ≤ e

structure AuxStruct96 (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (aux_sym_1797 → aux_sym_8728 w.D q) → w.W.M.F
  eqv : Eqv Y
  aux_sym_3123 : ∀ X, AuxNs2909 X → AuxNs3846 (Y X)
  fix : ∀ X, AuxNs2909 X → aux_sym_34 X (Y X)
  approx : ∀ X, AuxNs2909 X → w.aux_sym_49 (Y X) R B e
  names : ∀ X, AuxNs2909 X → w.AuxNs5963 ω n a β X (Y X) e τ ε

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
