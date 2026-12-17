import Proofs.NumberField.NumberFieldMatrixDetDefs2

namespace AuxNs4304

open SchemeGaloisNs CategoryTheory

variable {K : AuxStruct297} {A B : AuxNs4256 K}

def auxDef_915 (φ : AuxStruct92 B →+ AuxStruct92 A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def ringHomAlgHomDef_65 (P : aux_sym_3628 A (RingHom.id K)) : Prop := ∀ (B : AuxNs4256 K) (φ : AuxStruct92 B →+ AuxStruct92 A) (n : ℕ),
  auxDef_915 φ → dim B < dim A → n ≠ 0 → aux_sym_3628.map A (algebraMap K aux_sym_4014) rfl (n • P) ∉ φ.range

def auxDef_169 (A : AuxNs4256 K) : Prop := ∀ (B : AuxNs4256 K) (φ : AuxStruct92 B →+ AuxStruct92 A), auxDef_915 φ → dim B < dim A → dim B = 0

def numberFieldRingHomDef_5 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (P : aux_sym_3628 A (RingHom.id K)),
  (ringHomAlgHomDef_65 P → ringHomDef_20 P) ∧ (auxDef_169 A → ¬ IsOfFinAddOrder P → ringHomAlgHomDef_65 P)

def numberFieldRingHomAlgHomDef_8 : Prop := (∀ g ≠ 0, ∃ N, auxDef_5135 g N) ∧ ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K)
  (e : aux_sym_4014 →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (AuxNs1145 A (e.comp (algebraMap K aux_sym_4014)) (dim A) k N m)

end AuxNs4304
