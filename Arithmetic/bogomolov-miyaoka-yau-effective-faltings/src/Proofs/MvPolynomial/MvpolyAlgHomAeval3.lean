module
public import Proofs.MvPolynomial.MvpolyIdealLocalizationDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328
variable {T : AuxNs3260 ρ} {t : ℕ} (X : AuxNs3328 T t)

def algHomDef_80 : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.aux_sym_3628 R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.aux_sym_6738 (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def mvpolyAlgHomDef_32 : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : AuxNs3260 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.aux_sym_3628 R ≃+ T'.aux_sym_3628 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : AuxNs3590 ρ') (h : ω.g = r' + 1), AuxNs70 ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.aux_sym_3628 R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.aux_sym_6738 (0 : T'.aux_sym_3628 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.AuxStruct170 b) ∧ T'.mvpolyAlgHomAevalDef_20 o e fun a => ω.c (a.cast h.symm)

end AuxNs3328
end AuxNs3019.AuxNs3294
