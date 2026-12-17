module
public import Proofs.Derivation.DerivationMvpolyIdealDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure AuxNs3328 (T : AuxNs3260 ρ) (t : ℕ) : Type 1 where
  aux_sym_3628 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (aux_sym_3628 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → aux_sym_3628 R →+ aux_sym_3628 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : aux_sym_3628 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : aux_sym_3628 R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], aux_sym_3628 R →+ T.aux_sym_3628 R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : aux_sym_3628 R),
    proj (map f P) = T.map f (proj P)
  aux_sym_2624 : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ aux_sym_3628 R
  alg_hom_fld_16 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (aux_sym_2624 (.ofMul u)) = aux_sym_2624 (.ofMul fun j => Units.map (f : R →* S) (u j))
  fld_2189 : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (aux_sym_2624 (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : aux_sym_3628 R), proj P = 0 ↔ ∃ u, aux_sym_2624 u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.aux_sym_3628 R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : aux_sym_3628 (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] AuxNs3328.group

def mvpolyDef_102 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (T : AuxNs3260 ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e →
    ∀ (ω : AuxNs3590 ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) →
      T.mvpolyAlgHomAevalDef_20 o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.AuxNs4382, ω.aux_decl_392 ∧ ω.aux_sym_223 ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.aux_sym_3628 L ≃+ G.AuxStruct13 L, ∀ P x, (e P).AuxNs346 x ↔ T.AuxNs346 P x

def AuxNs4122 : Prop := AuxNs5208 → AuxNs4261 → AuxNs5725 → mvpolyDef_102

def mvpolyAlgHomDef_29 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ T : AuxNs3260 ρ, (∀ j, T.AuxStruct170 j) → ∀ (t : ℕ) (X : AuxNs3328 T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : AuxNs3260 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.aux_sym_3628 R ≃+ T'.aux_sym_3628 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : AuxNs3590 ρ') (h : ω.g = r' + 1), AuxNs70 ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.aux_sym_3628 R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.aux_sym_6738 (0 : T'.aux_sym_3628 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.AuxStruct170 b) ∧ T'.mvpolyAlgHomAevalDef_20 o e fun a => ω.c (a.cast h.symm)

def AuxNs4895 : Prop := AuxNs5208 → mvpolyAlgHomDef_29

end AuxNs3019.AuxNs3294
