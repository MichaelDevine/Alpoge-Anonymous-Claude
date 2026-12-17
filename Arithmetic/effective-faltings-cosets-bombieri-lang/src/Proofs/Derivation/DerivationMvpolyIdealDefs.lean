module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure AuxNs3260 (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  aux_sym_3628 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (aux_sym_3628 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → aux_sym_3628 R →+ aux_sym_3628 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : aux_sym_3628 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : aux_sym_3628 R), map f' (map f P) = map (f'.comp f) P
  AuxStruct170 : Fin (r + 1) → Prop
  aux_sym_6738 : ∀ {R : Type} [CommRing R] [Algebra k R], aux_sym_3628 R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  aux_sym_4737 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : aux_sym_3628 R} {j x}, aux_sym_6738 P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  aux_sym_4741 : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : aux_sym_3628 R} {j x}, aux_sym_6738 P j x → AuxStruct170 j
  aux_sym_4273 : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, AuxStruct170 j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : aux_sym_3628 R, aux_sym_6738 P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : aux_sym_3628 R} {j x}, aux_sym_6738 P j x → aux_sym_6738 Q j x → P = Q
  fld_2793 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : aux_sym_3628 R} {i j x y}, aux_sym_6738 P j x → aux_sym_6738 P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : aux_sym_3628 R} {i j x} {u : R}, AuxStruct170 i → aux_sym_6738 P j x → u * x i = 1 →
    aux_sym_6738 P i (u • x)
  aux_sym_8828 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : aux_sym_3628 R} {j x},
    aux_sym_6738 P j x → aux_sym_6738 (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : aux_sym_3628 L), ∃ j x, aux_sym_6738 P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : aux_sym_3628 R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, aux_sym_6738 (map f P) j y) ↔ I.map f = ⊤

attribute [instance] AuxNs3260.group

namespace AuxNs3260
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)

def mvpolyAlgHomAevalDef_20 (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.aux_sym_3628 (DualNumber R)),
    T.aux_sym_6738 P b (fun l => inl (x l) + inr (y l)) → T.aux_sym_6738 Q b (fun l => inl (x l)) →
    T.aux_sym_6738 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def algHomDef_210 (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.aux_sym_3628 (DualNumber R)),
    T.aux_sym_6738 P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.aux_sym_6738 Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.aux_sym_6738 (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def AuxNs346 {L : Type} [Field L] [Algebra k L] (P : T.aux_sym_3628 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.aux_sym_6738 P j ((x j)⁻¹ • x)
end AuxNs3260

def AuxNs5208 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : AuxNs3260 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e → T.algHomDef_210 o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.mvpolyAlgHomAevalDef_20 o e c

def AuxNs4261 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : AuxNs3260 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e → T.algHomDef_210 o e → T.mvpolyAlgHomAevalDef_20 o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.AuxStruct170 b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def AuxNs5725 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : AuxNs3260 ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.aux_sym_3628 L) x y, T.AuxNs346 P x → T.AuxNs346 Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.AuxNs346 (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def AuxNs426 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ T : AuxNs3260 ρ, (∀ j, T.AuxStruct170 j) → ∃ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 ∧ ω.aux_sym_223 ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.aux_sym_3628 L ≃+ G.AuxStruct13 L, ∀ P x, (e P).AuxNs346 x ↔ T.AuxNs346 P x

def AuxNs2311 : Prop := AuxNs5208 → AuxNs4261 → AuxNs5725 → AuxNs426

end AuxNs3019.AuxNs3294
