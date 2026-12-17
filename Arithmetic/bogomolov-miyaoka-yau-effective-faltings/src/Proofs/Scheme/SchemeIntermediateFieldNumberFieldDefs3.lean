import Proofs.IntermediateField.IntermediateFieldDerivationPoly23
import Proofs.NumberField.NumberFieldFinrankDefs2
import Proofs.General.AuxLemmas695

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry AuxNs2369
open scoped Classical Polynomial.Bivariate

structure AuxNs4790 (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] AuxNs4790.integral AuxNs4790.proper

namespace AuxNs4790
variable {F : Type} [Field F] (M : AuxNs4790 F)

def AuxStruct4 (y : M.X) : Subring F := (aux_sym_5398 y).map M.ι

def AuxStruct170 (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' aux_decl_58 U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.AuxStruct4 y

end AuxNs4790

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure AuxStruct22 {Q : Fin m → aux_sym_360 K L} {d : Derivation K L L} {k : ℕ} (A : AuxStruct20 Q d k) : Type 1 where
  X : AuxNs4790 L
  T : AuxNs4790 K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  aux_sym_7565 : ∀ j ∈ A.J, T.AuxStruct170 (V j) (aux_sym_172 A.ρ j) ∧ (∀ b, X.AuxStruct170 (U j b) ((A.Δ j).ring (aux_sym_172 A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  aux_sym_2433 : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).aux_sym_10633 b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.AuxStruct170 O (c.ring (aux_sym_172 A.ρ j))

def AuxStruct22.AuxNs6 {Q : Fin m → aux_sym_360 K L} {d : Derivation K L L} {k : ℕ} {A : AuxStruct20 Q d k} (S : AuxStruct22 A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : AuxStruct121 K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).aux_sym_10633 b, ∀ y,
  c.ring (aux_sym_172 A.ρ j) ≤ S.X.AuxStruct4 y → subringDef_37 (S.X.AuxStruct4 y) (l * S.X.ι (g y) / w c)

structure aux_sym_2892 (Δ : aux_sym_2482 K L m) (R : Subring K) (Q : Fin m → aux_sym_360 K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = aux_sym_2147 (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.aux_decl_124 Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure AuxNs86 (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [aux_sym_9646 : Field L]
  [algebra : Algebra K L]
  [fn : aux_sym_6047 K L]
  Q : Fin m → aux_sym_360 K L
  d : Derivation K L L
  ne : d ≠ 0
  A : AuxStruct20 Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] AuxStruct22.proper AuxNs86.small AuxNs86.closed AuxNs86.zero AuxNs86.aux_sym_9646 AuxNs86.algebra AuxNs86.fn

def AuxNs86.AuxNs346 (σ : AuxNs86 m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (aux_sym_2892 (σ.A.Δ σ.j) (aux_sym_172 σ.A.ρ σ.j) σ.Q E P)

structure AuxNs6188 (N : ℕ) (P : Fin m → aux_sym_360 K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : aux_sym_360 K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def derivationDef_106 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → aux_sym_360 K L} {d : Derivation K L L}
    {k : ℕ} {A : AuxStruct20 Q d k}, AuxStruct22 A → Prop) : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L)
  (d : Derivation K L L) (k : ℕ) (A : AuxStruct20 Q d k) (S : AuxStruct22 A), d ≠ 0 → 0 < k → P S

def AuxNs256 : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : AuxNs4790 F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.AuxStruct170 (U j) (aux_sym_172 ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.AuxStruct4 y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → aux_sym_172 ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : AuxNs4790 F,
  (∀ U A, M.AuxStruct170 U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.AuxStruct170 O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : AuxNs4790 F'), (∀ y, ∃ U A, M.AuxStruct170 U A ∧ A.map i ≤ M'.AuxStruct4 y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def derivationDef_84 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) (d : Derivation K L L) (k : ℕ)
  (A : AuxStruct20 Q d k), Nonempty (AuxStruct22 A)

def auxDef_7424 : Prop := derivationDef_106 fun S => GeometricallyConnected S.π

def auxDef_6737 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) (R : Subring K) (c : AuxStruct121 K L m),
  c.aux_sym_8606 R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), IsDualising2 δ ∧ auxDef_4549 δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    subringDef_37 (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.aux_decl_124 Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def auxDef_7648 : Prop := derivationDef_106 fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 S.π U (e • θ) ∧ ∀ z ∈ U, AuxNs5534 z (e / c z)) ∧
    S.AuxNs6 l c fun c => d c.φ / c.val (derivative c.G)

def schemeIdealDef_2 : Prop := derivationDef_106 fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, AuxNs5534 w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.AuxNs6 1 f (fun c => c.aux_decl_124 Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ AuxNs5534 y (f y)

def auxDef_5122 : Prop := derivationDef_106 fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.AuxNs6 l g (fun c => c.aux_decl_95 Q d) →
  schemeDef_130 S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), aux_decl_163 g s r k

def schemeDef_258 : Prop := derivationDef_106 fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : AuxNs2369 E) (P : Set (ValuationSubring C.field)) f, aux_sym_2892 (A.Δ j) (aux_sym_172 A.ρ j) Q E P →
  S.AuxNs6 1 f (fun c => c.aux_decl_124 Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ AuxNs5534 (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = aux_sym_5398 p

def aux_sym_6449 : Prop := ∀ g m : ℕ, ∃ N, auxDef_5598 fun K L _ _ _ => ∀ P : Fin m → aux_sym_360 K L, aux_sym_2928 K L = g → Function.Injective P →
  ∃ x y G a b, AuxNs6188 N P x y G a b

def AuxNs3918 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) d k (Δ : aux_sym_2482 K L m) (R : Subring K),
  d ≠ 0 → Δ.aux_sym_8606 R Q d k → (∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.aux_decl_873 ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.aux_decl_873 R) → ∀ V, aux_decl_481 W Δ.f = {V} → Nonempty (aux_sym_2892 Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ AuxNs364.aux_decl_367 ⟨V, P⟩ Δ.f = aux_decl_367 W Δ.f (aux_sym_4787 W (Q j))}))

def AuxNs428 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [aux_sym_6047 k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → aux_sym_2928 k M ≤ aux_sym_2928 K L ∧
    ∃ (V : AuxNs5 L W) (e : ResidueField W ≃+* k) (e' : V.auxDef_206 ≃+* M), aux_decl_481 W x = {V} ∧ y ∈ V.V ∧ e' (V.aux_sym_27 x) = x' ∧
      e' (V.aux_sym_27 y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def AuxNs4317 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → AuxNs86 m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [aux_sym_6047 (AlgebraicClosure ℚ) M] (P : Fin m → aux_sym_360 (AlgebraicClosure ℚ) M),
  aux_sym_2928 (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).AuxNs346 (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def AuxNs2800 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.aux_sym_327 = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : aux_sym_6047 (AlgebraicClosure ℚ) M)
  (y : Fin m → aux_sym_360 (AlgebraicClosure ℚ) M), aux_sym_2928 (AlgebraicClosure ℚ) M = P.C.aux_sym_2928 ∧ Function.Injective y ∧
  ∀ σ : AuxNs86 m, σ.AuxNs346 (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.AuxStruct11 E m),
      σ.AuxNs346 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = aux_sym_5398 (τ.y j).aux_decl_415}

end aux_sym_5167.AuxNs99
