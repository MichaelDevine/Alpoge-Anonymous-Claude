import Proofs.CoreArithmetic.CoreArithmeticNs2522Isomorphic

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 AlgebraicGeometry CategoryTheory NumberField Height

structure WittSubspaceNs1084 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def WittSubspaceNs1084.SchemesCurvesNs414 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : WittSubspaceNs1084 X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def IsLogHeightExistsPred10 (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def SchemesCurvesNs802 (H : ℕ) {K : AlgClosureLoc10} (p : K → Prop) (A : SchemesCurvesNs602 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : WittSubspaceNs1084 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A).artinGaloisDef_16 (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → AlgebraicNumbers, (∃ P : CoreArithmeticNs1034 A, c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : AlgebraicNumbers) * ∏ j, y (μ j) = 0

def IsDiscrFinrankComputableExistsPred16 (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) →
      SchemesCurvesNs802 (H n) (IsLogHeightExistsPred10 (H n) (R n)) A

def IsSchemesCurvesIffPred28 : Prop := ∀ (K : AlgClosureLoc10) (A B : SchemesCurvesNs602 K) (ι : Type) (c : WittSubspaceNs1084 A.X ι) (c' : WittSubspaceNs1084 B.X ι) (o : ι → AlgebraicNumbers),
  (∀ y : ι → AlgebraicNumbers, (∃ P : CoreArithmeticNs1034 A, c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔ ∃ Q : CoreArithmeticNs1034 B, c'.SchemesCurvesNs414 Q.artinGaloisDef_16 y) →
    c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A).artinGaloisDef_16 o → c'.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 B).artinGaloisDef_16 o → Isomorphic A B

def IsSchemesCurvesEqPred102 : Prop :=
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, IsDiscrFinrankComputableExistsPred16 fun _ => b) ∧ (WittSubspaceNs424.IsComputableExistsPred134 → IsDiscrFinrankComputableExistsPred16 id) ∧ IsSchemesCurvesIffPred28

end CoreArithmeticNs2522
