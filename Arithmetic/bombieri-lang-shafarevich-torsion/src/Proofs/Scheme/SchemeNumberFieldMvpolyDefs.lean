import Proofs.NumberField.NumberFieldFinrankComputable

namespace AuxNs4304

open SchemeGaloisNs AlgebraicGeometry CategoryTheory NumberField Height

structure AuxNs6103 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  aux_sym_6992 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def AuxNs6103.AuxNs2941 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : AuxNs6103 X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def numberFieldListDef (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def AuxNs5695 (H : ℕ) {K : AuxStruct297} (p : K → Prop) (A : AuxNs4256 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : AuxNs6103 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.AuxNs2941 (0 : AuxStruct92 A).aux_decl_92 (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → aux_sym_4014, (∃ P : AuxStruct92 A, c.AuxNs2941 P.aux_decl_92 y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : aux_sym_4014) * ∏ j, y (μ j) = 0

def numberFieldFinrankComputableDef_7 (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) →
      AuxNs5695 (H n) (numberFieldListDef (H n) (R n)) A

def auxDef_9783 : Prop := ∀ (K : AuxStruct297) (A B : AuxNs4256 K) (ι : Type) (c : AuxNs6103 A.X ι) (c' : AuxNs6103 B.X ι) (o : ι → aux_sym_4014),
  (∀ y : ι → aux_sym_4014, (∃ P : AuxStruct92 A, c.AuxNs2941 P.aux_decl_92 y) ↔ ∃ Q : AuxStruct92 B, c'.AuxNs2941 Q.aux_decl_92 y) →
    c.AuxNs2941 (0 : AuxStruct92 A).aux_decl_92 o → c'.AuxNs2941 (0 : AuxStruct92 B).aux_decl_92 o → AuxNs6453 A B

def auxDef_3684 : Prop :=
  (AuxNs2565.AuxNs417 → ∀ b, numberFieldFinrankComputableDef_7 fun _ => b) ∧ (AuxNs2565.computableDef_110 → numberFieldFinrankComputableDef_7 id) ∧ auxDef_9783

end AuxNs4304
