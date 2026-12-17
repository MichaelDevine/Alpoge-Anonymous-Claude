import Proofs.General.AuxDefs4
import Proofs.MvPolynomial.MvpolyRingHomComplex10

noncomputable section

open MvPolynomial aux_sym_4033 Matrix

namespace aux_sym_7646.B

section Defs
variable {N n r m p : ℕ} {k E L J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]

def AuxNs744 (G : J → aux_sym_123 N E) (x : Fin N → L) : Prop :=
  aux_sym_7508 (gen G) (algebraMap E L) x ∧ IntermediateField.adjoin E {w | ∃ i j, w = x i / x j} = ⊤

def derivationMatrixDetDef_7 {A T I : Type} [CommRing A] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → aux_sym_123 N A) (x : I → Fin N → L)
    (D : T ⊕ I × Fin n → Derivation k L L) (M : ℕ) (g : L) (O : ValuationSubring L) : Prop :=
  ∀ (l : I → Fin N) (S : I → Fin n → Fin N) (ι : I → Fin (N - (n + 1)) → J) (κ : I → Fin (N - (n + 1)) → Fin N),
    (∀ i, (∀ j, j ∈ Set.range (κ i) ↔ j ≠ l i ∧ j ∉ Set.range (S i)) ∧ x i (l i) ≠ 0 ∧ (∀ j, x i j / x i (l i) ∈ O) ∧
      O.valuation (eval₂ φ ((x i (l i))⁻¹ • x i) (aux_sym_14 G (ι i) (κ i))) = 1) → O.valuation g ≤ O.valuation
        (Matrix.of fun u v : I × Fin n => D (.inr u) (x v.1 (S v.1 v.2) / x v.1 (l v.1))).det ^ M

structure AuxNs2025 (κ : ℕ) (τ : Fin p → E) (y : Fin m → E) (η : Fin r × Fin n → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  basis : IsTranscendenceBasis E η
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) η v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, AuxNs315 D (ω * algebraMap E L (aux_sym_62 y i) ^ κ)

structure aux_decl_277 (d : ℕ) (G : J → aux_sym_123 N E) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation k L L)
    (ω : L) : Prop where
  aux_sym_425 : auxDef_2101 n d 0 0 G
  on : ∀ i, aux_sym_7508 (gen G) (algebraMap E L) (x i)
  aux_sym_7739 : ∀ u i j, u.1 ≠ i → D (.inr u) (x i j) = 0
  int : ∀ O, Over E O → derivationMatrixDetDef_7 (algebraMap E L) G x D 1 ω O

structure IntermediateFieldDerivationMatrixStruct2 {σ : AuxNs38} (G' : J' → aux_sym_123 σ.N' E) (P : AuxNs4935 σ E) (x : Fin σ.r → Fin σ.N → L)
    (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) : Prop where
  aux_sym_425 : auxDef_2101 (σ.r * σ.n) σ.d' 0 0 G'
  aux_sym_7162 : AuxNs4317 G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, aux_sym_7508 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, P.h β ≠ 0 → aeval z (P.h β) ≠ 0 ∧ (∀ i, P.aux_sym_283 (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.aux_sym_283 (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω

end Defs

def intermediateFieldDerivationRingHomDef_7 : Prop := ∀ (N n d q M : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → aux_sym_123 N A) (t : T → L)
  (η : I × Fin n → L) (y : Fin q → L) (x : I → Fin N → L) (D : T ⊕ I × Fin n → Derivation k L L) (g : L),
  (∀ j, (G j).IsHomogeneous d) → (∀ i, aux_sym_7508 (gen G) φ (x i)) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ {w | ∃ i j j', w = x i j / x i j'}) = ⊤ → aux_sym_9017.AuxStruct153 (Sum.elim t η) D →
  aux_sym_9017.AuxStruct77 D M (fun _ => 1) g → ∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → derivationMatrixDetDef_7 φ G x D M g O

def auxDef_13539 (Q : ∀ (N _n _d p : ℕ) (E J H : Type) [Field E] [Algebra aux_sym_4014 E] [Fintype J] (_ : Fin p → E)
    (_ : Fin p → Derivation aux_sym_4014 E E) (_ : Option H → J → aux_sym_123 N E), Prop) : Prop :=
  ∀ (N n d p : ℕ) (E R J H : Type) [Field E] [Algebra aux_sym_4014 E] [Field R] [Algebra E R] [Fintype J] [Fintype H]
    (τ : Fin p → E) (δ : Fin p → Derivation aux_sym_4014 E E) (G : Option H → J → aux_sym_123 N E) (x : Option H → Fin N → R), AuxNs311 τ δ →
    Algebra.trdeg E R = n → aux_sym_9017.AuxNs360 E R → GT.auxDef_13048 E R → algHomDef_218 E R →
    (∀ h, auxDef_2101 n d 0 0 (G h) ∧ AuxNs744 (G h) (x h)) → Q N n d p E J H τ δ G

def derivationAlgHomSubalgebraDef : Prop := auxDef_13539 fun N n d p E _ H _ _ _ τ δ G => ∀ (m κ : ℕ) (y : Fin m → E) (A : Subalgebra aux_sym_4014 E),
  AuxNs5473 τ δ y A → (∀ j α, (G none j).coeff α ∈ A) → ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra aux_sym_4014 L)
    (_ : Algebra E L) (_ : IsScalarTower aux_sym_4014 E L) (η : Fin r × Fin n → L) (D : Fin p ⊕ Fin r × Fin n → Derivation aux_sym_4014 L L)
    (ω : L) (x : Option H → Fin r → Fin N → L), AuxNs2025 κ τ y η D ω ∧ (∀ h, aux_decl_277 d (G h) (x h) D ω) ∧
      ∀ O : ValuationSubring L, Over aux_sym_4014 O → (∀ i, algebraMap E L (y i) ∈ O) → derivationMatrixDetDef_7 (algebraMap E L) (G none) (x none) D 1 ω O

def derivationSubalgebraComplexDef_3 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (n r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : Subalgebra k E)
    (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (n r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E) (y : Fin m → E)
    (A : Subalgebra k E) η D ω, AuxNs311 τ δ → AuxNs5473 τ δ y A → AuxNs2025 κ τ y η D ω → Q k E L J n r m p κ τ y A D ω

def auxDef_12908 : Prop := derivationSubalgebraComplexDef_3 fun _ E L J _ _ _ _ _ _ _ n r _ _ _ _ _ _ D ω => ∀ (N d : ℕ) (H : Type) [Fintype H]
  (G : H → J → aux_sym_123 N E) (x : H → Fin r → Fin N → L), (∀ h, aux_decl_277 d (G h) (x h) D ω) →
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → aux_sym_123 N' E) (P : H → AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), ∀ h, IntermediateFieldDerivationMatrixStruct2 G' (P h) (x h) D ω z

def ringHomAlgHomSubalgebraDef_2 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : AuxNs38) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → aux_sym_123 σ.N A) (_ : J' → aux_sym_123 σ.N' A) (_ _ : AuxNs4935 σ A) (_ : Prop), Prop) : Prop :=
  derivationSubalgebraComplexDef_3 fun k E L J _ _ _ _ _ _ _ n r m p κ τ y A₀ D ω => ∀ (N d N' d' q e q' : ℕ) (l : _) (S : _) (G : J → aux_sym_123 N E)
    (x x₂ : Fin r → Fin N → L) (G' : Fin q' → aux_sym_123 N' E) (P P₂ : AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ E) (z : Fin N' → L),
    aux_decl_277 d G x D ω → IntermediateFieldDerivationMatrixStruct2 G' P x D ω z → IntermediateFieldDerivationMatrixStruct2 G' P₂ x₂ D ω z → ∃ T : Set E, T.Finite ∧
      ∀ (A : Subalgebra k E) (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → aux_sym_123 N A) (aux_sym_3778 : Fin q' → aux_sym_123 N' A)
        (P₁ P₃ : AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) →
        (∀ i, (y₁ i : E) = y i) → aux_sym_10091 (A.val : A →+* E) G₁ = G → aux_sym_10091 (A.val : A →+* E) aux_sym_3778 = G' →
        P₁.aux_sym_10091 (A.val : A →+* E) = P → P₃.aux_sym_10091 (A.val : A →+* E) = P₂ → Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ aux_sym_3778 P₁ P₃
          ((∃ G₀ : J → aux_sym_123 N A₀, aux_sym_10091 (A₀.val : A₀ →+* E) G₀ = G ∧ auxDef_2101 n d 0 0 G₀) ∧ ∀ O : ValuationSubring L, Over k O →
            (∀ i, algebraMap E L (y i) ∈ O) → derivationMatrixDetDef_7 (algebraMap E L) G x D 1 ω O)

def auxDef_10511 : Prop := ringHomAlgHomSubalgebraDef_2 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P P₂ _ =>
  auxDef_2101 (σ.r * σ.n) σ.d' 0 0 G' ∧ AuxStruct46 G G' P ∧ auxDef_5676 G' P P₂

def auxDef_10515 : Prop := ringHomAlgHomSubalgebraDef_2 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P _ _ => ringHomAlgHomComplexDef_9 k G' P

def auxDef_11024 : Prop := ringHomAlgHomSubalgebraDef_2 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P _ _ => ringHomComplexNormDef_4 k κ τ y G' P

def AuxNs188 : Prop := ∀ (k L ι κ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite ι] [Finite κ] (y : ι → L)
  (f : L) (g : κ → L), (∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) →
  ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
    (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
      ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖

def auxDef_2917 : Prop := ringHomAlgHomSubalgebraDef_2 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P _ h => h → complexNormDef_36 k y G G' P

end aux_sym_7646.B
