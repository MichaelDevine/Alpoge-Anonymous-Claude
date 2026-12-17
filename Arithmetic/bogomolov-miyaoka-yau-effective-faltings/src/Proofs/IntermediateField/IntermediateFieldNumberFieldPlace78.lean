import Proofs.NumberField.NumberFieldMvpolyFinrank87
import Proofs.NumberField.NumberFieldPlaceDerivation5

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294
  AuxNs3019.AuxNs4389 aux_sym_5167.V.aux_sym_7037

namespace AuxNs6036.AuxNs6103
variable {K : aux_decl_563} {A : AuxNs6036 K} {r : ℕ} (c : A.AuxNs6103 (r + 1))

def AuxNs3915 (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ aux_sym_6190 g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ AuxNs70 ρ ∧
      (∀ i, AuxNs302 g θ (ρ i)) ∧ (∀ j l, ∃ q, aux_sym_388 g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.mvpolyAlgHomAevalDef_36 Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.AuxNs5668 P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def mvpolyFinsetDef_13 (a : ℕ) (H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra aux_sym_335 L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent aux_sym_335 (fun t : T => b t) ∧
    (∀ l, aux_sym_9536 a (fun t : T => b t) (b l)) ∧ ∀ P y, c.AuxNs5668 P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) aux_sym_335) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end AuxNs6036.AuxNs6103

def numberFieldMvpolyFinrankDef_71 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : aux_decl_563) [NumberField K] (θ : K) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)), c.AuxNs3915 g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F : aux_decl_563) [NumberField F], K ≤ F → ∀ (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (x : Fin (r + 1) → aux_sym_335) (n : ℕ)
      (z : Fin (r + 1) → F), c.AuxNs5668 P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.AuxNs5668 (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)))
        (Q : A.AuxStruct13 (algebraMap K aux_sym_335)) (F' : aux_decl_563) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.mvpolyFinsetDef_13 (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.AuxNs5668 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.AuxNs5668 (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def intermediateFieldNumberFieldPlaceDef_4 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : aux_decl_563) [NumberField K] (θ : K) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)), c.AuxNs3915 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, AuxNs302 g θ (σ i)) → ∀ (F : aux_decl_563) [NumberField F] (h : K ≤ F) (P : A.AuxStruct13 (algebraMap K aux_sym_335))
      (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), sumDef_4 e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def intermediateFieldNumberFieldMvpolyDef_9 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : aux_decl_563) [NumberField K] (θ : K) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)), c.AuxNs3915 g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → AuxNs302 g θ s →
    (∃ P y, c.AuxNs5668 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.AuxNs5668 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.AuxNs5668 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), AuxNs302 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.AuxNs5668 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : aux_decl_563) [NumberField F] (h : K ≤ F)
      (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.AuxNs5668 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ sumDef_48 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def intermediateFieldNumberFieldMvpolyDef_11 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : aux_decl_563) [NumberField K] (θ : K) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)), c.AuxNs3915 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, AuxNs302 g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.AuxNs5668 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), AuxNs302 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.AuxNs5668 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : aux_decl_563) [NumberField F] (h : K ≤ F)
      (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.AuxNs5668 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyDef_18 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.AuxNs3915 g θ ∧ ∀ i, AuxNs302 g θ (σ i)

end AuxNs4536
