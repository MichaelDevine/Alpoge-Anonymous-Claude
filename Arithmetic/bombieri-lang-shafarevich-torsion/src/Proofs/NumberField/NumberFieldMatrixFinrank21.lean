import Proofs.Scheme.SchemeIntermediateFieldNumberField3

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : aux_decl_563} {g h m : ℕ}

namespace AuxNs6036

variable {A : AuxNs6036 K}

abbrev aux_sym_309 (A : AuxNs6036 K) : Type := A.AuxStruct13 (RingHom.id K)

def AuxNs6103.auxDef_6741 (c : A.AuxNs6103 m) (P : A.aux_sym_309) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * aux_sym_42 P.left _ (c.ratio j i)

noncomputable def AuxNs6103.aux_decl_136 [NumberField K] (c : A.AuxNs6103 m) (P : A.aux_sym_309) : ℝ :=
  sInf {t | ∃ y, c.auxDef_6741 P y ∧ t = logHeight y / finrank ℚ K}

def AuxNs6103.numberFieldTendstoNhdsDef [NumberField K] (c : A.AuxNs6103 m) (P : A.aux_sym_309) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.aux_decl_136 (P ^ j) + c.aux_decl_136 (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.aux_sym_309) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def auxDef_164 (P : A.aux_sym_309) : Set A.aux_sym_309 := .range fun j : ℤ => P ^ j

def aux_sym_3863 (P : A.aux_sym_309) : Set A.aux_sym_309 := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end AuxNs6036

open AuxNs6036

def matrixComplexDef_152 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : AuxNs1421 h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ

def auxDef_14159 (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K}, A.aux_sym_309 → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) m (X : A.AuxNs6103 m) (P : A.aux_sym_309) (q : ℝ),
    X.numberFieldTendstoNhdsDef P q → p P q (c A.aux_decl_432 (finrank ℚ K))

def auxDef_5716 (c : ℕ → ℕ → ℕ) : Prop := auxDef_14159 c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def idealLogFinsetDef_3 (c : ℕ → ℕ → ℕ) : Prop := auxDef_14159 c fun {_ _ A} P q C => A.aux_decl_432 ≠ 0 → IsDense (aux_sym_3863 P) →
  ∃ S : Finset _, (∀ w ∉ S, A.AuxNs6688 w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def logDef_93 (c : ℕ → ℕ → ℕ) : Prop := auxDef_14159 c fun {K _ A} P q C => A.aux_decl_432 ≠ 0 → IsDense (aux_sym_3863 P) →
  ∀ σ Λ, A.ringHomComplexDerivDef σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : AuxNs1421 (8 * A.aux_decl_432), AuxNs6634 Λ Ω ∧ numberFieldFinrankRingHomDef_10 Ω C H) ∧ ∀ Ω, AuxNs295 Λ Ω 1 → numberFieldFinrankRingHomDef_10 Ω C H

def auxDef_8407 (c : ℕ → ℕ → ℕ) : Prop := auxDef_14159 c fun {_ _ A} P q C => A.aux_decl_432 ≠ 0 →
  IsDense (auxDef_164 P) → ∀ σ Λ, A.ringHomComplexDerivDef σ Λ →
    ∃ h ≤ 8 * A.aux_decl_432, ∃ (Ω : AuxNs1421 h) (k : ℕ), 0 < k ∧ k ≤ C ∧ matrixComplexDef_152 Λ Ω k ∧ numberFieldFinrankRingHomDef_10 Ω C (C * q)

def AuxNs1812 : Prop := (∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), (∃ m, Nonempty (A.AuxNs6103 m)) ∧
  ∀ P : A.aux_sym_309, auxDef_164 P ⊆ aux_sym_3863 P ∧ ∀ m (X : A.AuxNs6103 m), (∃ y, X.auxDef_6741 P y) ∧
    (∀ y, X.auxDef_6741 P y → X.aux_decl_136 P = logHeight y / finrank ℚ K) ∧ ∃ q, X.numberFieldTendstoNhdsDef P q) ∧
  AuxNs2533 1 fun A => ∃ P : A.aux_sym_309, IsDense (auxDef_164 P)

end AuxNs4536
