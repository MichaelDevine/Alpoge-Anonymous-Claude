module
public import Proofs.MvPolynomial.MvpolyMatrixIdealDefs
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 AuxNs41
open scoped Nat

section h_step_40219

variable {c ι B : Type} [CommRing B]

def aux_sym_9076 (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def mvpolyAevalDef_93 (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def mvpolyDef_212 {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def mvpolyMatrixDef_21 {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure AuxNs1578 [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    aux_sym_270 g A ∧ A.map (aux_sym_9076 c w) = D
  homogeneous : mvpolyMatrixDef_21 ta tb D
  aux_sym_7001 : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  fld_442 : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end h_step_40219

theorem matrix_lem_113 (B : Type) [CommRing B] :
    AuxNs1578 (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [aux_sym_9076]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  aux_sym_7001 _ := by simp
  fld_442 _ := by simp

def idealLocalizationRingHomDef_6 (G : ℕ → ℕ) : Prop :=
  ∀ (E : AuxNs1828) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.AuxStruct302 s w → E.AuxStruct302 s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := subringDef_8 N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (subringDef_8 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (subringDef_8 N w) B'] (q m : ℕ), G s ≤ m →
      AuxNs5088 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

def auxDef_2661 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), mvpolyAevalDef_93 N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = aux_sym_9076 c w P

def mvpolyRingHomAlgHomDef_16 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (aux_sym_9076 c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def mvpolyDef_310 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    aux_sym_9076 c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (aux_sym_9076 c w P) ∧
    (aux_sym_9076 c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, aux_sym_388 g P →
      aux_sym_388 g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def mvpolyMatrixIdealDef_6 : Prop :=
  ∀ G : ℕ → ℕ, mvpolyMatrixIdealDef G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), mvpolyAevalDef_93 N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ aux_sym_388 g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    aux_sym_270 g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      aux_sym_270 (G g) A' ∧
        ∀ v, A.map (aux_sym_9076 c w) *ᵥ v = 0 ↔ ∃ z, A'.map (aux_sym_9076 c w) *ᵥ z = v

def auxDef_13058 : Prop := auxDef_2661 → mvpolyRingHomAlgHomDef_16 → mvpolyMatrixIdealDef_6

def mvpolyIdealRingHomDef_35 : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), mvpolyAevalDef_93 N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => aux_sym_9076 c w (f j))

def auxDef_739 : Prop := auxDef_2661 → mvpolyIdealRingHomDef_35

def mvpolyMatrixDef_14 : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), mvpolyMatrixDef_21 ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ mvpolyDef_212 tb d v = 0

def mvpolyMatrixSubmoduleDef_2 : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, mvpolyDef_212 tb d v ∈ U) → aux_sym_270 g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (aux_sym_9076 c w) *ᵥ z = v) →
    ∃ (n : ℕ) (aux_sym_6077 : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      AuxNs1578 w (2 * g * (g + 1)) tb aux_sym_6077 D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def auxDef_7552 : Prop := mvpolyDef_310 → mvpolyMatrixSubmoduleDef_2

def mvpolyMatrixDef_9 : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → mvpolyMatrixDef_21 ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n aux_sym_6077 D', P (j + 1) b n tb aux_sym_6077 D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : AuxNs5437 c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end aux_sym_5167.aux_sym_6953.AuxNs3439
