module
public import Proofs.LinearRecurrence.AbelianHeightsMvpolyPolyStruct42
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 MatrixLinearNs8
open scoped Nat

section h_step_hyp_45562

variable {c ι B : Type} [CommRing B]

def specialise (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def IsMvpolyPolyExistsPred274 (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def mvpolyPolyMvpolyDef_268 {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def IsMvpolyPolyPropPred178 {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure MatrixLinearAwayNs [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    ConvexMeasurePermNs g A ∧ A.map (specialise c w) = D
  homogeneous : IsMvpolyPolyPropPred178 ta tb D
  coeff_le_lem_120 : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  prop_fld_340 : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end h_step_hyp_45562

theorem matrix_linear_prop_lem_1972 (B : Type) [CommRing B] :
    MatrixLinearAwayNs (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [specialise]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  coeff_le_lem_120 _ := by simp
  prop_fld_340 _ := by simp

def IsMatrixLinearNeZeroPred44 (G : ℕ → ℕ) : Prop :=
  ∀ (E : ArtinGaloisNs758) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.ConvexMeasureNs1988 s w → E.ConvexMeasureNs1988 s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := mvpolyPolyIdealDef_44 N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (mvpolyPolyIdealDef_44 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (mvpolyPolyIdealDef_44 N w) B'] (q m : ℕ), G s ≤ m →
      WittSubspaceVanishingNs2 (mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

def IsMvpolyPolyExistsPred64 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), IsMvpolyPolyExistsPred274 N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = specialise c w P

def IsMvpolyPolyEqPred102 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (specialise c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def IsMvpolyPolyTotDegLePred20 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    specialise c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (specialise c w P) ∧
    (specialise c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, Bounded2 g P →
      Bounded2 g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def IsMvpolyPolyMatrixExistsPred84 : Prop :=
  ∀ G : ℕ → ℕ, IsMvpolyPolyIdealExistsPred10 G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), IsMvpolyPolyExistsPred274 N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ Bounded2 g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    ConvexMeasurePermNs g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      ConvexMeasurePermNs (G g) A' ∧
        ∀ v, A.map (specialise c w) *ᵥ v = 0 ↔ ∃ z, A'.map (specialise c w) *ᵥ z = v

def IsMatrixLinearEqPred1846 : Prop := IsMvpolyPolyExistsPred64 → IsMvpolyPolyEqPred102 → IsMvpolyPolyMatrixExistsPred84

def IsMvpolyPolyIdealExistsPred168 : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), IsMvpolyPolyExistsPred274 N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => specialise c w (f j))

def IsMatrixLinearEqPred72 : Prop := IsMvpolyPolyExistsPred64 → IsMvpolyPolyIdealExistsPred168

def IsMvpolyPolyMatrixEqZeroPred4 : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), IsMvpolyPolyPropPred178 ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ mvpolyPolyMvpolyDef_268 tb d v = 0

def IsMvpolyPolySubmoduleIffPred4 : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, mvpolyPolyMvpolyDef_268 tb d v ∈ U) → ConvexMeasurePermNs g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (specialise c w) *ᵥ z = v) →
    ∃ (n : ℕ) (prod_eq_of_matrix_sum_lem : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      MatrixLinearAwayNs w (2 * g * (g + 1)) tb prod_eq_of_matrix_sum_lem D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def IsMatrixLinearEqPred1040 : Prop := IsMvpolyPolyTotDegLePred20 → IsMvpolyPolySubmoduleIffPred4

def MvpolyPolyMatrixStruct26 : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → IsMvpolyPolyPropPred178 ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n prod_eq_of_matrix_sum_lem D', P (j + 1) b n tb prod_eq_of_matrix_sum_lem D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : MatrixLinearNs2248 c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end Arithmetic2.AbelianHeights.ExplicitInequalities
