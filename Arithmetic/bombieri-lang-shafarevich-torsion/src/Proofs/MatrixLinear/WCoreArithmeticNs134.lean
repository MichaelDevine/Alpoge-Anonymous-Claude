import Proofs.AbelianHeights.SmoothCaseSmooth
import Proofs.PolynomialRings.EMatrixLinearNs466

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.W

def CoreArithmeticNs134 : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (CombinatoricsGraphNs8 N A)),
  (∀ d a b, IsModel n d a b I → IsSmooth n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → IsModel n D a b I) ∧ (IsSmooth n I → (∀ g : GL (Fin N) A, IsSmooth n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), IsSmooth n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def IsPolyNatDegTotDegExistsPred : Prop := LinearRecurrenceNatNs8 fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → CombinatoricsGraphNs8 c F) (x : Fin c → L) (t : CombinatoricsGraphNs8 c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (mvpolyPolyMvpolyDef G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def MatrixLinearNs602 : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (CombinatoricsGraphNs8 N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → CombinatoricsGraphNs8 N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (mvpolyPolyMvpolyDef G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def IsIdealLinIndepSubmoduleExistsPred : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (CombinatoricsGraphNs8 N k))
  (w : Fin (n + 1) → Fin N → k), IsSmooth n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, ArtinGaloisNs2186 (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def MatrixLinearNs130 : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (CombinatoricsGraphNs8 N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, ArtinGaloisNs2186 I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def IsIdealIdealLePred4 (Q : ∀ (h_step_hyp_58908 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (CombinatoricsGraphNs8 N O)), Prop) : Prop :=
  LinearRecurrenceNatNs8 fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (CombinatoricsGraphNs8 N K)),
    N + d ≤ σ → IsModel n d a b I → IsSmooth n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def IsMatrixLinearExistsPred548 : Prop := IsIdealIdealLePred4 fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → ArtinGaloisNs2186 J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → CombinatoricsGraphNs8 N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (mvpolyPolyMvpolyDef G id κ) ≠ 0

def IsSubmoduleIffPred44 : Prop := IsIdealIdealLePred4 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    ConvexMeasureNs60 (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, ArtinGaloisNs2186 (gen G) φ x → ArtinGaloisNs2186 J φ x

def IsIdealPrimeIffPred : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → CombinatoricsGraphNs8 N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (mvpolyPolyMvpolyDef G id κ) ≠ 0 → ∃ P : Ideal (CombinatoricsGraphNs8 N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def IsIdealPropPred10 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (CombinatoricsGraphNs8 N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (CombinatoricsGraphNs8 N K)),
  IsDiscreteValuationRing O → IsModel n d a b I → IsSmooth n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def CutOutInWeight : Prop := IsIdealPropPred10 fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O), (∀ j, G j ∈ J) →
  ConvexMeasureNs60 (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, ArtinGaloisNs2186 (gen G) φ x → ArtinGaloisNs2186 J φ x) →
    IdealStruct78 (N - (n + 1)) G ∧ IsAbsExistsPred10 (gen G) = J

def Order : Prop := IsIdealPropPred10 fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (IsAbsExistsPred10 (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : CombinatoricsGraphNs8 N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : CombinatoricsGraphNs8 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def AbelianHeightsNs20 : Prop := IsIdealPropPred10 fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → IdealStruct78 (N - (n + 1)) G → IsAbsExistsPred10 (gen G) = J → ∃ e γ, WittSubspaceNs614 n a b e J γ

def IsIdealLePred : Prop := LinearRecurrenceNatNs8 fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (CombinatoricsGraphNs8 N K)), N + d ≤ σ →
  IsModel n d a b I → IsModel n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → IsMvpolyPolyExistsPred292 n O I →
    GoodReduction n D a b O I

def CoreArithmeticNs3310 : Prop := (EffectiveCase.Torsion2 → SmoothCase.Torsion2) ∧ (EffectiveCase.IsMvpolyPolyIdealLtPred16 → SmoothCase.IsMvpolyPolyIdealLtPred16)

structure MatrixLinearStruct112 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134
  degBound : CoreArithmeticNs14 → IsComputableEqPred14 → IsPolyNatDegTotDegExistsPred
  core_arithmetic_eq_lem_23980 : CoreArithmeticNs14 → IsComputableEqPred14 → MatrixLinearNs602
  position : CoreArithmeticNs14 → IsComputableEqPred14 → IsIdealExistsPred16 → IsIdealLinIndepSubmoduleExistsPred
  IsMatrixLinearIffPred80 : CoreArithmeticNs14 → IsComputableEqPred14 → MatrixLinearNs130
  val_fld_3058 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsPolyNatDegTotDegExistsPred → MatrixLinearNs602 → IsIdealLinIndepSubmoduleExistsPred → MatrixLinearNs130 → IsMatrixLinearExistsPred548
  val_fld_4270 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsMatrixLinearExistsPred548 → IsSubmoduleIffPred44
  val_fld_2120 : CoreArithmeticNs14 → IsComputableEqPred14 → IsIdealPrimeIffPred
  cut : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsIdealPrimeIffPred → CutOutInWeight
  order : CoreArithmeticNs14 → IsComputableEqPred14 → Order
  generator : CoreArithmeticNs14 → IsComputableEqPred14 → IsPolynomialRingsIffPred42 → Order → AbelianHeightsNs20
  val_fld_4660 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsSubmoduleIffPred44 → CutOutInWeight → AbelianHeightsNs20 → IsIdealLePred
  core_arithmetic_eq_lem_2052 : CoreArithmeticNs14 → IsComputableEqPred14 → IsComputableMonoExistsPred → IsIdealLePred → CoreArithmeticNs3310

theorem matrix_linear_prop_lem_2180 (o : CoreArithmeticNs14) (e : IsComputableEqPred14) (q : MatrixLinearStruct112) (h_step_hyp_13464 : IsIdealExistsPred16) (h_step_hyp_53664 : IsPolynomialRingsIffPred42)
    (h_step_hyp_10370 : IsComputableMonoExistsPred) : CoreArithmeticNs3310 :=
  have h_eq_hyp_746 := q.witt_subspace_eq_of_mvpoly_poly_lem_350 o e
  have h_eq_hyp_3666 := q.degBound o e
  have h_eq_hyp_6658 := q.core_arithmetic_eq_lem_23980 o e
  have h_eq_hyp_412 := q.position o e h_step_hyp_13464
  have h_eq_hyp_5696 := q.IsMatrixLinearIffPred80 o e
  have h_eq_hyp_9670 := q.val_fld_3058 o e h_eq_hyp_746 h_eq_hyp_3666 h_eq_hyp_6658 h_eq_hyp_412 h_eq_hyp_5696
  have h_eq_hyp_3778 := q.val_fld_4270 o e h_eq_hyp_746 h_eq_hyp_9670
  have h_eq_hyp_7780 := q.val_fld_2120 o e
  have h_step_hyp_5954 := q.cut o e h_eq_hyp_746 h_eq_hyp_7780
  have h_eq_hyp_5746 := q.order o e
  have h_eq_hyp_6976 := q.generator o e h_step_hyp_53664 h_eq_hyp_5746
  have h_eq_hyp_2794 := q.val_fld_4660 o e h_eq_hyp_746 h_eq_hyp_3778 h_step_hyp_5954 h_eq_hyp_6976
  have h_eq_hyp_5370 := q.core_arithmetic_eq_lem_2052 o e h_step_hyp_10370 h_eq_hyp_2794
  h_eq_hyp_5370

end ProjectiveVarieties.W
