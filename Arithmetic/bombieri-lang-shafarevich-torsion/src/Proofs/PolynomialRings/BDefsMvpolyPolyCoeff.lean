import Proofs.PolynomialRings.BDefsCoreArithmeticNs390

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix IntermediateField

namespace ProjectiveVarieties.B

section Defs
variable {N p : ℕ} {A L J : Type} [CommRing A] [Field L]

def mvpolyPolyCoeffDef_14 (G : J → CombinatoricsGraphNs8 N A) : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ →+* A :=
  eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2

def IsPolynomialRingsExistsPred106 (c : ℕ) (O : ValuationSubring L) (G : J → CombinatoricsGraphNs8 N L) : Prop := ∃ G₀ : J → CombinatoricsGraphNs8 N O, complexAnalyticDef_134 O.subtype G₀ = G ∧ ConvexMeasureNs60 c G₀

def IsPolynomialRingsExistsPred504 (n : ℕ) {Ω : Type} (R : Type) [Field Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω) : Prop :=
  ∃ (m : ℕ) (w : Fin m → R) (η : Fin n → R), adjoin Ω (Set.range w) = ⊤ ∧
    ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap Ω R ∘ τ) ∪ Set.range η)) (w i)

def MatrixLinearNs1578 (n p : ℕ) (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ (q : ℕ) (τ : Fin q → Ω), IsPolynomialRingsExistsPred504 n R τ → p ≤ q

end Defs

structure CoeffNormMvpolyStruct (N c d : ℕ) (J : Type) where
  t : ℕ
  φ : Fin t → MvPolynomial (J × (Fin N →₀ ℕ)) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → CombinatoricsGraphNs8 N L), (∀ j, (G j).IsHomogeneous d) →
    (IsPolynomialRingsExistsPred106 c O G ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ l, O.valuation (mvpolyPolyCoeffDef_14 G (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (G : J → MatrixLinearNs2040 N) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R →
    (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ cone_2 G, ‖x‖ = 1 → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
      ‖mvpolyPolyCoeffDef_14 G (φ l)‖ ≤ B * R ^ e * ‖eval x (mvpolyPolyMvpolyDef G ι κ)‖

def IsPolynomialRingsEqPred734 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J], Nonempty (CoeffNormMvpolyStruct N c d J)

def IsPolynomialRingsExistsPred272 : Prop := ∀ (N n d u u' : ℕ) (J : Type) [Fintype J] (e : CoeffNormMvpolyStruct N (N - (n + 1)) d J), ∃ u₁ : ℕ,
  IsMatrixLinearPropPred68 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (G : J → CombinatoricsGraphNs8 N A) G'
    (P : ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e', l, S⟩ A), MatrixLinearStruct154 (J' := J') k u u' θ ϑ ν G G' P → ∃ B : ℝ,
    ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ →
      (∀ m α, ‖φ ((G m).coeff α)‖ ≤ R ∧ ∀ i, ‖∑ a, v i a * φ (δ a ((G m).coeff α))‖ ≤ ρ) →
      ‖polynomial_rings_eq_lem_5570 ϑ δ G' P φ v‖ * ‖φ (mvpolyPolyCoeffDef_14 G (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖polynomial_rings_eq_lem_5570 ϑ δ G' P φ ![]‖

def IsMatrixCoeffSumExistsPred4 : Prop := IsMatrixLinearPropPred68 fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : WittSubspaceNs8) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (e : CoeffNormMvpolyStruct σ.N (σ.N - (σ.n + 1)) σ.d J) (G G₂ : J → CombinatoricsGraphNs8 σ.N A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P P₂ : ConvexMeasureNs1584 σ A)
  (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), MatrixLinearStruct154 k u u' θ ϑ ν G G' P → MatrixLinearStruct154 k u u' θ ϑ ν G₂ G' P₂ →
  IsNormMemPred J ϑ → PolynomialRingsStruct188 G' P P₂ → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ j α, (G₂ j).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((G₂ j).coeff α) ∈ C) → ∀ β, a β ∈ C) ∧
      IsWittSubspacePropPred8 ϑ ν δ G' P M a (mvpolyPolyCoeffDef_14 G₂ (e.φ t) ^ u')

def IsPolynomialRingsExistsPred458 : Prop := IsPolynomialRingsPropPred62 fun N n d p E J H _ _ _ τ δ G => ∀ [Algebra AlgebraicNumbers ℂ], ∃ (N' d' r q e q' u u' : ℕ) (l : _) (S : _)
  (c : ℝ) (θ : ConvexMeasureNs86 N' (Fin q')) (ϑ : ConvexMeasureStruct4 ⟨N, n, d, N', d', r, q, e, l, S⟩ (Fin q')) (ν : _) (G' : Fin q' → CombinatoricsGraphNs8 N' E),
  ContSuppStruct (r * n) d' 0 0 c θ ∧ IsMatrixLinearExistsPred82 (r * n) d' 0 0 G' ∧ IsNormMemPred J ϑ ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ)
    (A : Subalgebra AlgebraicNumbers E) (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation AlgebraicNumbers A A)
    (G₀ : Option H → J → CombinatoricsGraphNs8 N A) (G₁ : Fin q' → CombinatoricsGraphNs8 N' A) (P : Option H → ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ),
    (fun i => (τ₁ i : E)) = τ ∧ TensorLiouvilleNs170 τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧
    complexAnalyticDef_134 (A.val : A →+* E) G₁ = G' ∧ (∀ h, complexAnalyticDef_134 (A.val : A →+* E) (G₀ h) = G h ∧ MatrixLinearStruct154 AlgebraicNumbers u u' θ ϑ ν (G₀ h) G₁ (P h) ∧
      PolynomialRingsStruct188 G₁ (P none) (P h)) ∧ ∀ φ : A →ₐ[AlgebraicNumbers] ℂ, ‖polynomial_rings_eq_lem_5570 ϑ δ₁ G₁ (P none) φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def IsMatrixCoeffExistsPred : Prop := IsPolynomialRingsPropPred62 fun N n _ p E J _ _ _ _ τ δ G => 0 < p →
  (∀ h (D : Derivation AlgebraicNumbers E E), (∀ j α, D ((G h j).coeff α) = 0) → D = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over AlgebraicNumbers O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O) ∧
    ∀ h, IsPolynomialRingsExistsPred106 (N - (n + 1)) O (G h) → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((G h (α b).1).coeff (α b).2)) = 1 ∧
        ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O

def IsPolynomialRingsPropPred10 (Q : ∀ (E Ω R R' : Type) [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'],
    Prop) : Prop := ∀ (E Ω R R' : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R'), UniformBounds.ArtinGaloisNs E R → IsArtinGaloisPropPred20 (algebraMap E Ω) j → Q E Ω R R'

def Spec : Prop := IsPolynomialRingsPropPred10 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R')
  (U : κ → Set ι), (∀ u, adjoin Ω (x '' U u) = ⊤) → ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E),
    T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧ ∀ P : MvPolynomial ι B,
      eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 → eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0

def CoreArithmeticNs162 : Prop := IsPolynomialRingsPropPred10 fun E Ω R R' _ _ _ _ _ _ _ => ∀ (n p : ℕ), (MatrixLinearNs1578 n p E R ↔ MatrixLinearNs1578 n p Ω R') ∧
  ∀ τ : Fin p → Ω, MatrixLinearNs1578 n p E R → IsPolynomialRingsExistsPred504 n R' τ → ∀ a, IsAlgebraic E (τ a)

def PolynomialRingsNs920 : Prop := ∀ (n p : ℕ) (E Ω R' : Type) [Field E] [CharZero E] [Field Ω] [Field R'] [Algebra E Ω] [Algebra Ω R']
  (τ : Fin p → E), Algebra.trdeg Ω R' = n → IsPolynomialRingsExistsPred504 n R' (algebraMap E Ω ∘ τ) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
    (j : R →+* R'), UniformBounds.ArtinGaloisNs E R ∧ IsArtinGaloisPropPred20 (algebraMap E Ω) j ∧ IsPolynomialRingsExistsPred504 n R τ ∧ (GT.GeneralType Ω R' → GT.GeneralType E R)

def IsMvpolyPolyExistsPred170 : Prop := ∀ (n : ℕ) (K R R' : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] (j : R →+* R'), UniformBounds.ArtinGaloisNs K R → UniformBounds.CoreArithmeticNs184 K R → Algebra.trdeg K R = n →
  IsArtinGaloisPropPred20 (algebraMap K (AlgebraicClosure K)) j → ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent ℚ τ ∧
    IsPolynomialRingsExistsPred504 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ MatrixLinearNs1578 n p (AlgebraicClosure K) R'

def IsPolynomialRingsEqPred414 : Prop := ∀ (n p : ℕ) (E Ω R R' : Type) [Field E] [Algebra AlgebraicNumbers E] [Field Ω] [IsAlgClosed Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R') (τ : Fin p → E), UniformBounds.ArtinGaloisNs AlgebraicNumbers E →
  IsTranscendenceBasis AlgebraicNumbers τ → UniformBounds.CoreArithmeticNs184 E R → Algebra.trdeg E R = n → IsArtinGaloisPropPred20 (algebraMap E Ω) j → MatrixLinearNs1578 n p Ω R' →
    IsArtinGaloisExistsPred462 E R

def IsMatrixExistsPred236 : Prop := ∀ (N n d p : ℕ) (E L R J H : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field L] [CharZero L]
  [Algebra E L] [Field R] [Algebra E R] [Fintype J] [Fintype H] [Nonempty H] (τ : Fin p → E) (G : H → J → CombinatoricsGraphNs8 N E)
  (x : H → Fin N → R), 0 < p → IsTranscendenceBasis ℚ τ → Algebra.trdeg E R = n → GT.GeneralType E R → MatrixLinearNs1578 n p E R →
  (∀ h, IsMatrixLinearExistsPred82 n d 0 0 (G h) ∧ CoreArithmeticNs390 (G h) (x h)) → ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧
    ∀ O : ValuationSubring L, Over ℚ O → (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (τ a)) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O) ∧
      ∀ h (D : Fin m → Derivation ℚ L L), IsPolynomialRingsExistsPred106 (N - (n + 1)) O (complexAnalyticDef_134 (algebraMap E L) (G h)) →
        (∀ t j α, D t (algebraMap E L ((G h j).coeff α)) ∈ O) →
          ∀ i, algebraMap E L (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 π (fun t a => D t (algebraMap E L (τ a))) ∈ O

def IsPolynomialRingsPropPred18 (Q : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (_ : IntermediateField ℚ Ω),
    Prop) : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (p : ℕ)
  (τ : Fin p → K) (E : IntermediateField ℚ Ω), UniformBounds.ArtinGaloisNs ℚ K → AlgebraicIndependent ℚ τ →
  (∀ z, z ∈ E ↔ IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) z) → Q K Ω E

def IsMvpolyPolyCoeffIffPred : Prop := IsPolynomialRingsPropPred18 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ), UniformBounds.IsMvpolyPolyValNeZeroPred ℚ (O.comap (algebraMap K Ω)) u i → (E : Set Ω) ⊆ O ∨ ∃ (q : ℕ) (w : Fin q → Ω) (θ : Ω)
    (V : Subring E) (χ : Polynomial (MvPolynomial (Fin q) V)) (ev : MvPolynomial (Fin q) V →+* Ω),
    ev = eval₂Hom ((E.val : E →+* Ω).comp V.subtype) w ∧ IsTranscendenceBasis E w ∧ (∀ a : V, ((a : E) : Ω) ∈ O) ∧
    (∀ P, O.valuation (ev P) < 1 ↔ ∀ α, O.valuation ((P.coeff α : E) : Ω) < 1) ∧ (∀ j, w j ∈ O) ∧ χ.Monic ∧
    Irreducible (χ.map (map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation (χ.derivative.eval₂ ev θ) = 1 ∧
    (∀ s : K, algebraMap K Ω s ∈ O → ∃ a b : Polynomial (MvPolynomial (Fin q) V), O.valuation (b.eval₂ ev θ) = 1 ∧
      algebraMap K Ω s * b.eval₂ ev θ = a.eval₂ ev θ) ∧ ∀ D : Derivation ℚ Ω Ω,
      UniformBounds.WittSubspacePointsNs4 D O (Set.range (algebraMap K Ω)) → ∀ a : V, D ((a : E) : Ω) ∈ O

def MatrixLinearNs24 : Prop := IsPolynomialRingsPropPred18 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ) (B : Subalgebra E Ω) (ι : Type) [Finite ι] (s : ι → B), B.FG →
  UniformBounds.IsMvpolyPolyValNeZeroPred ℚ (O.comap (algebraMap K Ω)) u i → (∀ a, (s a : Ω) ∈ O ∧ (s a : Ω) ∈ Set.range (algebraMap K Ω)) →
    ∃ φ : B →ₐ[E] E, ∀ a, (φ (s a) : Ω) ∈ O ∧
      ∀ D : Derivation ℚ Ω Ω, UniformBounds.WittSubspacePointsNs4 D O (Set.range (algebraMap K Ω)) → D (φ (s a) : Ω) ∈ O

def ConvexMeasureNs56 : Prop := IsPolynomialRingsPropPred18 fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (A : Subalgebra ℚ K)
  [IsFractionRing A K] (z : σ → K) (D : σ → Derivation ℚ K K) (D' : σ → Derivation ℚ Ω Ω) (B : Subalgebra E Ω) (ι : Type)
  [Finite ι] (s : ι → B), A.FG → B.FG → UniformBounds.ArtinGaloisNs1316 z D → (∀ b, ∀ a ∈ A, D b a ∈ A) →
  (∀ b a, D' b (algebraMap K Ω a) = algebraMap K Ω (D b a)) → (∀ a, (s a : Ω) ∈ algebraMap K Ω '' A) →
    ∃ (q : ℕ) (φ : Fin q → B →ₐ[E] E), ∀ c : Ω, (∀ (O : ValuationSubring Ω) h, algebraMap K Ω '' A ⊆ O →
      (∀ a, (φ h (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ h (s a) : Ω) ∈ O) → c ∈ O) →
        ∀ O : ValuationSubring Ω, algebraMap K Ω '' A ⊆ O → c ∈ O

def PolynomialRingsStruct306 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (T : Set K), T.Finite →
  adjoin k T = ⊤ → ∃ (q P : ℕ) (A : Fin q → Subalgebra k K) (z : Fin q → Fin P → K)
    (D : Fin q → Fin P → Derivation k K K), (∀ ν, (A ν).FG ∧ T ⊆ A ν ∧ UniformBounds.ArtinGaloisNs1316 (z ν) (D ν) ∧
      ∀ i, z ν i ∈ A ν ∧ (z ν i)⁻¹ ∈ A ν ∧ ∀ a ∈ A ν, D ν i a ∈ A ν) ∧
    ∀ O : ValuationSubring K, Over k O → T ⊆ O → ∃ ν, (A ν : Set K) ⊆ O

def PolynomialRingsStruct400 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (p m P : ℕ)
  (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) (π : (Fin m → Fin p) → L) (z : Fin P → K)
  (D : Fin P → Derivation ℚ K K), AlgebraicIndependent ℚ τ → UniformBounds.ArtinGaloisNs1316 z D → (∀ i, z i ∈ Z ∧ algebraMap K L (z i) ∈ O) →
  (∀ i (I : Fin m → Fin P), algebraMap K L (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 π (fun t a => algebraMap K L (D (I t) (τ a))) ∈ O) →
    IsMatrixLinearPropPred34 ℚ O Z τ π

def IsPolynomialRingsExistsPred294 : Prop := ∀ (N n d : ℕ) (K R R' J ι : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] [Fintype J] [Finite ι] (y : ι → K) (G : J → CombinatoricsGraphNs8 N K) (x : Fin N → R) (j : R →+* R'),
  adjoin ℚ (Set.range y) = ⊤ → IsMatrixLinearExistsPred82 n d 0 0 G → CoreArithmeticNs390 G x → Algebra.trdeg K R = n → UniformBounds.CoreArithmeticNs184 K R →
  GT.GeneralType K R → IsArtinGaloisPropPred20 (algebraMap K (AlgebraicClosure K)) j → ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K),
    AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧ IsPolynomialRingsExistsPred504 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ∀ O : ValuationSubring K,
      Over ℚ O → IsMatrixLinearPropPred66 ℚ O {z | (∀ i, y i ∈ O) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O G → O.valuation z = 1} τ π

end ProjectiveVarieties.B
