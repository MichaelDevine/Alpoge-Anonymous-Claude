import Proofs.PolynomialRings.ProjectiveVarietiesDefsAlgebraicNumbers
import Proofs.MatrixLinear.UniformBoundsDerivDvd

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

structure IsWittSubspacePropPred52 {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → CombinatoricsGraphNs8 N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  generic : ArtinGaloisNs1996 G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : UniformBounds.ArtinGaloisNs1316 (x ∘ S) D

def Irred : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : PolynomialRingsNs1434 s N K), ComplexAnalyticNs74 n d a b F →
  IsModel n d a b (polyIdealPrimeDef d F)

def MvpolyPolyCoeffStruct : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → CombinatoricsGraphNs8 N E),
  (∀ j, (G j).IsHomogeneous d) → IsModel n d a b (IsAbsExistsPred10 (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), IsWittSubspacePropPred52 G l S x D

def IsArtinGaloisPropPred48 (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → CombinatoricsGraphNs8 N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → CombinatoricsGraphNs8 N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → IsWittSubspacePropPred52 G l S x D → Q N n d E R J G l S x D

def IsArtinGaloisEqPred404 : Prop := IsArtinGaloisPropPred48 fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, IsModel n d a b (IsAbsExistsPred10 (gen G)) → UniformBounds.CoreArithmeticNs184 E R

def IsArtinGaloisLtPred80 : Prop := IsArtinGaloisPropPred48 fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, WittSubspaceNs614 n a b e (gen G) γ →
  (∀ (k : ℕ) (f : CombinatoricsGraphNs8 N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    UniformBounds.ArtinGaloisNs1958 D O (a * k) (aeval x f / aeval x (artinGaloisDef_1432 γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.GeneralType E R)

def ArtinGaloisStruct226 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def IsArtinGaloisEqPred2126 : Prop := ArtinGaloisStruct226 fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def IsArtinGaloisMemPred12 : Prop := ArtinGaloisStruct226 fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def ComplexAnalyticNs154 : Prop := ArtinGaloisStruct226 fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → CombinatoricsGraphNs8 N A)
  (γ : polynomialRingsDef_1168 N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → WittSubspaceNs614 n a b e (gen G) γ →
  (∀ i, ArtinGaloisNs2186 (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  UniformBounds.ArtinGaloisNs1316 (Sum.elim t fun u => x u.1 (S u.2)) D → UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (artinGaloisDef_1432 γ l S) / x i (l' i) ^ b) ^ m ∈ O

def IsArtinGaloisExistsPred524 : Prop := IsArtinGaloisPropPred48 fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  IdealStruct78 (N - (n + 1)) G → WittSubspaceNs614 n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, UniformBounds.ArtinGaloisNs636 D (a * k) (fun _ => 1) g →
    ∃ f : CombinatoricsGraphNs8 N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (artinGaloisDef_1432 γ l S) ^ k

def ArtinGaloisNs68 : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : PolynomialRingsNs1434 s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → ComplexAnalyticNs74 n d a b F → ComplexAnalyticNs74 n d a b F' → IsWittSubspacePropPred52 (mvpoly_poly_log_height_le_lem_8 d F) l S x D → IsWittSubspacePropPred52 (mvpoly_poly_log_height_le_lem_8 d F') l' S' x' D' →
    mvpolyPolySuppDef_76 δ F = 0 → ∃ Y, mvpolyPolySuppDef_76 δ F' = derivSumMatrixDef Y F'

def IsArtinGaloisPropPred20 {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def PolynomialRingsNs2126 : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  UniformBounds.CoreArithmeticNs184 E R → UniformBounds.IsArtinGaloisExistsPred242 E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → UniformBounds.MatrixLinearDefsNs2 ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        IsArtinGaloisPropPred20 (i.comp (algebraMap E L)) i' ∧ IsArtinGaloisPropPred20 (j.comp (algebraMap E L)) j'

def IsArtinGaloisExistsPred108 : Prop := IsArtinGaloisPropPred48 fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), UniformBounds.CoreArithmeticNs184 E R → IsArtinGaloisPropPred20 φ j → ∃ D', IsWittSubspacePropPred52 (complexAnalyticDef_134 φ G) l S (j ∘ x) D'

def IsArtinGaloisExistsPred462 (E R : Type) [Field E] [Field R] [Algebra AlgebraicNumbers E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  UniformBounds.IsArtinGaloisExistsPred242 E ψ → ∃ s₀, UniformBounds.IsMatrixLinearPropPred30 AlgebraicNumbers E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (UniformBounds.Φ AlgebraicNumbers ψ ι) (algebraMap E L w)

def IsArtinGaloisEqPred280 : Prop := IsPolynomialRingsPropPred44 fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, IsWittSubspacePropPred52 (mvpoly_poly_log_height_le_lem_8 d F) l S x D → UniformBounds.CoreArithmeticNs184 E R → IsArtinGaloisExistsPred462 E R

def IsMvpolyPolyValExistsPred6 : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * UniformBounds.ht w O ≤ UniformBounds.ht z O ^ l

def WittSubspaceNs80 : Prop := UniformBounds.IsPolynomialRingsEqPred1150 AlgebraicNumbers fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => IsArtinGaloisExistsPred462 E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra AlgebraicNumbers L) (_ : IsScalarTower AlgebraicNumbers E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ UniformBounds.MatrixLinearDefsNs2 ι ∧ s ≠ 0 ∧ ∀ D, UniformBounds.ArtinGaloisNs1316 (k := AlgebraicNumbers) (UniformBounds.Z t y ι) D →
      ∀ i, UniformBounds.ArtinGaloisNs636 D M (fun _ => 1) (s * (algebraMap E L (mvpoly_poly_eq_lem w i) ^ κ) ^ M)

def ComplexAnalyticNs2 : Prop := UniformBounds.IsMatrixLinearEqPred1128 fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, UniformBounds.ArtinGaloisNs636 D M (fun _ => 1) (s * h ^ M) → Regular2 D' (ω * algebraMap L L' h)

end ProjectiveVarieties
