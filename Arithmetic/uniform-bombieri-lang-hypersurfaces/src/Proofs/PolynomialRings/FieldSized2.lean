module
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

structure Sized2 (g : ℕ) (X : PolynomialRingsNs44) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

def FewOptimal (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize g y x

variable (G : ℕ → ℕ)

def ArtinGaloisMainNs4 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), IsMvpolyPolyPropPred238 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def PolynomialRingsNs2248 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → IsMvpolyPolyPropPred238 T ρ x → IsMvpolyPolyPropPred238 T ρ w

def IsMvpolyPolyExistsPred48 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.PolynomialRingsNs10 g → Tangent2 ρ x v → S.ArtinGaloisNs1958 c (x ∘ .inl) →
    ∃ (X : PolynomialRingsNs44) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' ∧ Specialises (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def PolynomialRingsStruct82 : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ deriv_sum_eq_of_coeff_lem : Basis σ K (Derivation ℚ K K), Tangent2 ρ x fun s l => deriv_sum_eq_of_coeff_lem s (x l)

def IsMvpolyPolyExistsPred206 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.ConvexMeasureNs1988 g w →
  gen w = ⊤ → FewOptimal g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h ≠ 0 →
      ∃ z : CoreArithmeticNs62 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def IsSumExistsPred92 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.ConvexMeasureNs1988 g w → FewOptimal g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, FewOptimal (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def IsPolynomialRingsEqPred1040 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized2 g X y c w → (∀ j, AlgOfSize g y (D (c j))) →
  (∀ i, AlgOfSize g y (D (X.T i))) → ∀ x, AlgOfSize g y x → AlgOfSize (G g) y (D x)

def IsMvpolyPolyDerivExistsPred16 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), AlgOfSize (G g) y ϑ ∧ PolynomialRingsNs1488 (G g) W ∧ W.Monic ∧
      mvpolyPolyDef_1352 c X.T ϑ W = 0 ∧ mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMvpolyPolyPropPred4 c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, AlgOfSize g' y x → ∃ q a, Bounded2 (G g') q ∧ PolynomialRingsNs1488 (G g') a ∧ abelianHeightsDef_36 c X.T q ≠ 0 ∧
        abelianHeightsDef_36 c X.T q * x = mvpolyPolyDef_1352 c X.T ϑ a

def IsMvpolyPolyDerivExistsPred22 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, AlgOfSize g y (η i) ∧ AlgOfSize g y (η' i)) → abelianHeightsDef_608 X.D η ≠ 0 → abelianHeightsDef_608 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded2 (G g) P ∧
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      abelianHeightsDef_608 X.D η' * η' i₀ * abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(abelianHeightsDef_608 X.D η * η i₀ * abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def IsProdExistsPred4 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ abelianHeightsDef_608 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, abelianHeightsDef_608 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def IsPolynomialRingsExistsPred48 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ArtinGaloisNs80 γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      PolynomialRingsNs1628 (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      PolyDerivProdStruct 𝓜 (primePrimeDef c) ∧ IsPolyDerivMvpolyExistsPred 𝓜 (primePrimeDef c) ∧
      abelianHeightsDef_36 c X.T 𝓜.dl ≠ 0 ∧ mvpolyPolyDef_1352 c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, abelianHeightsDef_36 c X.T 𝓜.dl * v f = mvpolyPolyDef_1352 c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.absDef_232 β') * abelianHeightsDef_608 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def IsWittSubspaceExistsPred102 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          IsMvpolyPolyExistsPred246 (G g₁) (r * J) fun i => z.val (X.T i)

def IsPolynomialRingsExistsPred138 : Prop := ∀ (X : PolynomialRingsNs44) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, MatrixLinearNs2526.IsPolynomialRingsMemPred X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (MatrixLinearNs2526.matrixDetDef_90 deriv_sum_eq_of_coeff_lem u)

def IsPolynomialRingsExistsPred480 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g y → AlgOfSize g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, FewOptimal (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def IsPolynomialRingsNeZeroPred20 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ AlgOfSize g y (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), FewOptimal (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) ≤ G g * m * w (z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) ≤ m * w (z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e))))

def IsWittSubspaceNeZeroPred18 : Prop := ∀ (g : ℕ) (X : PolynomialRingsNs44) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ AlgOfSize g y (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β i => z.val (ι (u β i))) a b →
          IsMvpolyPolyExistsPred246 (G g) (r * J) fun i => z.val (X.T i)

def PolynomialRingsBoundsNs10 : Prop := AbelianHeightsStruct214 → ArtinGaloisMainNs4 → PolynomialRingsNs2248 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsMvpolyPolyExistsPred48 G'
def PolynomialRingsNs1944 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → PolynomialRingsStruct82
def ArtinGaloisNs3112 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyExistsPred206 G'
def PolynomialRingsNs2132 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumLePred28 G → IsSumExistsPred92 G'
def PolynomialRingsNs1012 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsEqPred1040 G'
def ArtinGaloisAlgebraNs : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyDerivExistsPred16 G'
def ArtinGaloisNs2290 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyDerivExistsPred22 G'
def IsPolynomialRingsEqPred592 : Prop := MatrixDetStruct20 → IsProdExistsPred4
def ArtinGaloisNs532 : Prop := ArtinGaloisStruct378 → IsMvpolyPolyEqZeroPred8 → IsArtinGaloisEqPred1004 → IsProdExistsPred4 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsEqPred1040 G → IsMvpolyPolyDerivExistsPred16 G → IsMvpolyPolyDerivExistsPred22 G → IsPolynomialRingsExistsPred48 G'
def IsWittSubspaceEqPred168 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsExistsPred48 G → IsMvpolyPolyIdealExistsPred148 G → IsWittSubspaceExistsPred102 G'
def MatrixLinearNs410 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsPolynomialRingsExistsPred138
def PolynomialRingsNs1752 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsExistsPred480 G'
def IsPolynomialRingsEqPred14 : Prop := IsPolynomialRingsExistsPred138 → MatrixLinearNs2526.SubmoduleStruct4 → MatrixLinearNs2526.PolynomialRingsStruct286 → MatrixLinearNs2526.PolynomialRingsStruct226 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsEqPred1040 G → IsPolynomialRingsExistsPred480 G → IsPolynomialRingsNeZeroPred20 G'
def IsWittSubspaceEqPred932 : Prop := ArtinGaloisNs60.IsFinrankExistsPred114 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred92 G →
  IsPolynomialRingsNeZeroPred20 G → IsWittSubspaceExistsPred102 G → IsWittSubspaceNeZeroPred18 G'
def IsWittSubspaceEqPred450 : Prop := PolynomialRingsStruct82 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyCardLePred28 G → IsMvpolyPolyExistsPred48 G →
  IsMvpolyPolyExistsPred206 G → IsWittSubspaceNeZeroPred18 G → IsMvpolyPolyCardLePred14 G'

end Arithmetic2.V.EffectiveForm.Field
