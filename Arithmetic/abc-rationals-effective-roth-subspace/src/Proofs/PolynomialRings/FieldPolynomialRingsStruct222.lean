import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMemPart2
import Proofs.WittSubspace.WittSubspaceNs86CardLePred108
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart2
import Proofs.WittSubspace.EffectiveFormTangent2Part2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs86.Field

open _root_.AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)
open ExplicitBounds.ArtinGaloisNs3096 (IsMvpolyPolyPropPred4 primePrimeDef)

structure PolynomialRingsStruct222 (g : ℕ) (X : WittSubspaceStruct66) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = Arithmetic2.V.EffectiveForm.gen c
  top : Arithmetic2.V.EffectiveForm.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, Arithmetic2.V.EffectiveForm.AlgOfSize g y (c j)) ∧ (∀ l, Arithmetic2.V.EffectiveForm.AlgOfSize g y (w l)) ∧
    ∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (X.T i)

def _root_.Arithmetic2.V.EffectiveForm.Field.FewOptimal (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, Arithmetic2.V.EffectiveForm.AlgOfSize g y x

variable (G : ℕ → ℕ)

def ArtinGaloisMainNs4 : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      Arithmetic2.V.EffectiveForm.gen w = ⊤ ∧ Arithmetic2.V.EffectiveForm.Specialises w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def PolynomialRingsNs2248 : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), Arithmetic2.V.EffectiveForm.Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ x → Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ w

def _root_.Arithmetic2.V.EffectiveForm.Field.IsMvpolyPolyExistsPred48 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : WittSubspaceNs1090 σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.AbelianHeightsNs38 g →
        Arithmetic2.V.EffectiveForm.Tangent2 ρ x v →
        S.IsWittSubspacePropPred c (x ∘ .inl) →
      ∃ (X : WittSubspaceStruct66) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          PolynomialRingsStruct222 (G g) X (S.wittSubspaceDef_536 c' (x' ∘ .inl)) c' x' ∧
          Arithmetic2.V.EffectiveForm.Specialises (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def PolynomialRingsStruct82 : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), Arithmetic2.V.EffectiveForm.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ deriv_sum_eq_of_coeff_lem : Basis σ K (Derivation ℚ K K), Arithmetic2.V.EffectiveForm.Tangent2 ρ x fun s l => deriv_sum_eq_of_coeff_lem s (x l)

def _root_.Arithmetic2.V.EffectiveForm.Field.IsMvpolyPolyExistsPred206 : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.ConvexMeasureNs1988 g w → Arithmetic2.V.EffectiveForm.gen w = ⊤ → Arithmetic2.V.EffectiveForm.Field.FewOptimal g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), Arithmetic2.V.EffectiveForm.Specialises w w' → aeval w' h ≠ 0 →
        ∃ z : Arithmetic2.V.CoreArithmeticNs62 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def IsSumExistsPred92 : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.ConvexMeasureNs1988 g w → Arithmetic2.V.EffectiveForm.Field.FewOptimal g E.y S → (∀ f ∈ S, f ∈ Arithmetic2.V.EffectiveForm.gen w) → ∃ 𝒢 : Finset E.K,
        Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def IsPolynomialRingsEqPred1040 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      PolynomialRingsStruct222 g X y c w →
      (∀ j, Arithmetic2.V.EffectiveForm.AlgOfSize g y (D (c j))) → (∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (D (X.T i))) →
        ∀ x, Arithmetic2.V.EffectiveForm.AlgOfSize g y x → Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y (D x)

def IsMvpolyPolyDerivExistsPred16 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), PolynomialRingsStruct222 g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
        Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 (G g) W ∧ W.Monic ∧ mvpolyPolyDef_1012 c X.T ϑ W = 0 ∧
        mvpolyPolyDef_1012 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        IsMvpolyPolyPropPred4 c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, Arithmetic2.V.EffectiveForm.AlgOfSize g' y x → ∃ q a,
          Arithmetic2.V.EffectiveForm.Bounded2 (G g') q ∧ Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 (G g') a ∧
          mvpolyPolyDef_56 c X.T q ≠ 0 ∧ mvpolyPolyDef_56 c X.T q * x = mvpolyPolyDef_1012 c X.T ϑ a

def IsMvpolyPolyDerivExistsPred22 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), PolynomialRingsStruct222 g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (η i) ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (η' i)) →
        matrixDetDef_90 X.D η ≠ 0 → matrixDetDef_90 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G g) P ∧
            mvpolyPolyDef_56 c (fun o => o.elim (η' i₀) η) P = 0 ∧
            mvpolyPolyDef_56 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            mvpolyPolyDef_56 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            matrixDetDef_90 X.D η' * η' i₀ * mvpolyPolyDef_56 c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(matrixDetDef_90 X.D η * η i₀ *
                mvpolyPolyDef_56 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def IsProdExistsPred4 : Prop :=
  ∀ (X : WittSubspaceStruct66), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, matrixDetDef_90 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ matrixDetDef_90 X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, matrixDetDef_90 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def IsPolynomialRingsExistsPred48 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), PolynomialRingsStruct222 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, matrixDetDef_90 X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), IsWittSubspacePropPred4 (G g) 𝓜 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
          (∀ f, Arithmetic2.V.EffectiveForm.AlgOfSize (G g) y (v f)) ∧ IsMvpolyPolyPropPred122 𝓜 (primePrimeDef c) ∧
          IsMvpolyPolyPropPred108 𝓜 (primePrimeDef c) ∧ mvpolyPolyDef_56 c X.T 𝓜.dl ≠ 0 ∧
          mvpolyPolyDef_1012 c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, mvpolyPolyDef_56 c X.T 𝓜.dl * v f = mvpolyPolyDef_1012 c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.absDef_232 β') * matrixDetDef_90 X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def IsWittSubspaceExistsPred102 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), PolynomialRingsStruct222 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, matrixDetDef_90 X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : Arithmetic2.V.CoreArithmeticNs62 X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  Arithmetic2.V.infPlaceFinPlaceDef_4
                      (fun β => z.val (matrixDetDef_90 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 (G g₁) (r * J) fun i => z.val (X.T i)

def IsPolynomialRingsExistsPred138 : Prop :=
  ∀ (X : WittSubspaceStruct66) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = Arithmetic2.V.EffectiveForm.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, MatrixLinearNs2526.IsPolynomialRingsMemPred X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          MatrixLinearNs2526.matrixDetDef_90 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (MatrixLinearNs2526.matrixDetDef_90 deriv_sum_eq_of_coeff_lem u)

def IsPolynomialRingsExistsPred480 : Prop :=
  ∀ (E : Arithmetic2.V.EffectiveForm.ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g y → Arithmetic2.V.EffectiveForm.AlgOfSize g E.y ρ →
      IsIntegral (Algebra.adjoin (Arithmetic2.V.EffectiveForm.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) E.y S ∧ (∀ a ∈ S, a ∈ Arithmetic2.V.EffectiveForm.gen c) ∧
          ∀ (F : Type) [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def IsPolynomialRingsNeZeroPred20 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), PolynomialRingsStruct222 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (matrixDetDef_90 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)))) ≤
                    G g * m * w (z.val (matrixDetDef_90 X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)))) ≤
                      m * w (z.val (matrixDetDef_90 X.D (ι ∘ u a ∘ e))))

def IsWittSubspaceNeZeroPred18 : Prop :=
  ∀ (g : ℕ) (X : WittSubspaceStruct66) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), PolynomialRingsStruct222 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 ∧ Arithmetic2.V.EffectiveForm.AlgOfSize g y (ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)))) →
          ∃ 𝒢 : Finset X.K, Arithmetic2.V.EffectiveForm.Field.FewOptimal (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : Arithmetic2.V.CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * Arithmetic2.V.infPlaceFinPlaceDef_4
                      (fun β => z.val (ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    ExplicitBounds.IsMvpolyPolyInfPlaceExistsPred10 (G g) (r * J) fun i => z.val (X.T i)

end ExplicitBounds.WittSubspaceNs86.Field
