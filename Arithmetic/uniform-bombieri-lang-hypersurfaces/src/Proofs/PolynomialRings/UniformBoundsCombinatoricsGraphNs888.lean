import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] (p : ℕ) (y : κ → R) (C : R →+ R) (Θ F : Submodule Ω R)
def CombinatoricsGraphNs888 : Prop := ∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • ∏ i, y i ^ (p - 1)) * h
def CoreArithmeticEvalNs : Prop := (∀ g ∈ Θ, C g ∈ F) ∧ CombinatoricsGraphNs888 p y C Θ F
def IsSubmoduleAbsExistsPred2 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsPropPred24 (P : ∀ (_ : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ],
    (τ → Ω) → (κ → R) → (τ ⊕ κ → Derivation k R R) → (R →+ R) → Prop) : Prop :=
  ∀ (p : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [CharP k p] [PerfectField k] t y D₀ D C, p.Prime → MatrixLinearNs718 (k := k) t D₀ → MatrixLinearNs718 (Sum.elim (algebraMap Ω R ∘ t) y) D →
    MatrixLinearNs240 p (Sum.elim (algebraMap Ω R ∘ t) y) C → P p k Ω R τ κ t y D C
def PolynomialRingsNs954 : Prop := IsPolynomialRingsPropPred24 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N a m l j J d, MatrixLinearNs1644 Ω y (D <| .inr ·) x θ e N → a = Fintype.card κ + 2 → m = e * a + 1 →
  p = m * j + 1 → J + e * l = e * a * j + 1 → N ≤ J → 0 < J → l ≤ a * j → (∀ I : Option κ → Fin M, deriv_dvd_lem (D <| .inr ·) (x ∘ I) ≠ 0 → ∃ l', m * l + l' < p ∧ ∃ d' ∈ coreArithmeticDef_62 Ω x ^ l',
    ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (m * l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ I) P) →
  CombinatoricsGraphNs888 p y C (IsMultiplicativeSpectrumPoint Ω (D <| .inr ·) x θ a 1 ^ J * span Ω {θ ^ (m * l) * d}) (IsMultiplicativeSpectrumPoint Ω (D <| .inr ·) x θ a 1)
def ArtinGaloisStruct484 : Prop := IsPolynomialRingsPropPred24 fun p _ Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ (E V : Submodule Ω R) K ρ J, V.FG → Module.finrank Ω V < ρ → ρ ≤ J → E ≤ V → Chain2 (D <| .inl ·) V K ρ →
  (∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) → CombinatoricsGraphNs888 p y C (E ^ J * K 0) E → ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧
    CoreArithmeticEvalNs p y C (F a ^ (J - n a) * K (n a)) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def IsSubmoduleCardProdMemPred : Prop := IsPolynomialRingsPropPred24 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ F : Submodule Ω R, (∀ g ∈ Θ, C g ∈ F) → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', MatrixLinearNs240 p (Z t y ι) C' → (∀ g ∈ ∏ i, Θ.map (ι i).toLinearMap, C' g ∈ ∏ i, F.map (ι i).toLinearMap) ∧
    ∀ G : Submodule k L, CombinatoricsGraphNs888 p y C Θ F → span Ω G = ∏ i, Θ.map (ι i).toLinearMap → span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = ∏ i, F.map (ι i).toLinearMap
def IsSubmoduleLtPred2 (P : ∀ (_ : CoreArithmeticNs2910 ArtinGaloisStruct462) (L σ : Type) [Field L] [Algebra ArtinGaloisStruct462 L] [PolynomialRingsNs1660 ArtinGaloisStruct462 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → ℕ → Submodule ArtinGaloisStruct462 L → Submodule ArtinGaloisStruct462 L → Prop) : Prop :=
  ∀ W, PolynomialRingsNs6 W → ∀ (L σ : Type) [Field L] [Algebra ArtinGaloisStruct462 L] [PolynomialRingsNs1660 ArtinGaloisStruct462 L] [Fintype σ] [DecidableEq σ] z s r G H, 0 < s → G.FG → H.FG → P W L σ z s r G H
def CombinatoricsGraphNs804 : Prop := IsSubmoduleLtPred2 fun W L _ _ _ _ _ _ z s r G H => ∀ D, ArtinGaloisNs1316 (k := ArtinGaloisStruct462) z D → ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧ MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W z s G {r} (fun _ => H) M ∧
  (∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [Algebra Ω L] [IsScalarTower ArtinGaloisStruct462 Ω L] (U : Submodule Ω L), U.FG → MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W z s G {r} (fun _ => H) U → (M : Set L) ⊆ U) ∧
  ∀ O, MatrixLinearRingNs4 ArtinGaloisStruct462 O → ∀ a, ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ G, ArtinGaloisNs1958 D O (s * a) g γ) ∨ ((∀ g ∈ G, ArtinGaloisNs1958 D O (s * a) g (O.valuation β ^ s)) ∧
    ∀ η ∈ H, ArtinGaloisNs1958 D O (r * a + 1) η (O.valuation β ^ r)) → ∀ g ∈ M, ArtinGaloisNs1958 D O (a + 1) g (O.valuation β)
def CoreArithmeticNs1856 : Prop := IsSubmoduleLtPred2 fun W L _ _ _ _ _ _ u s r G H => ∀ (S : Type) [Field S] [Algebra ArtinGaloisStruct462 S] [PolynomialRingsNs1660 ArtinGaloisStruct462 S] (O : ValuationSubring L) i (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule ArtinGaloisStruct462 L),
  IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O u i → MatrixLinearNs1134 O (u i) → Function.Surjective φ → IsLocalHom φ → (∀ c : ArtinGaloisStruct462, ∃ h, φ ⟨algebraMap ArtinGaloisStruct462 L c, h⟩ = algebraMap ArtinGaloisStruct462 S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) →
  M.FG → (∀ g ∈ G, g ∈ O) → (∀ g ∈ H ⊔ M, u i * g ∈ O) → MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W u s G {r} (fun _ => H) M →
    MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W w s (span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ G)) {r} (fun _ => span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' H))) (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M))
def PolynomialRingsStruct412 : Prop := ∀ W : CoreArithmeticNs2910 ArtinGaloisStruct462, PolynomialRingsNs6 W → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ CombinatoricsGraphNs812 → ∀ (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → ArtinGaloisStruct462),
  (∀ a, ∀ᶠ p in U, valDef_34 (W ArtinGaloisStruct462 p) (fun i => T p ⟨a, i⟩) = 1) → ∃ T' : (Σ a, Fin (n a)) → ArtinGaloisStruct462, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap _ Ω ∘ T p)) < 1) → P.eval (algebraMap _ Ω ∘ T') = 0
def IsSubmoduleAbsProdEventuallyPred : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W : CoreArithmeticNs2910 ArtinGaloisStruct462, PolynomialRingsNs6 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤ ∧ (∀ g ∈ V, ArtinGaloisNs636 D m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
    (∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in CombinatoricsGraphNs812, p % m = 1 → ∀ [ArtinGaloisNs2824 (W Ω p) (W L p)] (T : Submodule (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = matrixLinearDef_666 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ matrixLinearDef_666 (W L p) '' M}
def IsPolynomialRingsEqPred556 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → MvpolyPolyStruct108 → ArtinGaloisStruct596 → IsMatrixLinearExistsPred516 → IsCardLePred120 → IsCardProdExistsPred2 → IsMvpolyPolyMatrixEventuallyPred → FinrankSubmoduleStruct2 → IsMvpolyPolyExistsPred294 → PolynomialRingsNs954 → ArtinGaloisStruct484 → IsSubmoduleCardProdMemPred → CombinatoricsGraphNs804 → IsSubmoduleAbsProdEventuallyPred
def IsComplexAnalyticEqPred74 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → ArtinGaloisStruct596 → PolynomialRingsStruct412 → IsSubmoduleAbsProdEventuallyPred → IsMvpolyPolyExistsPred142
def IsPolynomialRingsEqPred1610 : Prop := ArtinGaloisStruct596 → IsSubmoduleAbsProdEventuallyPred → IsProdEqPred ArtinGaloisStruct462
def IsArtinGaloisEqPred1606 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 Ω L] [Algebra ArtinGaloisStruct462 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S) (y' : κ → S) D Δ, ArtinGaloisNs ArtinGaloisStruct462 L →
  IsTranscendenceBasis ArtinGaloisStruct462 t → IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : ArtinGaloisStruct462, ∃ h, φ ⟨algebraMap ArtinGaloisStruct462 L c, h⟩ = algebraMap ArtinGaloisStruct462 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
  ArtinGaloisNs1316 (k := Ω) y D → ArtinGaloisNs1316 (k := adjoin ArtinGaloisStruct462 (range s)) y' Δ → ∀ M (x : Fin M → L) (x' : Fin M → S) (ρ : S) a w c,
    (∀ h ∈ coreArithmeticDef_62 ArtinGaloisStruct462 x' ^ (c + Fintype.card κ + 1), ρ * h ∈ IsSubmoduleAbsExistsPred2 φ {g | ArtinGaloisNs636 D w (fun O => ht x O ^ a) g}) →
    ∀ h ∈ ArtinGaloisNs2734 ArtinGaloisStruct462 (Δ ·) x' * coreArithmeticDef_62 ArtinGaloisStruct462 x' ^ c, ρ * h ∈ IsSubmoduleAbsExistsPred2 φ {g | ArtinGaloisNs636 D (w + 1) (fun O => ht x O ^ a) g}
def IsPolynomialRingsEqPred16 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearExistsPred558 → IsAnalyticDerivExistsPred → IsCardValIffPred → MvpolyPolyStruct108 → IsPolynomialRingsEqPred1598 → CombinatoricsGraphNs804 → CoreArithmeticNs1856 → IsArtinGaloisEqPred1606
def IsPolynomialRingsEqPred164 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearExistsPred558 → IsCardValIffPred → CoreArithmeticNs2850 → IsFinrankExistsPred134 → IsFinrankExistsPred154 → IsMatrixLinearExistsPred516 → IsMvpolyPolyMatrixEventuallyPred → IsArtinGaloisEqPred1606 → IsCoreArithmeticExistsPred514

theorem core_arithmetic_prop_lem_3326 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (val_exists_lem_172 : IsCardValIffPred) (rel : MvpolyPolyStruct108) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (sub : IsMatrixLinearEqPred912) (artin_galois_exists_lem_598 : IsTotDegExistsPred4) (polynomial_rings_eq_lem_3206 : IsMatrixLinearEqPred1966) (convexMeasureDef_234 : IsFinrankExistsPred154) (sum_iff_lem_44 : MatrixLinearStruct144) (pow : ArtinGaloisStruct596)
    (cmp : IsArtinGaloisEqPred1032 → IsMatrixLinearEqPred1446) (galois_mem_lem_4 : IsMatrixLinearEqPred1446 → MatrixLinearNs2428 → CoreArithmeticNs4000) (model : IsMatrixLinearExistsPred516) (cert : IsCardLePred120) (down : IsMatrixLinearEqPred290) (init : IsCardProdExistsPred2) (fin : IsMvpolyPolyMatrixEventuallyPred) (mvpoly_poly_deriv_eq_lem_24 : FinrankSubmoduleStruct2) (deriv_eq_lem_426 : IsMvpolyPolyExistsPred294) (log : IsPolynomialRingsEqPred1598) (polynomial_rings_eq_lem_4296 : IsMatrixLinearEqPred1906)
    (artin_galois_prop_lem_2030 : IsMatrixLinearEqPred142) (add : IsMatrixLinearEqPred628) (artin_galois_eq_lem_2130 : IsMatrixDetCardExistsPred) (aut : IsArtinGaloisExistsPred448) (en : IsPolynomialRingsEqPred1350) (sum_le_lem_864 : IsMatrixLinearEqPred1120) (mvpoly_poly_eq_lem_416 : IsMatrixLinearEqPred1980) (key : PolynomialRingsNs954) (fix : ArtinGaloisStruct484) (matrix_linear_eq_lem_10280 : IsSubmoduleCardProdMemPred) (lim : CombinatoricsGraphNs804) (res : CoreArithmeticNs1856) (artin_galois_eq_lem_6736 : PolynomialRingsStruct412)
    (artin_galois_le_of_submodule_sum_lem : IsPolynomialRingsEqPred556) (matrix_linear_le_of_matrix_lem_2 : IsComplexAnalyticEqPred74) (wp : IsPolynomialRingsEqPred1610) (step : IsPolynomialRingsEqPred16) (lift : IsPolynomialRingsEqPred164) : MeasurableExpAbsStruct ∧ (MatrixLinearStruct158 → (IsArtinGaloisExistsPred374 → MatrixLinearStruct158 → IsMatrixLinearEqPred790) → (IsCoreArithmeticExistsPred514 → IsMvpolyPolyMemPred) → IsConvexMeasureEqPred66 → IsNcardExistsPred10 → IsPolynomialRingsExistsPred364 → TensorLiouvilleNs22 → IsMatrixLinearEqPred12 →
      GT.IsPolyNatDegIffPred → Quantitative) := by
  have deriv_norm_integral_le_lem_2 := down model cert matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_exists_lem_598 polynomial_rings_eq_lem_3206
  have s := artin_galois_le_of_submodule_sum_lem matrixLinearDef_1116 val_exists_lem_172 rel pow model cert init fin mvpoly_poly_deriv_eq_lem_24 deriv_eq_lem_426 key fix matrix_linear_eq_lem_10280 lim
  have a := add matrixLinearDef_1116 sub deriv_norm_integral_le_lem_2 (polynomial_rings_eq_lem_4296 (wp pow s)) artin_galois_prop_lem_2030
  have g := galois_mem_lem_4 (cmp a) deriv_norm_integral_le_lem_2
  have f := sum_le_lem_864 matrixLinearDef_1116 sub deriv_norm_integral_le_lem_2 sum_iff_lem_44 pow (cmp a) g (en matrixLinearDef_1116 val_exists_lem_172 rel pow artin_galois_exists_lem_598 polynomial_rings_eq_lem_3206 artin_galois_eq_lem_2130 aut (matrix_linear_le_of_matrix_lem_2 matrixLinearDef_1116 val_exists_lem_172 pow artin_galois_eq_lem_6736 s))
  have l := lift matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_exists_lem_172 core_arithmetic_eq_of_matrix_lem_476 matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_234 model fin (step matrixLinearDef_1116 val_abs_ne_zero_lem_4 deriv_sum_eq_of_coeff_lem val_exists_lem_172 rel log lim res)
  refine ⟨⟨f, a, mvpoly_poly_eq_lem_416 val_abs_ne_zero_lem_4 sub deriv_norm_integral_le_lem_2 l⟩, fun matrixLinearDef_486 artin_galois_eq_lem_374 lin_indep_exists_lem SurjStruct4 comp polynomial_rings_iff_lem_290 card_le_of_mvpoly_poly_lem_20 hyp matrix_linear_prop_of_val_lem_8 => ?_⟩
  have u := SurjStruct4 sub g (artin_galois_eq_lem_374 f matrixLinearDef_486) (lin_indep_exists_lem l)
  exact ⟨⟨f, a, mvpoly_poly_eq_lem_416 val_abs_ne_zero_lem_4 sub deriv_norm_integral_le_lem_2 l⟩, u, polynomial_rings_iff_lem_290 comp u, card_le_of_mvpoly_poly_lem_20 (polynomial_rings_iff_lem_290 comp u), hyp matrix_linear_prop_of_val_lem_8 sub (card_le_of_mvpoly_poly_lem_20 (polynomial_rings_iff_lem_290 comp u))⟩
end UniformBounds
