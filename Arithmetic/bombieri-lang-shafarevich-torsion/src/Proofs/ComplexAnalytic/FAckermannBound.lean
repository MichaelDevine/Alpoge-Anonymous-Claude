import Proofs.CoreArithmetic.FPolynomialRingsNs2228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F

noncomputable section

open Filter Topology

def ackermannBound {ArtinGaloisStruct252 : Type} {ℓ : ℕ} (κ : ArtinGaloisStruct252 → Fin ℓ → ℚ) (β : ArtinGaloisStruct252 →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def AnalyticOrderSumStruct : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def IsComplexAnalyticExistsPred6 : Prop :=
  ∀ (Λ I ArtinGaloisStruct252 : Type) [Fintype Λ] [Fintype I] [Fintype ArtinGaloisStruct252] (ℓ : ℕ)
    (lt : (ArtinGaloisStruct252 →₀ ℕ) → (ArtinGaloisStruct252 →₀ ℕ) → Prop), IsStrictTotalOrder (ArtinGaloisStruct252 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : ArtinGaloisStruct252 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (ArtinGaloisStruct252 →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ ackermannBound κ (β i) = ackermannBound κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (ArtinGaloisStruct252 →₀ ℕ)))
          (a : (I →₀ ℕ) × (ArtinGaloisStruct252 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (ArtinGaloisStruct252 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ) → ℂ),
          Set.InjOn (ackermannBound κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (ArtinGaloisStruct252 →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def IsNormSumProdEventuallyPred : Prop :=
  ∀ (Λ ArtinGaloisStruct252 I : Type) [Fintype Λ] [Fintype ArtinGaloisStruct252] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def IsFinrankMatrixDetEventuallyPred : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def IsComplexAnalyticEqPred250 : Prop := AnalyticOrderSumStruct ∧ IsComplexAnalyticExistsPred6 ∧ IsNormSumProdEventuallyPred ∧ IsFinrankMatrixDetEventuallyPred

def TendstoStruct4 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : CoreArithmeticStruct102 α) (ι : Type) [Fintype ι]
    (F : ι → CoreArithmeticStruct102 α), ContainsSpecialLinear T S → (∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : CoreArithmeticStruct102 α), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ArtinGaloisNs1778 S' (F i)

def TendstoCardStruct : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : CoreArithmeticStruct102 α) (η : ℝ), 0 < η →
    (∀ᶠ m in PolynomialRingsNs2228, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ polynomial_rings_iff_lem_290 : ℕ → Finset (Finset α),
      (∀ᶠ m in PolynomialRingsNs2228, ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ polynomial_rings_iff_lem_290 m, x ∈ B) →
      ∃ S' : CoreArithmeticStruct102 α, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ∀ᶠ m in PolynomialRingsNs2228, ∃ B ∈ polynomial_rings_iff_lem_290 m, S' m ⊆ B

theorem complex_analytic_exists_of_tendsto_lem (h : TendstoStruct4) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ)
    (ι : Type) [Fintype ι] (F : ι → ArtinGaloisNs56 N ℓ) (hS : ContainsSpecialLinear T S)
    (hF : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : ArtinGaloisNs56 N ℓ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ArtinGaloisNs1778 S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem complex_analytic_eventually_of_tendsto_card_lem (h : TendstoCardStruct) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in PolynomialRingsNs2228, T m ^ η ≤ ((S m).card : ℝ))
    (polynomial_rings_iff_lem_290 : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in PolynomialRingsNs2228, ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ polynomial_rings_iff_lem_290 m, x ∈ B) :
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ∀ᶠ m in PolynomialRingsNs2228, ∃ B ∈ polynomial_rings_iff_lem_290 m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS polynomial_rings_iff_lem_290 hc

def IsTendstoEventuallyPred4 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ) (Q : π.W N → Prop),
    Base T S → ConvexMeasureNs1540 T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def IsComplexAnalyticEqPred278 : Prop := ∀ (ℓ : ℕ) (h_eq_hyp_9308 π' π : ConvexMeasureNs1122 ℓ), CoreArithmeticLawsNs h_eq_hyp_9308 π' → CoreArithmeticLawsNs π' π → CoreArithmeticLawsNs h_eq_hyp_9308 π

def IsComplexAnalyticExistsPred78 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (π₁ π₂ : ConvexMeasureNs1122 ℓ),
    ∃ π : ConvexMeasureNs1122 ℓ, CoreArithmeticLawsNs π π₁ ∧ CoreArithmeticLawsNs π π₂ ∧ (ConvexMeasureNs1540 T π₁ S → ConvexMeasureNs1540 T π₂ S → ConvexMeasureNs1540 T π S)

def IsComplexAnalyticExistsPred42 : Prop :=
  ∀ (N ℓ : ℕ) (S : ArtinGaloisNs56 N ℓ) (π' π : ConvexMeasureNs1122 ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    CoreArithmeticLawsNs π' π → IsCoreArithmeticExistsPred34 π S Φ f → ∃ Φ' : π'.W N → ℂ, IsCoreArithmeticExistsPred34 π' S Φ' f

def IsTendstoEventuallyPred10 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (s : ℕ) (π' π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    IsCoreArithmeticPropPred16 T S s π A P → CoreArithmeticLawsNs π' π → ConvexMeasureNs1540 T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, IsCoreArithmeticPropPred16 T S s π' A P' ∧ ∀ᶠ m in PolynomialRingsNs2228, PolynomialRingsNs988 π' P' m = PolynomialRingsNs988 π P m

def IsTendstoExistsPred14 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ PolynomialRingsNs2228 (𝓝 0) →
      ∃ π' : ConvexMeasureNs1122 ℓ, CoreArithmeticLawsNs π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (ConvexMeasureNs1540 T π S → ConvexMeasureNs1540 T π' S)

def IsTendstoNormSumExistsPred : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : ConvexMeasureNs1122 ℓ, CoreArithmeticLawsNs π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (ConvexMeasureNs1540 T π S →
          (∀ C : ℝ, ArtinGaloisNs2186 S (fun m x => ∀ i,
            ‖c' m i * complexAnalyticDef_42 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          ConvexMeasureNs1540 T π' S)

def IsTendstoExistsPred8 : Prop :=
  ∀ (ℓ : ℕ) (π : ConvexMeasureNs1122 ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b PolynomialRingsNs2228 (𝓝 0) →
    ∃ π' : ConvexMeasureNs1122 ℓ, CoreArithmeticLawsNs π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def ConvexMeasureNs1122.tendstoDef_20 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) : ConvexMeasureNs1122 ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  coprime_ne_zero_lem_8 := fun m j => div_ne_zero (π.coprime_ne_zero_lem_8 m j) (hb m j)
  tendsto_eventually_lem_16 := val_fld_4140

def IsTendstoNormEventuallyPred2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b PolynomialRingsNs2228 (𝓝 0) →
    (∀ᶠ m in PolynomialRingsNs2228, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0),
      CoreArithmeticLawsNs (π.tendstoDef_20 b hb val_fld_4140) π ∧ (ConvexMeasureNs1540 T π S → ConvexMeasureNs1540 T (π.tendstoDef_20 b hb val_fld_4140) S)

def IsTendstoEqPred14 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    IsCoreArithmeticExistsPred364 T S f → IsCoreArithmeticExistsPred364 T S g → IsCoreArithmeticExistsPred364 T S (fun m x => f m x + g m x)

def IsTendstoEqPred10 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    IsCoreArithmeticExistsPred364 T S f → IsCoreArithmeticExistsPred364 T S g → IsCoreArithmeticExistsPred364 T S (fun m x => f m x * g m x)

def IsTendstoEqPred12 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), IsCoreArithmeticExistsPred364 T S f → IsCoreArithmeticExistsPred364 T S (fun m x => a m * f m x)

def IsTendstoDerivEqPred : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → IsCoreArithmeticExistsPred364 T S f → ∀ v : X N ℓ, IsCoreArithmeticExistsPred364 T S (fun m x => fderiv ℂ (f m) x v)

def IsTendstoEqPred16 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ S : ArtinGaloisNs56 N ℓ,
    IsCoreArithmeticExistsPred364 T S (fun _ _ => 1) ∧ ∀ i : Fin N, IsCoreArithmeticExistsPred364 T S (fun _ x => x.1 i)

def IsComplexAnalyticEqPred40 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : ArtinGaloisNs56 N ℓ) (f : ℕ → X N ℓ → ℂ),
    ArtinGaloisNs1778 S' S → IsCoreArithmeticExistsPred364 T S f → IsCoreArithmeticExistsPred364 T S' f

def IsTendstoFrequentlyPred : Prop :=
  IsComplexAnalyticEqPred250 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    ContainsSpecialLinear T S → Base T S → IsCoreArithmeticPropPred16 T S s π A P → IsCoreArithmeticExistsPred364 T S f →
    ArtinGaloisNs2186 S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x, f m y ≠ 0) →
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ (IsAbsSumEventuallyPred T S' ∨ TowerConstants T S' (s + 1))

def MatrixLinearNs1124 : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) PolynomialRingsNs2228 atTop) ∧
      (∀ᶠ m in PolynomialRingsNs2228, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) PolynomialRingsNs2228 atTop

def IsComplexAnalyticPropPred2 {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ CoreArithmeticNs818 A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (coreArithmeticDef_1900 N j))) =ᶠ[𝓝 0] fun _ => 0)

def IsComplexAnalyticExistsPred66 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), IsComplexAnalyticPropPred2 A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ CoreArithmeticNs818 A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def IsSumEventuallyPred14 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), IsComplexAnalyticPropPred2 A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ CoreArithmeticNs818 A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def IsMatrixLinearIffPred134 : Prop :=
  IsComplexAnalyticEqPred250 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    ContainsSpecialLinear T S → Base T S → IsCoreArithmeticPropPred16 T S s π A P → AnalyticAt ℂ Φ 0 → CoreArithmeticNs818 A s Φ →
    ArtinGaloisNs2186 S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ (IsAbsSumEventuallyPred T S' ∨ TowerConstants T S' (s + 1))

def IsComplexAnalyticEqPred16 : Prop := MatrixLinearNs1124 → IsComplexAnalyticExistsPred66 → IsSumEventuallyPred14 → IsMatrixLinearIffPred134 → IsComplexAnalyticEqPred250 → IsTendstoFrequentlyPred

def complexAnalyticDef_64 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def complexAnalyticDef_16 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (coreArithmeticDef_1900 N k), 0)

abbrev ComplexAnalyticStruct22 (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def complexAnalyticDef_126 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : ComplexAnalyticStruct22 N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (coreArithmeticDef_1900 N (s + k)), 0)) (fun k => (0, coreArithmeticDef_1900 ℓ k))

def complexAnalyticDef_74 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : ComplexAnalyticStruct22 N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def complexAnalyticDef_28 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (complexAnalyticDef_64 π P m j) y (complexAnalyticDef_16 A k)).det

def complexAnalyticDef_144 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : ComplexAnalyticStruct22 N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (complexAnalyticDef_126 A s i) fun k => complexAnalyticDef_16 A k))
      fun j => fderiv ℂ (complexAnalyticDef_64 π P m j) y (b.elim (complexAnalyticDef_126 A s i) fun k => complexAnalyticDef_16 A k)).det

def IsTendstoDerivInjEventuallyPred : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsCoreArithmeticPropPred16 T S s π A P →
    ArtinGaloisNs2186 S (fun m x => complexAnalyticDef_28 π A P m x ≠ 0 ∧
      ∃ Ψ : (ComplexAnalyticStruct22 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ PolynomialRingsNs988 π P m ∧ complexAnalyticDef_74 A s (Ψ y) = complexAnalyticDef_74 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : ComplexAnalyticStruct22 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * complexAnalyticDef_28 π A P m (Ψ y) =
            complexAnalyticDef_144 π A P h m i (Ψ y))

def IsTendstoEqPred : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsCoreArithmeticPropPred16 T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : ComplexAnalyticStruct22 N s ℓ), IsCoreArithmeticExistsPred364 T S (fun m => complexAnalyticDef_144 π A P (h m) m i)

def IsComplexAnalyticExistsPred54 {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def ArtinGaloisNs94 : Prop :=
  IsComplexAnalyticEqPred250 → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsCoreArithmeticPropPred16 T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → ArtinGaloisNs2186 S (IsComplexAnalyticExistsPred54 T J) →
      ∃ D : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def IsTendstoEqZeroPred : Prop :=
  IsComplexAnalyticEqPred250 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → ContainsSpecialLinear T S → Base T S → IsCoreArithmeticPropPred16 T S N π A P → False

def IsTendstoNormEventuallyPred4 : Prop :=
  IsComplexAnalyticEqPred250 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ContainsSpecialLinear T S → Base T S → IsCoreArithmeticPropPred16 T S N π A P →
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def IsTendstoInjExistsPred : Prop :=
  ∀ (N ℓ a h_step_hyp_39910 k : ℕ) (T : ℕ → ℝ), Tendsto T PolynomialRingsNs2228 atTop → ∀ S : ArtinGaloisNs56 N ℓ, ContainsSpecialLinear T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, IsCoreArithmeticExistsPred364 T S (f i)) → (∀ i, ArtinGaloisNs2186 S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ), h_step_hyp_39910 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → ArtinGaloisNs2186 S (IsComplexAnalyticExistsPred54 T J) →
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      (IsAbsSumEventuallyPred T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = h_step_hyp_39910 ∧ ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       ArtinGaloisNs2186 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ ArtinGaloisNs2186 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def WittSubspaceWeightNs6 : Prop :=
  IsComplexAnalyticEqPred250 → TendstoStruct4 → TendstoCardStruct → IsTendstoEventuallyPred4 → IsComplexAnalyticEqPred278 → IsComplexAnalyticExistsPred78 → IsComplexAnalyticExistsPred42 → IsTendstoEventuallyPred10 → IsTendstoExistsPred14 → IsTendstoNormSumExistsPred → IsTendstoExistsPred8 →
    IsTendstoEqPred14 → IsTendstoEqPred10 → IsTendstoEqPred12 → IsTendstoDerivEqPred → IsTendstoEqPred16 → IsComplexAnalyticEqPred40 → IsTendstoFrequentlyPred → IsTendstoDerivInjEventuallyPred → IsTendstoEqPred → ArtinGaloisNs94 → IsTendstoEqZeroPred → IsTendstoNormEventuallyPred4 → IsTendstoInjExistsPred

theorem complex_analytic_eq_lem_748 : IsComplexAnalyticEqPred40 := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_hyp_1824⟩ := hf
  exact ⟨π, Φ, fun C => core_arithmetic_prop_lem_3008 (hA C) hs, hΦ, γ, hγ, core_arithmetic_prop_lem_3008 h_mem_hyp_1824 hs⟩

theorem complex_analytic_eq_lem_714 : IsComplexAnalyticEqPred278 := by
  intro ℓ h_eq_hyp_9308 π' π ⟨R₁, hR₁, h_le_hyp_10952, h₁⟩ ⟨R₂, hR₂, h_lt_hyp_518, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [h_le_hyp_10952, h_lt_hyp_518], ?_⟩
  · exact AnalyticAt.comp (by rw [h_le_hyp_10952]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end TensorLiouvilleNs66.F
