module
public import Proofs.Weierstrass.MeasureIntegralWeierstrass2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def aux_sym_9510 (M : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two]⟩

def complexEventuallyNhdsDef_15 (w : ℍ → ℂ) : Prop :=
  ∃ (u : ℂ → ℂ) (b : ℕ → ℤ), MeromorphicOn u (Metric.ball 0 1) ∧
    (∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ)) ∧
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (u q)

def complexLogDef_2 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → complexEventuallyNhdsDef_15 w →
    (∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def AuxNs1130 : Prop :=
  ∀ (M e : ℕ) (Y S K : ℝ) (G : ℂ → ℂ), 1 ≤ M → 0 < Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) → 1 ≤ K →
    AnalyticOnNhd ℂ G (Metric.closedBall 0 (exp (-2 * π * Y))) → 1 ≤ ‖G 0‖ →
    (∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ S) →
    (∀ τ : ℍ, τ.im = Y → |M * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖) →
      2 * π * e * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤ log S + 2 * Y * log K

def AuxNs6108 : Prop :=
  ∀ (ι : Type) [Fintype ι] (e : ℕ) (S : ℝ) (a : ι → PowerSeries ℤ) (B : PowerSeries ℂ), 1 ≤ e →
    2 * e ≤ Fintype.card ι → 1 ≤ S → PowerSeries.constantCoeff B = 1 →
    (∀ i, ∀ j < e, ‖PowerSeries.coeff j (B * (a i).map (Int.castRingHom ℂ))‖ ≤ S) →
      ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ 3 * Fintype.card ι * S) ∧
        ∀ j < e, PowerSeries.coeff j (∑ i, c i • a i) = 0

def AuxNs6286 : Prop :=
  ∃ (C : ℝ) (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def AuxNs5115 : Prop :=
  ∀ (u : ℂ → ℂ) (r : ℝ), MeromorphicOn u (Metric.ball 0 1) → AnalyticAt ℂ u 0 → r < 1 →
    ∃ (B : Polynomial ℂ) (A : ℂ → ℂ), B.eval 0 = 1 ∧ AnalyticOnNhd ℂ A (Metric.closedBall 0 r) ∧
      ∀ q : ℂ, ‖q‖ ≤ r → B.eval q ≠ 0 → A q = B.eval q * u q

def AuxNs579 : Prop :=
  ∀ (w : ℍ → ℂ) (m k : ℕ) (γ : Fin m → SL(2, ℤ)) (P : Fin m → ℍ → ℂ),
    (∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) = ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ k * P i τ) →
    ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
    {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}.Countable → ¬ {τ : ℍ | ∀ i, P i τ = 0}.Countable

def AuxNs4400 : Prop :=
  AuxNs1130 → AuxNs6108 → AuxNs6286 → AuxNs5115 → AuxNs579 → complexLogDef_2

def complexLogCardDef : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → complexEventuallyNhdsDef_15 w → complexEventuallyNhdsDef_15 w' →
    (∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) → (∀ τ : ℍ, w' (aux_sym_9510 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def AuxNs4070 : Prop := complexLogDef_2 → complexLogCardDef

noncomputable def complexSumDef_20 (M : ℕ) (τ : ℍ) : ℂ :=
  ∑' v : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}, EisensteinSeries.eisSummand 4 v τ

def AuxNs3462 : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ M : ℕ, 5 ≤ M → ∃ b : ℕ → ℤ, ∀ τ : ℍ,
    HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (κ * complexSumDef_20 M τ)

def AuxNs2990 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∀ γ : SL(2, ℤ),
    complexSumDef_20 M ∣[(4 : ℤ)] γ = complexSumDef_20 M ↔ γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M

def complexDef_518 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ w : ℍ → ℂ, complexEventuallyNhdsDef_15 w ∧ (∀ γ ∈ Gamma1 M, ∀ τ, w (γ • τ) = w τ) ∧
    ∀ γ : SL(2, ℤ), γ ∉ Gamma1 M → -γ ∉ Gamma1 M → {τ : ℍ | w (γ • τ) = w τ}.Countable

def AuxNs4204 : Prop := AuxNs3462 → AuxNs2990 → complexDef_518

def aux_sym_6337 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ s : Finset SL(2, ℤ), M ^ 2 ≤ 8 * s.card ∧
    ∀ σ ∈ s, ∀ σ' ∈ s, (σ * σ'⁻¹ ∈ Gamma1 M ∨ -(σ * σ'⁻¹) ∈ Gamma1 M) → σ = σ'

def aux_sym_8694 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), Meromorphic (weierstrassComplexDef_5 W L) ∧
    (∀ l ∈ L.lattice, ∀ z, weierstrassComplexDef_5 W L (z + l) = weierstrassComplexDef_5 W L z) ∧
    ∀ l ∉ L.lattice, {z | weierstrassComplexDef_5 W L (z + l) = weierstrassComplexDef_5 W L z}.Countable

def weierstrassComplexLogDef_6 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    weierstrassPrimeDef_23 W a → AuxNs4803 f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, aux_sym_10246 a (δ i • I) - aux_sym_10246 a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def AuxNs3588 : Prop :=
  complexLogCardDef → complexDef_518 → aux_sym_6337 → aux_sym_8694 → weierstrassComplexEventuallyDef_2 → AuxNs1700 →
    weierstrassComplexLogDef_6

def AuxNs5680 : Prop := weierstrassComplexLogDef_6 → weierstrassDef_49 → AuxNs1700 → weierstrassComplexLogDef_5

end AuxNs3019
