import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F

noncomputable section

open Filter Topology

abbrev PolynomialRingsNs2228 : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev CoreArithmeticStruct102 (α : Type) : Type := ℕ → Finset α

abbrev ArtinGaloisNs56 (N ℓ : ℕ) : Type := CoreArithmeticStruct102 (X N ℓ)

def complexAnalyticDef_42 (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def MatrixLinearNs1324 (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def ArtinGaloisNs2186 {α : Type} (S : CoreArithmeticStruct102 α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, P m x

def ContainsSpecialLinear {α : Type} (T : ℕ → ℝ) (S : CoreArithmeticStruct102 α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in PolynomialRingsNs2228, T m ^ η ≤ ((S m).card : ℝ)

def ArtinGaloisNs1778 {α : Type} (S' S : CoreArithmeticStruct102 α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ArtinGaloisNs2186 S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure ConvexMeasureNs1122 (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  coprime_ne_zero_lem_8 : ∀ m j, c m j ≠ 0
  tendsto_eventually_lem_16 : Tendsto lam PolynomialRingsNs2228 (𝓝 0)

def ConvexMeasureNs1122.nu_2 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * complexAnalyticDef_42 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev ConvexMeasureNs1122.W {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def ConvexMeasureNs1122.arg {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.nu_2 m x.2, x.1)

def ConvexMeasureNs1540 {N ℓ : ℕ} (T : ℕ → ℝ) (π : ConvexMeasureNs1122 ℓ) (S : ArtinGaloisNs56 N ℓ) : Prop :=
  ∀ C : ℝ, ArtinGaloisNs2186 S (fun m x => ‖π.nu_2 m x.2‖ ≤ T m ^ (-C))

def CoreArithmeticLawsNs {ℓ : ℕ} (π' π : ConvexMeasureNs1122 ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in PolynomialRingsNs2228, ∀ E : Fin ℓ → ℂ, (π.lam m, π.nu_2 m E) = R (π'.lam m, π'.nu_2 m E)

def IsCoreArithmeticExistsPred34 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (S : ArtinGaloisNs56 N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    ArtinGaloisNs2186 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def IsCoreArithmeticExistsPred364 {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : ConvexMeasureNs1122 ℓ) (Φ : π.W N → ℂ), ConvexMeasureNs1540 T π S ∧ IsCoreArithmeticExistsPred34 π S Φ f

def IsCoreArithmeticLtPred56 {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def coreArithmeticDef_1900 (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def CoreArithmeticNs818 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (IsCoreArithmeticLtPred56 j (A w.2.2)))

def IsCoreArithmeticPropPred16 {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (s : ℕ) (π : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ ConvexMeasureNs1540 T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ CoreArithmeticNs818 A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (coreArithmeticDef_1900 N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      ArtinGaloisNs2186 S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (coreArithmeticDef_1900 N j)) ≠ 0)

def TowerConstants {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (s : ℕ) : Prop :=
  ∃ (π : ConvexMeasureNs1122 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), IsCoreArithmeticPropPred16 T S s π A P

def PolynomialRingsNs988 {N ℓ s : ℕ} (π : ConvexMeasureNs1122 ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def IsAbsSumEventuallyPred {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in PolynomialRingsNs2228, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ MatrixLinearNs1324 T m

theorem core_arithmetic_eq_lem_5312 {α : Type} (S : CoreArithmeticStruct102 α) : ArtinGaloisNs1778 S S := fun _ => subset_rfl

theorem combinatorics_graph_eq_lem_1574 {α : Type} {S : CoreArithmeticStruct102 α} {P Q : ℕ → α → Prop} (h : ArtinGaloisNs2186 S P)
    (hPQ : ∀ m x, P m x → Q m x) : ArtinGaloisNs2186 S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem core_arithmetic_prop_lem_3008 {α : Type} {S S' : CoreArithmeticStruct102 α} {P : ℕ → α → Prop} (h : ArtinGaloisNs2186 S P) (hs : ArtinGaloisNs1778 S' S) :
    ArtinGaloisNs2186 S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem core_arithmetic_eq_of_tendsto_lem_8 {α : Type} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) :
    ¬ ContainsSpecialLinear T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in PolynomialRingsNs2228, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end TensorLiouvilleNs66.F
