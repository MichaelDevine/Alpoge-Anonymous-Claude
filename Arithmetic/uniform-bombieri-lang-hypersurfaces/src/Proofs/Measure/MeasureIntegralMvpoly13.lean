import Proofs.Measure.MeasureComplexFrequently

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def AuxNs4989 : Prop := ∀ (n : ℕ) (O : Set (AuxStruct22 n)) (h : AuxStruct22 n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : AuxStruct22 n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + aux_sym_1914 ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def AuxNs4035 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + aux_sym_1914 ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + aux_sym_1914 ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def mvpolyPolyComplexDef_21 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.AuxNs3221 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.AuxNs3221 f → U.AuxNs3221 g → U.AuxNs3221 (f + g) ∧ U.AuxNs3221 (f * g)) ∧
  (∀ f g, U.AuxNs3221 f → EqOn f g U.Ω → U.AuxNs3221 g) ∧
  ∀ f, U.AuxNs3221 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.aux_sym_124 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def mvpolyComplexNormDef_6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.mvpolyEvalDef_9 → (∀ i, U.AuxNs3221 (W i)) → (∀ x ∈ U.Ω, 0 < aux_sym_273 W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * aux_sym_273 W x

def complexAnalyticEventuallyDef_5 : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = aux_sym_273 f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def mvpolyDistNormDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (B : X → ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs670 B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.auxDef_2664 (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + aux_sym_1914 ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def aux_sym_335 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (h : X → ℂ), U.auxDef_10289 →
  U.AuxNs3221 h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.AuxNs3221 (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.AuxNs3221 (f i)) → U.Indep f h → U.AuxNs3221 g → U.AuxNs3221 g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def complexDerivDef_21 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (f : X → ℂ), U.mvpolyEvalDef_9 →
  U.AuxNs3221 f → ∃ D : Fin n → X → ℂ, (∀ j, U.AuxNs3221 (D j)) ∧ ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def aux_sym_23 {X : Type} {n : ℕ} (U V : aux_sym_2191 X n) : aux_sym_2191 X n := ⟨V.Ω, U.p, U.Δ⟩

def complexDef_39 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X n) (J : X → ℂ), U.auxDef_10289 →
  U.auxDef_8378 V J → V.auxDef_10289 ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.AuxNs151 π d → V.AuxNs151 π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((aux_sym_23 U V).pull π).aux_sym_8435 f ↔ (V.pull π).aux_sym_8435 f) ∧
      ∀ f, (U.pull π).AuxNs3221 f → (V.pull π).AuxNs3221 f

def complexContinuousNormDef_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X n) (J : X → ℂ), U.auxDef_10289 →
  U.auxDef_8378 V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.aux_sym_127 g = U.aux_sym_127 fun x => ‖J x‖ₑ ^ 2 * g x

def AuxNs2580 : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (complexNormDef_42 (e i) r) ∧
      ∀ s ∈ complexNormDef_42 (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ complexNormDef_42 (e z.1) r ∧ σ z.1 z.2 = x

def integralComplexDerivDef_9 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.aux_sym_127 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in complexNormDef_42 (e i) (r / 2), g (σ i s) * ‖deriv (complexOptionDef_17 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def mvpolyComplexContinuousDef_2 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, complexEventuallyNhdsDef_13 (σ i) φ (a i)) → C.auxDef_8461 φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.aux_sym_377

def auxDef_10563 : Prop := AuxStruct341 → integralComplexDerivDef_13 → AuxNs4989

def auxDef_2717 : Prop := AuxStruct341 → integralComplexDerivDef_13

def auxDef_4587 : Prop := AuxNs4989 → mvpolyComplexDerivDef_4

def auxDef_10564 : Prop := mvpolyComplexDerivDef_4 → AuxNs1467

def auxDef_1538 : Prop := mvpolyComplexDerivDef_4 → AuxNs6112

def auxDef_8650 : Prop := AuxStruct341 → AuxNs4989 → integralComplexDerivDef_13 → Liouville

def auxDef_11452 : Prop := mvpolyComplexDerivDef_4 → Liouville → mvpolyPolyComplexDef_21

def auxDef_1340 : Prop := mvpolyComplexDerivDef_4 → Liouville → mvpolyPolyComplexDef_21 → mvpolyComplexNormDef_6

def auxDef_13339 : Prop := mvpolyComplexDerivDef_4 → mvpolyPolyComplexDef_21 → mvpolyComplexNormDef_6 → mvpolyPolyComplexDef_9

def auxDef_8344 : Prop := AuxNs4989 → mvpolyComplexDerivDef_4 → auxDef_13762

def auxDef_4508 : Prop := auxDef_13762 → auxDef_10499

def auxDef_7636 : Prop := mvpolyComplexDerivDef_4 → complexAnalyticEventuallyDef_5 → mvpolyComplexDistDef

def auxDef_5862 : Prop := AuxStruct341 → mvpolyComplexDerivDef_4 → AuxNs4035 → mvpolyComplexNormDef_6 → mvpolyDistNormDef

def auxDef_3061 : Prop := AuxStruct341 → mvpolyComplexDerivDef_4 → AuxNs4035 → mvpolyDistNormDef → mvpolyEvalDef_2

def auxDef_5235 : Prop := AuxStruct341 → mvpolyComplexDerivDef_4 → submoduleComplexDef_8

def auxDef_8753 : Prop := mvpolyComplexDerivDef_4 → AuxNs1467 → mvpolyPolyComplexDef_9 → mvpolyComplexDistDef → mvpolyEvalDef_2 → submoduleComplexDef_8 → submoduleComplexDef_27

def auxDef_1979 : Prop := mvpolyComplexDerivDef_4 → mvpolyPolyComplexDef_21 → aux_sym_335

def auxDef_7857 : Prop := AuxStruct341 → mvpolyComplexDerivDef_4 → AuxNs4035 → complexDerivDef_21

def auxDef_4964 : Prop := AuxStruct341 → AuxNs4989 → mvpolyComplexDerivDef_4 → AuxNs6112 → mvpolyPolyComplexDef_9 → complexDef_39

def auxDef_10517 : Prop := mvpolyComplexDerivDef_4 → AuxNs1467 → complexDef_39 → complexContinuousNormDef_4

def auxDef_4209 : Prop := mvpolyComplexDerivDef_4 → AuxNs1467 → AuxNs6112 → integralComplexDerivDef_13 → complexDef_39 → complexContinuousNormDef_4 → auxDef_12298

def auxDef_4898 : Prop := AuxStruct341 → mvpolyComplexDerivDef_4 → mvpolyPolyComplexDef_9 → aux_sym_335 → complexDerivDef_21 → complexDef_607

def auxDef_10713 : Prop := mvpolyComplexDerivDef_4 → mvpolyPolyComplexDef_9 → aux_sym_335 → complexDef_607 → auxDef_12150

def auxDef_8989 : Prop := AuxNs2580 → complexOptionDef_16

def auxDef_1478 : Prop := mvpolyComplexDerivDef_4 → AuxNs1467 → integralComplexDerivDef_9

def auxDef_11654 : Prop := mvpolyComplexDerivDef_4 → mvpolyComplexContinuousDef_2

def auxDef_11774 : Prop := mvpolyComplexDerivDef_4 → integralComplexDerivDef_9 → mvpolyComplexContinuousDef_2 → integralMvpolyComplexDef

def auxDef_13532 : Prop := mvpolyComplexDerivDef_4 → AuxNs6112 → mvpolyPolyComplexDef_9 → complexOptionDef_16 → integralMvpolyComplexDef → aux_decl_653

structure AuxNs5867 : Prop where
  aux_sym_10411 : AuxNs4035
  fld_845 : complexAnalyticEventuallyDef_5
  fld_429 : AuxNs2580
  aux_sym_7210 : auxDef_10563
  aux_sym_4003 : auxDef_2717
  aux_sym_4492 : auxDef_4587
  aux_sym_7687 : auxDef_10564
  aux_sym_3304 : auxDef_1538
  liouville : auxDef_8650
  fld_454 : auxDef_11452
  fld_1896 : auxDef_1340
  fld_999 : auxDef_13339
  aux_sym_854 : auxDef_8344
  fld_260 : auxDef_4508
  bernstein : auxDef_7636
  oscillation : auxDef_5862
  pointwise : auxDef_3061
  fld_218 : auxDef_5235
  fld_1041 : auxDef_8753
  aux_sym_4310 : auxDef_1979
  aux_sym_10484 : auxDef_7857
  fld_1902 : auxDef_4964
  fld_597 : auxDef_10517
  aux_sym_7914 : auxDef_4209
  fld_1417 : auxDef_4898
  aux_sym_3263 : auxDef_10713
  fld_2203 : auxDef_8989
  fld_1649 : auxDef_1478
  fld_210 : auxDef_11654
  fld_1389 : auxDef_11774
  fld_570 : auxDef_13532

theorem AuxNs5867.aux_sym_8186 (s : AuxNs5867) (k : AuxStruct341) : AuxNs263 := by
  have rem := s.aux_sym_4003 k
  have aux_sym_9445 := s.aux_sym_7210 k rem
  have sh := s.aux_sym_4492 aux_sym_9445
  have aux_sym_9440 := s.aux_sym_7687 sh
  have co := s.aux_sym_3304 sh
  have li := s.liouville k aux_sym_9445 rem
  have aux_sym_1372 := s.fld_454 sh li
  have fl := s.fld_1896 sh li aux_sym_1372
  have aux_sym_1403 := s.fld_999 sh aux_sym_1372 fl
  have sl := s.aux_sym_854 aux_sym_9445 sh
  have be := s.bernstein sh s.fld_845
  have aux_sym_9569 := s.pointwise k sh s.aux_sym_10411 (s.oscillation k sh s.aux_sym_10411 fl)
  have aux_sym_641 := s.fld_218 k sh
  have al := s.aux_sym_4310 sh aux_sym_1372
  have ch := s.fld_1902 k aux_sym_9445 sh co aux_sym_1403
  have re := s.fld_1417 k sh aux_sym_1403 al (s.aux_sym_10484 k sh s.aux_sym_10411)
  have en := s.fld_2203 s.fld_429
  have el := s.fld_1389 sh (s.fld_1649 sh aux_sym_9440) (s.fld_210 sh)
  exact ⟨k, sh, aux_sym_9440, co, sl, s.fld_260 sl, rem, aux_sym_1403, be, aux_sym_9569, s.fld_1041 sh aux_sym_9440 aux_sym_1403 be aux_sym_9569 aux_sym_641,
    s.aux_sym_7914 sh aux_sym_9440 co rem ch (s.fld_597 sh aux_sym_9440 ch), re, s.aux_sym_3263 sh aux_sym_1403 al re, en, el,
    s.fld_570 sh co aux_sym_1403 en el, aux_sym_641⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
