import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

structure aux_sym_2191 (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → AuxStruct22 n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def aux_sym_273 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := aux_sym_1914 fun i => W i x

namespace aux_sym_2191
variable {X X' : Type} {n : ℕ} (U : aux_sym_2191 X n)

def aux_sym_124 (ξ : AuxStruct22 n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def aux_sym_377 : ℕ := ⨆ ξ, (U.aux_sym_124 ξ).ncard

def α (x : X) : ℝ := Real.log (1 + aux_sym_1914 (U.p x))

def aux_sym_127 (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.aux_sym_124 ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : aux_sym_2191 X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def aux_decl_192 {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (aux_sym_273 g x) ^ (-c) * ENNReal.ofReal ((1 + aux_sym_1914 (U.p x)) ^ m)⁻¹

def slice (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1)) : aux_sym_2191 X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def aux_sym_215 (U : aux_sym_2191 X (n + 1)) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1)) : aux_sym_2191 X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def auxDef_8461 (C : aux_sym_2191 X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : AuxStruct22 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.aux_sym_124 s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + aux_sym_1914 s)| ≤ c

def aux_sym_327 (C : aux_sym_2191 X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.auxDef_8461 φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def mvpolyEvalDef_9 : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.aux_sym_124 ξ).Finite

def auxDef_10289 : Prop := U.mvpolyEvalDef_9 ∧ IsConnected U.Ω

def AuxNs151 (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def auxDef_2664 (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def aux_sym_8435 (f : X → ℂ) : Prop := ∀ O σ, U.auxDef_2664 O σ → DifferentiableOn ℂ (f ∘ σ) O

def AuxNs3221 (f : X → ℂ) : Prop := U.aux_sym_8435 f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def aux_decl_58 (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.aux_sym_8435 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def aux_decl_76 (φ : X → ℝ) : Set (X → ℂ) := U.aux_decl_58 fun x => ENNReal.ofReal (Real.exp (-φ x))

def aux_decl_379 (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.aux_sym_8435 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def AuxNs670 (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.AuxNs3221 (W i)) ∧
  ∀ x ∈ U.Ω, 0 < aux_sym_273 W x ∧ B x = Real.log (aux_sym_273 W x)

def AuxNs179 (φ : X → ℝ) : Prop := ∃ B B', U.AuxNs670 B ∧ U.AuxNs670 B' ∧ φ = B - B'

def AuxNs627 (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.AuxNs670 B}

def aux_sym_7037 (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.aux_decl_379 ((k : ℝ) • β), h ≠ 0

def aux_sym_10069 (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def auxDef_8378 (V : aux_sym_2191 X n) (J : X → ℂ) : Prop := V.mvpolyEvalDef_9 ∧ V.Ω.Nonempty ∧
  (∃ h, U.AuxNs3221 h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.AuxNs3221 f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.AuxNs3221 f → V.AuxNs3221 f) ∧ V.AuxNs3221 J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def aux_sym_2928 (C : aux_sym_2191 X 1) : ℤ := dim (C.aux_decl_76 C.α) - C.aux_sym_377

end aux_sym_2191

def aux_sym_51 : (n : ℕ) → Filter (AuxStruct22 (n + 1) × AuxStruct22 (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (AuxStruct22 (n + 2)))).bind fun a => (aux_sym_51 n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure AuxNs1691 (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → AuxStruct22 d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] AuxNs1691.top

variable {X X' : Type} {n d : ℕ}

abbrev AuxNs1691.Over (E : AuxNs1691 d) (y : X → AuxStruct22 d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def AuxNs1691.proj (E : AuxNs1691 d) (y : X → AuxStruct22 d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def aux_sym_2191.continuousDef_25 (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.AuxNs3221 fun x => y x i

def continuousDef_19 (y : X → AuxStruct22 d) (π : X' → X) : Prop := ∃ (E : AuxNs1691 d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def aux_sym_18 (y : X → AuxStruct22 d) (x : X) : ℝ := Real.log (aux_sym_1914 (y x))

def aux_sym_153 (y : X → AuxStruct22 d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (aux_sym_18 y x - Real.log (‖y x i - y x j‖ ^ 2))

end aux_sym_5167.aux_sym_7962
