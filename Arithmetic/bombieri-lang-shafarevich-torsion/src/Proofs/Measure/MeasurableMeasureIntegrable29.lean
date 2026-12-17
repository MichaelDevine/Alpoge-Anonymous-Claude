import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev AuxNs120 := ℂ ≃+* ℂ
instance : MeasurableSpace AuxNs120 := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev aux_sym_360 (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure AuxNs120) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : AuxNs120, Real.log ‖τ ∘ x‖ ∂P
structure AuxStruct122 where
  P : Measure AuxNs120
  aux_sym_10912 : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : AuxNs120 => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev AuxStruct122.h (A : AuxStruct122) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def AuxStruct122.aux_sym_5787 (A : AuxStruct122) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure aux_sym_6599 extends AuxStruct122 where
  aux_sym_9307 : toAuxStruct122.aux_sym_5787

section aux_sym_4681
variable {ι κ κ' : Type}
def aux_sym_1908 (p : Ideal (aux_sym_360 ι)) : Set (ι → ℂ) := {x | p ≤ aux_sym_10583.aux_sym_407 ℂ x}
def ev (s : κ → aux_sym_360 ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def aux_sym_8248 (τ : AuxNs120) (s : κ → aux_sym_360 ι) : κ → aux_sym_360 ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def mvpolyIdealRingHomDef_16 (τ : AuxNs120) (p : Ideal (aux_sym_360 ι)) : Ideal (aux_sym_360 ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : aux_sym_360 ι →+* aux_sym_360 ι)
def gen (p : Ideal (aux_sym_360 ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ aux_sym_1908 p | eval x g ≠ 0}
def aux_sym_384 (p : Ideal (aux_sym_360 ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (aux_sym_360 ι ⧸ p) = r
abbrev aux_sym_5898 (p : Ideal (aux_sym_360 ι)) := Submodule ℂ (aux_sym_360 ι ⧸ p)
def aux_sym_251 (p : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) : aux_sym_5898 p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (aux_sym_360 ι)} (B L : aux_sym_5898 p) : Prop := ∃ (g : aux_sym_360 ι ⧸ p) (N : aux_sym_5898 p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def aux_sym_3151 (ι : Type) : Option ι → aux_sym_360 ι := fun o => o.elim 1 X
def aux_sym_6058 (p : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) : Prop := ∃ m, Sub (aux_sym_251 p (aux_sym_3151 ι)) (aux_sym_251 p s ^ (m + 1))
def AuxNs5324 {p : Ideal (aux_sym_360 ι)} (L : aux_sym_5898 p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : aux_sym_5898 p, b₀.FG ∧ ∀ b : aux_sym_5898 p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def aux_sym_304 {r : ℕ} (p : Ideal (aux_sym_360 ι)) (q : Fin (r + 1) → aux_sym_360 ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ aux_sym_1908 p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def aux_sym_6687 {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def measurableMeasureIntegralDef_7 {r : ℕ} (p : Ideal (aux_sym_360 ι)) (q : Fin (r + 1) → aux_sym_360 ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ aux_sym_304 p q t).encard ∂ν
structure AuxNs790 (ι : Type) where
  n : ℕ
  a : Fin n → aux_sym_360 ι
  b : Fin n → aux_sym_360 ι
  t : NNReal
def AuxNs790.at (ψ : AuxNs790 ι) (τ : AuxNs120) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (aux_sym_8248 τ ψ.a) z‖ ‖ev (aux_sym_8248 τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (aux_sym_8248 τ ψ.a) z‖) ‖ev (aux_sym_8248 τ ψ.b) z‖)
def aux_sym_7418 (χ : AuxNs120 → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev aux_sym_7172 (ι : Type) := AuxNs120 → Measure (ι → ℂ)
variable (A : aux_sym_6599)
def aux_sym_7172.AuxNs149 (p : Ideal (aux_sym_360 ι)) (m : aux_sym_7172 ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p))ᶜ = 0) ∧
  (∀ ψ : AuxNs790 ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def aux_sym_10411 (m : aux_sym_7172 ι) (χ : AuxNs120 → ℝ) (ψ : AuxNs790 ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def aux_sym_5257 [Fintype κ] (p : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) (η : ℝ) (m : aux_sym_7172 ι) : Prop := m.AuxNs149 A p ∧
  ∀ n (χ : Fin n → AuxNs120 → ℝ) (ψ : Fin n → AuxNs790 ι), (∀ i, aux_sym_7418 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, aux_sym_10411 A m (χ i) (ψ i) y
def idealComplexTendstoDef (p : Ideal (aux_sym_360 ι)) (𝓕 : Filter (ι → ℂ)) (μ : aux_sym_7172 ι) : Prop := μ.AuxNs149 A p ∧ ∀ χ ψ, aux_sym_7418 χ → Tendsto (aux_sym_10411 A μ χ ψ) 𝓕 (𝓝 0)
end aux_sym_4681

structure aux_sym_10149 (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (aux_sym_360 κ)
  F : κ → aux_sym_360 κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ aux_sym_1908 J, ∀ c : ℂ, c • x ∈ aux_sym_1908 J
  maps : Set.MapsTo (ev F) (aux_sym_1908 J) (aux_sym_1908 J)
  nz : ∀ x ∈ aux_sym_1908 J, ev F x = 0 → x = 0
attribute [instance] aux_sym_10149.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : aux_sym_6599)
def aux_sym_260 (C : aux_sym_10149 d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def aux_sym_8744 {κ : Type} [Fintype κ] (F : κ → aux_sym_360 κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def aux_sym_10149.AuxStruct28 (C : aux_sym_10149 d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (aux_sym_360 ι)) (C : I → aux_sym_10149 d) (s : ∀ i, (C i).κ → aux_sym_360 ι)
def aux_sym_7508 : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (aux_sym_1908 p) (aux_sym_1908 (C i).J) ∧ ∃ k, s i k ∉ p
def aux_sym_10448 : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => aux_sym_260 A (C i) (ev (s i) x)) (𝓝 0)
def aux_sym_4751 (l : ℕ) : (∀ i, (C i).κ) → aux_sym_360 ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def complexDef_576 [Fintype ι] (τ : AuxNs120) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ mvpolyIdealRingHomDef_16 τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) ∧ ∀ i, ev (aux_sym_8248 τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → aux_sym_360 ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, measurableMeasureIntegralDef_7 (mvpolyIdealRingHomDef_16 τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ aux_sym_6058 (mvpolyIdealRingHomDef_16 τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p),
        ‖ev (aux_sym_8248 τ (aux_sym_4751 C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (aux_sym_8248 τ (aux_sym_4751 C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, aux_sym_8744 (aux_sym_8248 τ (C i).F) d (ev (aux_sym_8248 τ (s i)) (γ z))) atTop D
def aux_sym_270 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  aux_sym_7508 (aux_sym_10583.aux_sym_407 ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (aux_sym_10448 A (aux_sym_10583.aux_sym_407 ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def AuxNs282 (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def aux_sym_181 (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def idealSubfieldComplexDef {ι : Type} (c : Finset ℂ) (p : Ideal (aux_sym_360 ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def auxDef_8334 (P : ∀ (ι : Type) [Fintype ι], Ideal (aux_sym_360 ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, aux_sym_384 p r → P ι p r

def aux_sym_7961 : Prop := ∀ (B : Type) (P : aux_sym_360 B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def auxDef_10730 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def measurableMeasureComplexDef {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def auxDef_13956 : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  measurableMeasureComplexDef μ σ → ∃ σ' : L → Ω → ℂ, measurableMeasureComplexDef μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def measurableMeasureComplexDef_2 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), measurableMeasureComplexDef μ σ →
  ∃ P : Measure AuxNs120, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def integrableIntegralMatrixDef : Prop := ∀ (A : AuxStruct122) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : AuxNs120 => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : AuxNs120, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : AuxNs120, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def AuxNs5604 {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def auxDef_6416 : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), AuxNs5604 v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  aux_sym_734 : AuxNs5604 v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  aux_sym_10912 : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : measurableMeasureComplexDef μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  aux_sym_9307 : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def intermediateFieldMvpolyComplexDef_4 : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def auxDef_369 : Prop := aux_sym_7961 → auxDef_6416 → intermediateFieldMvpolyComplexDef_4 → Nonempty Base
def auxDef_9628 : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure AuxNs120, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def polySubmoduleAlgHomDef : Prop := auxDef_10730 → auxDef_9628 → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def measureIntegrableAlgHomDef : Prop := auxDef_13956 → measurableMeasureComplexDef_2 → auxDef_9628 → ∀ b : Base, ∃ P : Measure AuxNs120, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : AuxNs120 => Real.log ‖τ a‖) P
def aux_sym_7717 : Prop := integrableIntegralMatrixDef → ∀ (A : AuxStruct122) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : AuxNs120, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def intermediateFieldAlgHomComplexDef : Prop := integrableIntegralMatrixDef → ∀ (A : AuxStruct122) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.aux_sym_5787
def complexDef_108 : Prop := ∃ A : aux_sym_6599, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def auxDef_10630 : Prop := Nonempty Base → auxDef_10730 → auxDef_13956 → measurableMeasureComplexDef_2 → auxDef_9628 → integrableIntegralMatrixDef → polySubmoduleAlgHomDef → measureIntegrableAlgHomDef → aux_sym_7717 → intermediateFieldAlgHomComplexDef → complexDef_108
def complexDef_215 : Prop := ∀ (A : aux_sym_6599) (τ : AuxNs120), ∃ A' : aux_sym_6599, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def AuxNs3028 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → aux_sym_360 ι) (g : aux_sym_360 ι), aeval y g ≠ 0 →
  (gen (aux_sym_10583.aux_sym_407 ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (aux_sym_10583.aux_sym_407 ℂ y)) = gen (aux_sym_10583.aux_sym_407 ℂ fun k => aeval y (a k) / aeval y g)
def auxDef_10264 : Prop := auxDef_8334 fun ι _ p r => (∀ B L M : aux_sym_5898 p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → aux_sym_360 ι), aux_sym_10583.aux_sym_407 ℂ y = p → (∃ k, s k ∉ p) →
    (aux_sym_6058 p s ↔ aux_sym_10583.aux_sym_79 ℂ (aux_sym_10583.aux_sym_138 fun k => aeval y (s k)) = r) ∧ (aux_sym_6058 p s → ∀ B : aux_sym_5898 p, B.FG → ∃ m, Sub B (aux_sym_251 p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → aux_sym_360 ι) (j : ℕ), aux_sym_6058 p s' → aux_sym_10583.aux_sym_79 ℂ (aux_sym_10583.aux_sym_138 fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, AuxNs5324 (aux_sym_251 p s' * aux_sym_251 p s ^ b) r δ → c * b ^ j ≤ δ
def aux_sym_8611 : Prop := auxDef_8334 fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, aux_sym_251 p s ^ (n + 1) ≤ (aux_sym_251 p fun i => ∑ k, (a i k + ζ i k) • s k) * aux_sym_251 p s ^ n
def auxDef_4962 : Prop := auxDef_8334 fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι), aux_sym_6058 p s → ∃ δ, AuxNs5324 (aux_sym_251 p s) r δ) ∧ ∀ (L L' : aux_sym_5898 p) δ, L.FG → L'.FG →
  AuxNs5324 L r δ → (∀ a > 0, AuxNs5324 (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → AuxNs5324 L' r δ) ∧ ∀ δ', AuxNs5324 L' r δ' → Sub L L' → δ ≤ δ'
def AuxNs3165 : Prop := auxDef_8334 fun ι _ p r => ∀ (q : Fin (r + 1) → aux_sym_360 ι) δ, aux_sym_6058 p q → AuxNs5324 (aux_sym_251 p q) r δ →
  (∀ g ∉ p, ∃ w : aux_sym_360 (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = aux_sym_304 p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, aux_sym_6687 ν c → ∃! m, measurableMeasureIntegralDef_7 p q ν δ m
def ringHomComplexDef_57 : Prop := auxDef_8334 fun ι _ p r => ∀ τ, aux_sym_384 (mvpolyIdealRingHomDef_16 τ p) r ∧ (∀ g : aux_sym_360 ι, map (τ : ℂ →+* ℂ) g ∈ mvpolyIdealRingHomDef_16 τ p ↔ g ∈ p) ∧ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) = (τ ∘ ·) '' aux_sym_1908 p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) δ, (aux_sym_6058 p s → aux_sym_6058 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ s)) ∧ (AuxNs5324 (aux_sym_251 p s) r δ → AuxNs5324 (aux_sym_251 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ s)) r δ)
def auxDef_3463 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → aux_sym_360 ι) (p I : Ideal (aux_sym_360 ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, AuxNs282 {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def aux_sym_6091 : Prop := ∀ (A : aux_sym_6599) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (aux_sym_360 ι)) (b : κ → aux_sym_360 ι) (s : κ' → aux_sym_360 ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (aux_sym_251 p b) (aux_sym_251 p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def aux_decl_241 : Prop := ∀ d (C : aux_sym_10149 d), 2 ≤ d → (∀ A : aux_sym_6599, ∃ c, ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * aux_sym_260 A C x| ≤ c) ∧
    (aux_sym_260 A C x = 0 ↔ C.AuxStruct28 x)) ∧ (∃ c, ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * aux_sym_8744 C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (aux_sym_360 ι)) (s : C.κ → aux_sym_360 ι), p.IsPrime → Set.MapsTo (ev s) (aux_sym_1908 p) (aux_sym_1908 C.J) → Finite ι →
    Sub (aux_sym_251 p s ^ d) (aux_sym_251 p fun k => bind₁ s (C.F k))
def auxDef_3486 : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : aux_sym_6599) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (aux_sym_360 ι)) (s : κ → aux_sym_360 ι) (l : Fin 2 → aux_sym_360 ι) (u v : ℕ) (η H : ℝ),
  aux_sym_384 p r → aux_sym_6058 p s → l 0 ∉ p → 0 < u → 0 < v → Sub (aux_sym_251 p l ^ v) (aux_sym_251 p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def complexDef_23 : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def aux_sym_672 : Prop := ∀ (ι : Type) (p : Ideal (aux_sym_360 ι)) (ρ k J : ℕ) (β : Fin ρ → aux_sym_360 ι) (ψ : AuxNs790 ι) (x y : Fin ρ → ι → ℂ) (τ : AuxNs120),
  (∀ i, x i ∈ aux_sym_1908 p ∧ y i ∈ aux_sym_1908 p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(aux_sym_251 p (Sum.elim ψ.a ψ.b) ^ J * aux_sym_251 p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let aux_sym_3724 := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + aux_sym_3724 x + aux_sym_3724 y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def measurableIntegralComplexDef_5 : Prop := auxDef_8334 fun ι _ p r => ∀ (A : aux_sym_6599) (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) n (ψ : Fin n → AuxNs790 ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), aux_sym_6058 p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (aux_sym_251 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (aux_sym_251 p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → aux_sym_360 ι) (g : aux_sym_360 ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → AuxNs120 → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ aux_sym_1908 p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def auxDef_10406 : Prop := auxDef_8334 fun ι _ p r => ∀ (A : aux_sym_6599) (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) η η' m m' (ψ : ℕ → AuxNs790 ι) (u v : ℕ → ℕ), aux_sym_6058 p s →
  aux_sym_5257 A p s η m → aux_sym_5257 A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (aux_sym_251 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (aux_sym_251 p s ^ u i)) →
    ∃ D : AuxNs120 → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def eventuallyDef_15 : Prop := auxDef_8334 fun ι _ p r => ∀ (A : aux_sym_6599) (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) (q : Fin (r + 1) → aux_sym_360 ι) δ ν c (α β : ℝ) (m : aux_sym_7172 ι), aux_sym_6058 p q →
  AuxNs5324 (aux_sym_251 p q) r δ → aux_sym_6687 ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, measurableMeasureIntegralDef_7 (mvpolyIdealRingHomDef_16 τ p) (aux_sym_8248 τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → aux_sym_5257 A p s (α + β * c) m
def aux_sym_117 {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def complexDef_571 : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, aux_sym_117 a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, aux_sym_117 a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, aux_sym_117 a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def auxDef_927 : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end aux_sym_10601.A
