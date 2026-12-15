import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev MatrixLinearNs34 := ℂ ≃+* ℂ
instance : MeasurableSpace MatrixLinearNs34 := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev CoreArithmeticNs226 (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure MatrixLinearNs34) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : MatrixLinearNs34, Real.log ‖τ ∘ x‖ ∂P
structure ConvexMeasureDynNs2 where
  P : Measure MatrixLinearNs34
  normDef_24 : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : MatrixLinearNs34 => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev ConvexMeasureDynNs2.h (A : ConvexMeasureDynNs2) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def ConvexMeasureDynNs2.ArtinGaloisNs1668 (A : ConvexMeasureDynNs2) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure ArtinGaloisNs1916 extends ConvexMeasureDynNs2 where
  matrix_linear_prop_lem_2132 : toConvexMeasureDynNs2.ArtinGaloisNs1668

section IsCombinatoricsGraphIffPred16
variable {ι κ κ' : Type}
def IsMvpolyPolyIdealLePred6 (p : Ideal (CoreArithmeticNs226 ι)) : Set (ι → ℂ) := {x | p ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℂ x}
def ev (s : κ → CoreArithmeticNs226 ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def absDef_436 (τ : MatrixLinearNs34) (s : κ → CoreArithmeticNs226 ι) : κ → CoreArithmeticNs226 ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def mvpolyPolyIdealDef_84 (τ : MatrixLinearNs34) (p : Ideal (CoreArithmeticNs226 ι)) : Ideal (CoreArithmeticNs226 ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : CoreArithmeticNs226 ι →+* CoreArithmeticNs226 ι)
def gen (p : Ideal (CoreArithmeticNs226 ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ IsMvpolyPolyIdealLePred6 p | eval x g ≠ 0}
def ConvexMeasureNs106 (p : Ideal (CoreArithmeticNs226 ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (CoreArithmeticNs226 ι ⧸ p) = r
abbrev MatrixLinearNs1520 (p : Ideal (CoreArithmeticNs226 ι)) := Submodule ℂ (CoreArithmeticNs226 ι ⧸ p)
def coreArithmeticDef_62 (p : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) : MatrixLinearNs1520 p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (CoreArithmeticNs226 ι)} (B L : MatrixLinearNs1520 p) : Prop := ∃ (g : CoreArithmeticNs226 ι ⧸ p) (N : MatrixLinearNs1520 p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def mvpolyPolyIdealDef_66 (ι : Type) : Option ι → CoreArithmeticNs226 ι := fun o => o.elim 1 X
def ContainsSpecialLinear (p : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) : Prop := ∃ m, Sub (coreArithmeticDef_62 p (mvpolyPolyIdealDef_66 ι)) (coreArithmeticDef_62 p s ^ (m + 1))
def CombinatoricsGraphNs838 {p : Ideal (CoreArithmeticNs226 ι)} (L : MatrixLinearNs1520 p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : MatrixLinearNs1520 p, b₀.FG ∧ ∀ b : MatrixLinearNs1520 p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def matrix_norm_sum_eq_lem {r : ℕ} (p : Ideal (CoreArithmeticNs226 ι)) (q : Fin (r + 1) → CoreArithmeticNs226 ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ IsMvpolyPolyIdealLePred6 p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def ConvexMeasureNs1340 {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def IsMeasurableNcardIntegralEqPred {r : ℕ} (p : Ideal (CoreArithmeticNs226 ι)) (q : Fin (r + 1) → CoreArithmeticNs226 ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ matrix_norm_sum_eq_lem p q t).encard ∂ν
structure ConvexMeasureDynNs (ι : Type) where
  n : ℕ
  a : Fin n → CoreArithmeticNs226 ι
  b : Fin n → CoreArithmeticNs226 ι
  t : NNReal
def ConvexMeasureDynNs.at (ψ : ConvexMeasureDynNs ι) (τ : MatrixLinearNs34) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (absDef_436 τ ψ.a) z‖ ‖ev (absDef_436 τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (absDef_436 τ ψ.a) z‖) ‖ev (absDef_436 τ ψ.b) z‖)
def ConvexMeasureNs1494 (χ : MatrixLinearNs34 → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev MatrixLinearNs1814 (ι : Type) := MatrixLinearNs34 → Measure (ι → ℂ)
variable (A : ArtinGaloisNs1916)
def MatrixLinearNs1814.ConvexMeasureSitesNs2 (p : Ideal (CoreArithmeticNs226 ι)) (m : MatrixLinearNs1814 ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p))ᶜ = 0) ∧
  (∀ ψ : ConvexMeasureDynNs ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def abelian_heights_eq_lem_3072 (m : MatrixLinearNs1814 ι) (χ : MatrixLinearNs34 → ℝ) (ψ : ConvexMeasureDynNs ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def IsIdealSumIdealFrequentlyPred [Fintype κ] (p : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) (η : ℝ) (m : MatrixLinearNs1814 ι) : Prop := m.ConvexMeasureSitesNs2 A p ∧
  ∀ n (χ : Fin n → MatrixLinearNs34 → ℝ) (ψ : Fin n → ConvexMeasureDynNs ι), (∀ i, ConvexMeasureNs1494 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, abelian_heights_eq_lem_3072 A m (χ i) (ψ i) y
def IsTendstoIdealEqPred (p : Ideal (CoreArithmeticNs226 ι)) (𝓕 : Filter (ι → ℂ)) (μ : MatrixLinearNs1814 ι) : Prop := μ.ConvexMeasureSitesNs2 A p ∧ ∀ χ ψ, ConvexMeasureNs1494 χ → Tendsto (abelian_heights_eq_lem_3072 A μ χ ψ) 𝓕 (𝓝 0)
end IsCombinatoricsGraphIffPred16

structure ArtinGaloisNs2926 (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (CoreArithmeticNs226 κ)
  F : κ → CoreArithmeticNs226 κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ IsMvpolyPolyIdealLePred6 J, ∀ c : ℂ, c • x ∈ IsMvpolyPolyIdealLePred6 J
  maps : Set.MapsTo (ev F) (IsMvpolyPolyIdealLePred6 J) (IsMvpolyPolyIdealLePred6 J)
  nz : ∀ x ∈ IsMvpolyPolyIdealLePred6 J, ev F x = 0 → x = 0
attribute [instance] ArtinGaloisNs2926.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : ArtinGaloisNs1916)
def complexAnalyticDef_2 (C : ArtinGaloisNs2926 d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def matrixLinearDef_1292 {κ : Type} [Fintype κ] (F : κ → CoreArithmeticNs226 κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def ArtinGaloisNs2926.CoreArithmeticNs228 (C : ArtinGaloisNs2926 d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (CoreArithmeticNs226 ι)) (C : I → ArtinGaloisNs2926 d) (s : ∀ i, (C i).κ → CoreArithmeticNs226 ι)
def ArtinGaloisNs2186 : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (IsMvpolyPolyIdealLePred6 p) (IsMvpolyPolyIdealLePred6 (C i).J) ∧ ∃ k, s i k ∉ p
def matrix_linear_le_lem_2338 : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => complexAnalyticDef_2 A (C i) (ev (s i) x)) (𝓝 0)
def sum_iff_lem_44 (l : ℕ) : (∀ i, (C i).κ) → CoreArithmeticNs226 ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def IsCompactAbsExistsPred2 [Fintype ι] (τ : MatrixLinearNs34) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ mvpolyPolyIdealDef_84 τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p) ∧ ∀ i, ev (absDef_436 τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → CoreArithmeticNs226 ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, IsMeasurableNcardIntegralEqPred (mvpolyPolyIdealDef_84 τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ ContainsSpecialLinear (mvpolyPolyIdealDef_84 τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p),
        ‖ev (absDef_436 τ (sum_iff_lem_44 C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (absDef_436 τ (sum_iff_lem_44 C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, matrixLinearDef_1292 (absDef_436 τ (C i).F) d (ev (absDef_436 τ (s i)) (γ z))) atTop D
def ConvexMeasurePermNs {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  ArtinGaloisNs2186 (ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (matrix_linear_le_lem_2338 A (ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def CoreArithmeticNs140 (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def integrable_integral_eq_of_tendsto_lem (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def IsIdealCoeffAbsLePred {ι : Type} (c : Finset ℂ) (p : Ideal (CoreArithmeticNs226 ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def ConvexMeasureStruct96 (P : ∀ (ι : Type) [Fintype ι], Ideal (CoreArithmeticNs226 ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, ConvexMeasureNs106 p r → P ι p r

def MatrixLinearNs2048 : Prop := ∀ (B : Type) (P : CoreArithmeticNs226 B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def IsMatrixExistsPred210 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def IsMeasurableMeasurableEqPred {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def IsCoreArithmeticExistsPred514 : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  IsMeasurableMeasurableEqPred μ σ → ∃ σ' : L → Ω → ℂ, IsMeasurableMeasurableEqPred μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def MeasurableStruct4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), IsMeasurableMeasurableEqPred μ σ →
  ∃ P : Measure MatrixLinearNs34, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def IsIntegrableMatrixLogNeZeroPred : Prop := ∀ (A : ConvexMeasureDynNs2) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : MatrixLinearNs34 => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : MatrixLinearNs34, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : MatrixLinearNs34, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def ArtinGaloisNs2550 {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def IsValIffPred16 : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), ArtinGaloisNs2550 v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  norm_lt_of_prime_lem : ArtinGaloisNs2550 v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  normDef_24 : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : IsMeasurableMeasurableEqPred μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  matrix_linear_prop_lem_2132 : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def MvpolyPolyPrimeStruct32 : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def IsConvexMeasureEqPred2 : Prop := MatrixLinearNs2048 → IsValIffPred16 → MvpolyPolyPrimeStruct32 → Nonempty Base
def SurjCardStruct : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure MatrixLinearNs34, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def IsSubmoduleLogCoeffExistsPred : Prop := IsMatrixExistsPred210 → SurjCardStruct → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def IsIntegrableLogNormExistsPred : Prop := IsCoreArithmeticExistsPred514 → MeasurableStruct4 → SurjCardStruct → ∀ b : Base, ∃ P : Measure MatrixLinearNs34, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : MatrixLinearNs34 => Real.log ‖τ a‖) P
def MatrixLinearNs1976 : Prop := IsIntegrableMatrixLogNeZeroPred → ∀ (A : ConvexMeasureDynNs2) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : MatrixLinearNs34, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def IsAbsLePred98 : Prop := IsIntegrableMatrixLogNeZeroPred → ∀ (A : ConvexMeasureDynNs2) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.ArtinGaloisNs1668
def IsLogHeightFinrankExistsPred4 : Prop := ∃ A : ArtinGaloisNs1916, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def IsConvexMeasureEqPred194 : Prop := Nonempty Base → IsMatrixExistsPred210 → IsCoreArithmeticExistsPred514 → MeasurableStruct4 → SurjCardStruct → IsIntegrableMatrixLogNeZeroPred → IsSubmoduleLogCoeffExistsPred → IsIntegrableLogNormExistsPred → MatrixLinearNs1976 → IsAbsLePred98 → IsLogHeightFinrankExistsPred4
def IsConvexMeasureExistsPred52 : Prop := ∀ (A : ArtinGaloisNs1916) (τ : MatrixLinearNs34), ∃ A' : ArtinGaloisNs1916, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def MatrixLinearNs1186 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → CoreArithmeticNs226 ι) (g : CoreArithmeticNs226 ι), aeval y g ≠ 0 →
  (gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y)) = gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun k => aeval y (a k) / aeval y g)
def IsFinrankExistsPred134 : Prop := ConvexMeasureStruct96 fun ι _ p r => (∀ B L M : MatrixLinearNs1520 p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → CoreArithmeticNs226 ι), ArtinGaloisNs3042.polyIdealPrimeDef ℂ y = p → (∃ k, s k ∉ p) →
    (ContainsSpecialLinear p s ↔ ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (ArtinGaloisNs3042.linear_recurrence_le_lem fun k => aeval y (s k)) = r) ∧ (ContainsSpecialLinear p s → ∀ B : MatrixLinearNs1520 p, B.FG → ∃ m, Sub B (coreArithmeticDef_62 p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → CoreArithmeticNs226 ι) (j : ℕ), ContainsSpecialLinear p s' → ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (ArtinGaloisNs3042.linear_recurrence_le_lem fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, CombinatoricsGraphNs838 (coreArithmeticDef_62 p s' * coreArithmeticDef_62 p s ^ b) r δ → c * b ^ j ≤ δ
def PolynomialRingsNs1822 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, coreArithmeticDef_62 p s ^ (n + 1) ≤ (coreArithmeticDef_62 p fun i => ∑ k, (a i k + ζ i k) • s k) * coreArithmeticDef_62 p s ^ n
def IsConvexMeasureExistsPred56 : Prop := ConvexMeasureStruct96 fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι), ContainsSpecialLinear p s → ∃ δ, CombinatoricsGraphNs838 (coreArithmeticDef_62 p s) r δ) ∧ ∀ (L L' : MatrixLinearNs1520 p) δ, L.FG → L'.FG →
  CombinatoricsGraphNs838 L r δ → (∀ a > 0, CombinatoricsGraphNs838 (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → CombinatoricsGraphNs838 L' r δ) ∧ ∀ δ', CombinatoricsGraphNs838 L' r δ' → Sub L L' → δ ≤ δ'
def MatrixLinearNs1244 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (q : Fin (r + 1) → CoreArithmeticNs226 ι) δ, ContainsSpecialLinear p q → CombinatoricsGraphNs838 (coreArithmeticDef_62 p q) r δ →
  (∀ g ∉ p, ∃ w : CoreArithmeticNs226 (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = matrix_norm_sum_eq_lem p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, ConvexMeasureNs1340 ν c → ∃! m, IsMeasurableNcardIntegralEqPred p q ν δ m
def IsConvexMeasureIffPred22 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ τ, ConvexMeasureNs106 (mvpolyPolyIdealDef_84 τ p) r ∧ (∀ g : CoreArithmeticNs226 ι, map (τ : ℂ →+* ℂ) g ∈ mvpolyPolyIdealDef_84 τ p ↔ g ∈ p) ∧ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p) = (τ ∘ ·) '' IsMvpolyPolyIdealLePred6 p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) δ, (ContainsSpecialLinear p s → ContainsSpecialLinear (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ s)) ∧ (CombinatoricsGraphNs838 (coreArithmeticDef_62 p s) r δ → CombinatoricsGraphNs838 (coreArithmeticDef_62 (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ s)) r δ)
def MeasurableAbsStruct : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → CoreArithmeticNs226 ι) (p I : Ideal (CoreArithmeticNs226 ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, CoreArithmeticNs140 {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def ComplexAnalyticNs108 : Prop := ∀ (A : ArtinGaloisNs1916) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (CoreArithmeticNs226 ι)) (b : κ → CoreArithmeticNs226 ι) (s : κ' → CoreArithmeticNs226 ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (coreArithmeticDef_62 p b) (coreArithmeticDef_62 p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def submoduleMatrixDef : Prop := ∀ d (C : ArtinGaloisNs2926 d), 2 ≤ d → (∀ A : ArtinGaloisNs1916, ∃ c, ∀ x ∈ IsMvpolyPolyIdealLePred6 C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * complexAnalyticDef_2 A C x| ≤ c) ∧
    (complexAnalyticDef_2 A C x = 0 ↔ C.CoreArithmeticNs228 x)) ∧ (∃ c, ∀ x ∈ IsMvpolyPolyIdealLePred6 C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * matrixLinearDef_1292 C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (CoreArithmeticNs226 ι)) (s : C.κ → CoreArithmeticNs226 ι), p.IsPrime → Set.MapsTo (ev s) (IsMvpolyPolyIdealLePred6 p) (IsMvpolyPolyIdealLePred6 C.J) → Finite ι →
    Sub (coreArithmeticDef_62 p s ^ d) (coreArithmeticDef_62 p fun k => bind₁ s (C.F k))
def IsFinrankEqPred8 : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : ArtinGaloisNs1916) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) (l : Fin 2 → CoreArithmeticNs226 ι) (u v : ℕ) (η H : ℝ),
  ConvexMeasureNs106 p r → ContainsSpecialLinear p s → l 0 ∉ p → 0 < u → 0 < v → Sub (coreArithmeticDef_62 p l ^ v) (coreArithmeticDef_62 p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def IsMvpolyPolyEqZeroPred4 : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def IsCompactNormExistsPred : Prop := ∀ (ι : Type) (p : Ideal (CoreArithmeticNs226 ι)) (ρ k J : ℕ) (β : Fin ρ → CoreArithmeticNs226 ι) (ψ : ConvexMeasureDynNs ι) (x y : Fin ρ → ι → ℂ) (τ : MatrixLinearNs34),
  (∀ i, x i ∈ IsMvpolyPolyIdealLePred6 p ∧ y i ∈ IsMvpolyPolyIdealLePred6 p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(coreArithmeticDef_62 p (Sum.elim ψ.a ψ.b) ^ J * coreArithmeticDef_62 p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let polynomial_rings_prop_lem_664 := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + polynomial_rings_prop_lem_664 x + polynomial_rings_prop_lem_664 y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def IsMeasurableAbsSumExistsPred : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (A : ArtinGaloisNs1916) (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) n (ψ : Fin n → ConvexMeasureDynNs ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), ContainsSpecialLinear p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (coreArithmeticDef_62 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (coreArithmeticDef_62 p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → CoreArithmeticNs226 ι) (g : CoreArithmeticNs226 ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → MatrixLinearNs34 → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ IsMvpolyPolyIdealLePred6 p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def IsMatrixLinearEqPred1446 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (A : ArtinGaloisNs1916) (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) η η' m m' (ψ : ℕ → ConvexMeasureDynNs ι) (u v : ℕ → ℕ), ContainsSpecialLinear p s →
  IsIdealSumIdealFrequentlyPred A p s η m → IsIdealSumIdealFrequentlyPred A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (coreArithmeticDef_62 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (coreArithmeticDef_62 p s ^ u i)) →
    ∃ D : MatrixLinearNs34 → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def IsConvexMeasureEventuallyPred22 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (A : ArtinGaloisNs1916) (κ : Type) [Fintype κ] (s : κ → CoreArithmeticNs226 ι) (q : Fin (r + 1) → CoreArithmeticNs226 ι) δ ν c (α β : ℝ) (m : MatrixLinearNs1814 ι), ContainsSpecialLinear p q →
  CombinatoricsGraphNs838 (coreArithmeticDef_62 p q) r δ → ConvexMeasureNs1340 ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, IsMeasurableNcardIntegralEqPred (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → IsIdealSumIdealFrequentlyPred A p s (α + β * c) m
def core_arithmetic_le_lem_36 {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def TendstoIntegralStruct : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, core_arithmetic_le_lem_36 a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, core_arithmetic_le_lem_36 a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, core_arithmetic_le_lem_36 a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def IsCompactNcardNormExistsPred : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end PolynomialRingsNs2250.A
