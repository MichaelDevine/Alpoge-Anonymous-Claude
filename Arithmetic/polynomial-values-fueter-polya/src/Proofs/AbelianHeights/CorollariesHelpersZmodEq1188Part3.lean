module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
import Proofs.CoreArithmetic.CorollariesHelpersZmodEq270
import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21
import Proofs.CombinatoricsGraph.ModularFormCombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma zmod_eq_lem_1188 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma zmod_eq_lem_920 {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma zmod_eq_lem_360 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← zmod_eq_lem_1188, mul_inv_cancel, zmod_eq_lem_920]

private lemma zmod_eq_lem_416 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← zmod_eq_lem_1188, inv_mul_cancel, zmod_eq_lem_920]

private lemma zmod_ne_zero_lem_8 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← zmod_eq_lem_416 g b, h, Matrix.mulVec_zero])

private lemma zmod_eq_of_prime_lem_8 (h_mem_hyp_660 : IsPrimeZmodEqPred4) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    absZmodDef_24 k p a (γ • z) = absZmodDef_24 k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := h_mem_hyp_660 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [zmod_eq_lem_360] at h

private lemma abelian_heights_le_lem_700 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem abelian_heights_eq_zero_lem_76 (p : ℕ) :
    PolynomialRingsNs2194 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem PolynomialRingsNs2194.abelian_heights_eq_lem_1822 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : PolynomialRingsNs2194 p B f φ) (c : ℂ) :
    PolynomialRingsNs2194 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem PolynomialRingsNs2194.abelian_heights_eq_lem_3116 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : PolynomialRingsNs2194 p B f φ) (u : ℂ) :
    PolynomialRingsNs2194 p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem PolynomialRingsNs2194.matrix_linear_prop_of_submodule_lem {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : PolynomialRingsNs2194 p a f φ) (hg : PolynomialRingsNs2194 p b g ψ) :
    PolynomialRingsNs2194 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.has_sum_sum_mem_lem_10 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def AbelianHeightsHelpersNs (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ PolynomialRingsNs2194 p B f φ

private lemma abelian_heights_eq_zero_lem_24 (p : ℕ) (A : Subring ℂ) : AbelianHeightsHelpersNs p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    abelian_heights_eq_zero_lem_76 p⟩

private lemma AbelianHeightsHelpersNs.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : AbelianHeightsHelpersNs p A f) (hg : AbelianHeightsHelpersNs p A g) :
    AbelianHeightsHelpersNs p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), PolynomialRingsNs2194.matrix_linear_prop_of_submodule_lem h h'⟩

private lemma AbelianHeightsHelpersNs.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : AbelianHeightsHelpersNs p A f) (μ : ℕ) : AbelianHeightsHelpersNs p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using abelian_heights_eq_zero_lem_24 p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma prod_mem_lem_376 {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, AbelianHeightsHelpersNs p A (f i)) :
    AbelianHeightsHelpersNs p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using abelian_heights_eq_zero_lem_24 p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma abelian_heights_eq_of_prime_zmod_lem_8 (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (matrixZmodPrimeDef p : Set ℂ) ⊆ A)
    (hM : ((abelianHeightsDef_274 k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : AbelianHeightsHelpersNs p A fun z => absZmodDef_24 k p v z - c := by
  obtain ⟨β, hβ, matrix_linear_eq_lem_5150⟩ := h_le_hyp_7008 k p v core_arithmetic_eq_lem_15176
  have prop_fld_1538 : (abelianHeightsDef_274 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((abelianHeightsDef_274 k p : ℂ))⁻¹ *
    (β n - if n = p then (abelianHeightsDef_274 k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert PolynomialRingsNs2194.abelian_heights_eq_lem_3116 (PolynomialRingsNs2194.abelian_heights_eq_lem_1822 matrix_linear_eq_lem_5150 ((abelianHeightsDef_274 k p : ℂ) * c))
      ((abelianHeightsDef_274 k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma abelian_heights_prop_of_prime_zmod_lem_14 (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (absZmodDef_24 k p b) := by
  obtain ⟨β, -, matrix_linear_eq_lem_5150⟩ := h_le_hyp_7008 k p b hb
  have prop_fld_1538 : (abelianHeightsDef_274 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (PolynomialRingsNs2194.abelian_heights_eq_lem_3116 matrix_linear_eq_lem_5150 ((abelianHeightsDef_274 k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma norm_le_lem_74 {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have core_arithmetic_eq_of_has_deriv_lem := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have matrix_linear_eq_lem_13028 : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have core_arithmetic_exists_lem_828 : 0 ≤ dist z z₀ := dist_nonneg
  have matrix_linear_eq_lem_5150 : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg core_arithmetic_exists_lem_828]; exact matrix_linear_eq_lem_13028)
    rw [abs_of_nonneg core_arithmetic_exists_lem_828] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 core_arithmetic_eq_of_has_deriv_lem.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_26
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred)
    (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_lt_hyp_898 : PolyIdealHasSumStruct) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v')
    (h_step_hyp_998 : IsPrimeSpectrumZmodMemPred K p c)
    (hm : IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c) τ (abelianHeightsDef_154 c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), PolynomialRingsNs2194 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • abelianHeightsDef_154 c ≠ γ • g • abelianHeightsDef_154 c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • abelianHeightsDef_154 c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have artin_galois_subset_lem_58 : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have abelianHeightsDef_120 : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have h_val_hyp_164 : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, schemes_curves_eq_lem_3492 _ h0, e', abelian_heights_eq_of_prime_spectrum_lem_44 hwv, h_le_hyp_9886]
    simp
  have matrix_linear_eq_lem_4296 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at h_val_hyp_164
    refine le_antisymm (by simpa using abelian_heights_le_lem_700 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h_val_hyp_164.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (abelian_heights_le_lem_700 v' _)
  have h_eq_hyp_2232 : v' ((abelianHeightsDef_274 (IsPrimeSpectrumEqZeroPred c) p : ℕ) : K) = 1 := by
    have e : ((abelianHeightsDef_274 (IsPrimeSpectrumEqZeroPred c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((IsPrimeSpectrumEqZeroPred c).val + 1) := by
      rw [abelianHeightsDef_274]
      push_cast
      ring
    rw [e, map_pow, map_mul, matrix_linear_eq_lem_4296, h_val_hyp_164, mul_one, one_pow]
  have h_mem_hyp_444 : ((abelianHeightsDef_274 (IsPrimeSpectrumEqZeroPred c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((abelianHeightsDef_274 (IsPrimeSpectrumEqZeroPred c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, h_eq_hyp_2232, inv_one]
    · simp
  have hcyc : (matrixZmodPrimeDef p : Set ℂ) ⊆ A := by
    have h_norm_lt_hyp_2 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_norm_lt_hyp_2
    have h_mem_hyp_3330 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have h_mem_hyp_1534 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine artin_galois_subset_lem_58 h_mem_hyp_3330 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, h_mem_hyp_3330⟩ : K) ^ p = 1 := by
        ext
        simpa using h_norm_lt_hyp_2
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : matrixZmodPrimeDef p ≤ A := by
      unfold matrixZmodPrimeDef
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_mem_hyp_1534)
    exact hle
  have h_integrable_hyp_68 : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (matrixZmodPrimeDef p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, h_step_hyp_1450, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : matrixZmodPrimeDef p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show matrixZmodPrimeDef p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show matrixZmodPrimeDef p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, h_step_hyp_1450.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ combinatoricsGraphDef_220 c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g • abelianHeightsDef_154 c) ∈ K)
        (hb : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b (g • abelianHeightsDef_154 c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 polynomial_rings_eq_lem_496 hab ha hb
    have ha' := zmod_ne_zero_lem_8 g⁻¹ ha0
    have hb' := zmod_ne_zero_lem_8 g⁻¹ polynomial_rings_eq_lem_496
    obtain ⟨coeff_ne_zero_of_val_lem, m, hint⟩ :=
      core_arithmetic_prop_of_prime_zmod_lem_24 core_arithmetic_eq_lem_788 ha' hb' hab
    rw [← zmod_eq_of_prime_lem_8 h_mem_hyp_660, ← zmod_eq_of_prime_lem_8 h_mem_hyp_660] at coeff_ne_zero_of_val_lem hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b (g • abelianHeightsDef_154 c) -
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g • abelianHeightsDef_154 c) := rfl
    have core_arithmetic_exists_lem_828 : d ≠ 0 := fun h => coeff_ne_zero_of_val_lem (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b (g • abelianHeightsDef_154 c) -
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g • abelianHeightsDef_154 c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := h_integrable_hyp_68 y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ core_arithmetic_exists_lem_828]
    have IsSumExistsPred28 : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, h_val_hyp_164, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', h_step_hyp_1630, -⟩ := hm b polynomial_rings_eq_lem_496
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le h_step_hyp_1630 hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle IsSumExistsPred28
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ matrixLinearDef_184, matrixLinearDef_184 ∈ P ↔
      matrixLinearDef_184.1 ≠ 0 ∧ matrixLinearDef_184.2 ≠ 0 ∧ ∀ U ∈ combinatoricsGraphDef_220 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec matrixLinearDef_184.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec matrixLinearDef_184.1) :=
    ⟨Finset.univ.filter fun matrixLinearDef_184 => matrixLinearDef_184.1 ≠ 0 ∧ matrixLinearDef_184.2 ≠ 0 ∧ ∀ U ∈ combinatoricsGraphDef_220 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec matrixLinearDef_184.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec matrixLinearDef_184.1),
      fun matrixLinearDef_184 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ matrixLinearDef_184 ∈ P, (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.1 z -
      absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have h_step_hyp_52316 : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b) :=
    fun b hb => abelian_heights_prop_of_prime_zmod_lem_14 h_le_hyp_7008 _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun matrixLinearDef_184 _ => ?_
    have h := h_mem_hyp_660 (IsPrimeSpectrumEqZeroPred c) p δ matrixLinearDef_184.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_eq_hyp_9734 : (fun z => T (γ • z)) = fun z => ∏ matrixLinearDef_184 ∈ P,
        (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec matrixLinearDef_184.1) z -
          absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun matrixLinearDef_184 _ => by rw [zmod_eq_of_prime_lem_8 h_mem_hyp_660 _ γ]
    obtain ⟨B, φ, hφ, matrix_linear_eq_lem_5150⟩ := prod_mem_lem_376 P _ fun matrixLinearDef_184 hab => by
      obtain ⟨ha, hb, -⟩ := (hP matrixLinearDef_184).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm matrixLinearDef_184.2 hb
      exact (abelian_heights_eq_of_prime_zmod_lem_8 h_le_hyp_7008 _ A hcyc h_mem_hyp_444 (zmod_ne_zero_lem_8 γ⁻¹ ha)
        (artin_galois_subset_lem_58 h₂ hle)).pow μ₀
    exact ⟨B, φ, h_eq_hyp_9734 ▸ matrix_linear_eq_lem_5150, fun n => abelianHeightsDef_120 (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have core_arithmetic_eq_lem_7230 : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (combinatoricsGraphDef_220 c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (combinatorics_graph_lt_lem_298 c), by simp [ha']⟩
        · have ha0 := zmod_ne_zero_lem_8 g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, h_mem_hyp_2146⟩ := hnot ha0 (zmod_ne_zero_lem_8 _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [zmod_eq_lem_1188, zmod_eq_lem_1188, h_mem_hyp_2146, zmod_eq_lem_416]
      obtain ⟨U, hU, h_mem_hyp_2146⟩ := h_step_hyp_9506 p _ _ 1 (by omega)
        (Finset.card_image_le.trans (card_le_lem_674 c)) core_arithmetic_eq_lem_7230
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at h_mem_hyp_2146
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have h_step_hyp_26672 : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext h_mem_hyp_2146
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← h_step_hyp_26672]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (combinatorics_graph_iff_lem_502 c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ matrixLinearDef_184 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.1 z -
          absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a z -
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (γ • g • abelianHeightsDef_154 c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, zmod_eq_of_prime_lem_8 h_mem_hyp_660 _ γ a]
    have h_le_hyp_12520 : Continuous R := by
      have : R = fun z => ∏ matrixLinearDef_184 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.1 z -
            absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun matrixLinearDef_184 hab => ?_
      have h_eq_hyp_1056 := ((hP matrixLinearDef_184).1 (Finset.mem_of_mem_erase hab)).1
      exact ((h_step_hyp_52316 _ h_eq_hyp_1056).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • abelianHeightsDef_154 c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := norm_le_lem_74 (h_step_hyp_52316 a ha) z₀
    obtain ⟨ε₂, hε₂, h_eq_hyp_3334⟩ := Metric.continuous_iff.1 h_le_hyp_12520 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have core_arithmetic_eq_lem_3242 : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have has_deriv_eq_lem_62 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_norm_le_hyp_36 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_eq_hyp_3334 z has_deriv_eq_lem_62
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a z - absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a z₀‖ ≤ C₁ * r :=
      (hlip z core_arithmetic_eq_lem_3242).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a z - absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_norm_le_hyp_36 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ matrixLinearDef_184 ∈ P, ∃ h : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.1 τ -
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro matrixLinearDef_184 hab
      obtain ⟨ha, hb, hab'⟩ := (hP matrixLinearDef_184).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm matrixLinearDef_184.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm matrixLinearDef_184.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep matrixLinearDef_184.1 matrixLinearDef_184.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun matrixLinearDef_184 hab => K.pow_mem (hfac matrixLinearDef_184 hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ matrixLinearDef_184 ∈ P.attach, (⟨_, (hfac matrixLinearDef_184.1 matrixLinearDef_184.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun matrixLinearDef_184 => (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.1 τ -
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p matrixLinearDef_184.2 (g • abelianHeightsDef_154 c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun matrixLinearDef_184 _ => by rw [map_pow, (hfac matrixLinearDef_184.1 matrixLinearDef_184.2).2, one_pow]

end Corollaries
