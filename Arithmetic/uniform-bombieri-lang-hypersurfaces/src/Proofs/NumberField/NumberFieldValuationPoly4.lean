module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
import Proofs.Matrix.MatrixZmodPrimeEq17
import Proofs.NumberField.NumberFieldPlaceMatrixEq15
import Proofs.General.AuxLemmas1021
import Proofs.Ideal.IdealAlgHomComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma matrix_zmod_lem_11 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_zmod_eq_lem_24 {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma matrix_zmod_eq_lem_8 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← matrix_zmod_lem_11, mul_inv_cancel, matrix_zmod_eq_lem_24]

private lemma matrix_zmod_eq_lem_10 {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← matrix_zmod_lem_11, inv_mul_cancel, matrix_zmod_eq_lem_24]

private lemma matrix_zmod_ne_zero_lem_2 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← matrix_zmod_eq_lem_10 g b, h, Matrix.mulVec_zero])

private lemma zmod_eq_of_prime_lem_4 (h_step_8035 : matrixZmodDef_19) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    zmodComplexDef_17 k p a (γ • z) = zmodComplexDef_17 k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := h_step_8035 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [matrix_zmod_eq_lem_8] at h

private lemma le_of_valuation_nnreal_lem_12 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem complex_eq_zero_lem_13 (p : ℕ) :
    AuxNs6266 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem AuxNs6266.eq_of_complex_lem_601 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : AuxNs6266 p B f φ) (c : ℂ) :
    AuxNs6266 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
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

private theorem AuxNs6266.of_complex_lem_921 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : AuxNs6266 p B f φ) (u : ℂ) :
    AuxNs6266 p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem AuxNs6266.aux_lem_2 {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : AuxNs6266 p a f φ) (hg : AuxNs6266 p b g ψ) :
    AuxNs6266 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.finset_sum_mem_of_complex_lem_8 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def AuxNs598 (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ AuxNs6266 p B f φ

private lemma of_subring_complex_lem_3 (p : ℕ) (A : Subring ℂ) : AuxNs598 p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    complex_eq_zero_lem_13 p⟩

private lemma AuxNs598.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : AuxNs598 p A f) (hg : AuxNs598 p A g) :
    AuxNs598 p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), AuxNs6266.aux_lem_2 h h'⟩

private lemma AuxNs598.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : AuxNs598 p A f) (μ : ℕ) : AuxNs598 p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using of_subring_complex_lem_3 p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma prod_mem_of_subring_complex_lem {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, AuxNs598 p A (f i)) :
    AuxNs598 p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using of_subring_complex_lem_3 p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma of_subring_zmod_lem (h_step_25124 : zmodComplexDef_3) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (aux_sym_540 p : Set ℂ) ⊆ A)
    (hM : ((aux_sym_3180 k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : AuxNs598 p A fun z => zmodComplexDef_17 k p v z - c := by
  obtain ⟨β, hβ, aux_sym_4200⟩ := h_step_25124 k p v aux_sym_6589
  have aux_sym_7333 : (aux_sym_3180 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((aux_sym_3180 k p : ℂ))⁻¹ *
    (β n - if n = p then (aux_sym_3180 k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert AuxNs6266.of_complex_lem_921 (AuxNs6266.eq_of_complex_lem_601 aux_sym_4200 ((aux_sym_3180 k p : ℂ) * c))
      ((aux_sym_3180 k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma of_zmod_prime_lem_6 (h_step_25124 : zmodComplexDef_3) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (zmodComplexDef_17 k p b) := by
  obtain ⟨β, -, aux_sym_4200⟩ := h_step_25124 k p b hb
  have aux_sym_7333 : (aux_sym_3180 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (AuxNs6266.of_complex_lem_921 aux_sym_4200 ((aux_sym_3180 k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma dist_norm_le_of_complex_lem {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have aux_sym_6739 := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have aux_sym_10234 : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have aux_sym_6653 : 0 ≤ dist z z₀ := dist_nonneg
  have aux_sym_4200 : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg aux_sym_6653]; exact aux_sym_10234)
    rw [abs_of_nonneg aux_sym_6653] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left aux_sym_4200 aux_sym_6739.le)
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

theorem zmod_complex_le_of_valuation_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_18403 : zmodComplexDef_18) (h_step_8352 : matrixZmodFinsetDef)
    (aux_sym_5952 : auxDef_3268) (h_step_22712 : polyIdealAlgHomDef) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v')
    (h_step_828 : subfieldZmodComplexDef K p c)
    (hm : numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c) τ (complexDef_102 c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), AuxNs6266 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • complexDef_102 c ≠ γ • g • complexDef_102 c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • complexDef_102 c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have aux_sym_9163 : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have aux_sym_1392 : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have h_step_26602 : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, aux_sym_9549 _ h0, e', alg_hom_eq_lem_345 hwv, h_step_35262]
    simp
  have aux_sym_3543 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at h_step_26602
    refine le_antisymm (by simpa using le_of_valuation_nnreal_lem_12 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h_step_26602.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (le_of_valuation_nnreal_lem_12 v' _)
  have h_step_12914 : v' ((aux_sym_3180 (auxDef_13531 c) p : ℕ) : K) = 1 := by
    have e : ((aux_sym_3180 (auxDef_13531 c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((auxDef_13531 c).val + 1) := by
      rw [aux_sym_3180]
      push_cast
      ring
    rw [e, map_pow, map_mul, aux_sym_3543, h_step_26602, mul_one, one_pow]
  have h_step_5088 : ((aux_sym_3180 (auxDef_13531 c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((aux_sym_3180 (auxDef_13531 c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, h_step_12914, inv_one]
    · simp
  have hcyc : (aux_sym_540 p : Set ℂ) ⊆ A := by
    have h_step_2415 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_step_2415
    have h_step_43403 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have h_step_19002 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine aux_sym_9163 h_step_43403 (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, h_step_43403⟩ : K) ^ p = 1 := by
        ext
        simpa using h_step_2415
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : aux_sym_540 p ≤ A := by
      unfold aux_sym_540
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_step_19002)
    exact hle
  have h_step_24071 : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (aux_sym_540 p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, h_step_1237, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : aux_sym_540 p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show aux_sym_540 p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show aux_sym_540 p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, h_step_1237.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ finsetDef_139 c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : zmodComplexDef_17 (auxDef_13531 c) p a (g • complexDef_102 c) ∈ K)
        (hb : zmodComplexDef_17 (auxDef_13531 c) p b (g • complexDef_102 c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 aux_sym_989 hab ha hb
    have ha' := matrix_zmod_ne_zero_lem_2 g⁻¹ ha0
    have hb' := matrix_zmod_ne_zero_lem_2 g⁻¹ aux_sym_989
    obtain ⟨aux_sym_8036, m, hint⟩ :=
      complex_ne_of_matrix_zmod_lem_3 aux_lem_1193 ha' hb' hab
    rw [← zmod_eq_of_prime_lem_4 h_step_8035, ← zmod_eq_of_prime_lem_4 h_step_8035] at aux_sym_8036 hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = zmodComplexDef_17 (auxDef_13531 c) p b (g • complexDef_102 c) -
        zmodComplexDef_17 (auxDef_13531 c) p a (g • complexDef_102 c) := rfl
    have aux_sym_6653 : d ≠ 0 := fun h => aux_sym_8036 (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (zmodComplexDef_17 (auxDef_13531 c) p b (g • complexDef_102 c) -
        zmodComplexDef_17 (auxDef_13531 c) p a (g • complexDef_102 c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := h_step_24071 y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ aux_sym_6653]
    have aux_sym_1561 : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, h_step_26602, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', h_step_1418, -⟩ := hm b aux_sym_989
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le h_step_1418 hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle aux_sym_1561
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ aux_sym_1303, aux_sym_1303 ∈ P ↔
      aux_sym_1303.1 ≠ 0 ∧ aux_sym_1303.2 ≠ 0 ∧ ∀ U ∈ finsetDef_139 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec aux_sym_1303.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec aux_sym_1303.1) :=
    ⟨Finset.univ.filter fun aux_sym_1303 => aux_sym_1303.1 ≠ 0 ∧ aux_sym_1303.2 ≠ 0 ∧ ∀ U ∈ finsetDef_139 c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec aux_sym_1303.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec aux_sym_1303.1),
      fun aux_sym_1303 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ aux_sym_1303 ∈ P, (zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.1 z -
      zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have h_step_46302 : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (zmodComplexDef_17 (auxDef_13531 c) p b) :=
    fun b hb => of_zmod_prime_lem_6 h_step_25124 _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun aux_sym_1303 _ => ?_
    have h := h_step_8035 (auxDef_13531 c) p δ aux_sym_1303.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_step_55675 : (fun z => T (γ • z)) = fun z => ∏ aux_sym_1303 ∈ P,
        (zmodComplexDef_17 (auxDef_13531 c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec aux_sym_1303.1) z -
          zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun aux_sym_1303 _ => by rw [zmod_eq_of_prime_lem_4 h_step_8035 _ γ]
    obtain ⟨B, φ, hφ, aux_sym_4200⟩ := prod_mem_of_subring_complex_lem P _ fun aux_sym_1303 hab => by
      obtain ⟨ha, hb, -⟩ := (hP aux_sym_1303).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm aux_sym_1303.2 hb
      exact (of_subring_zmod_lem h_step_25124 _ A hcyc h_step_5088 (matrix_zmod_ne_zero_lem_2 γ⁻¹ ha)
        (aux_sym_9163 h₂ hle)).pow μ₀
    exact ⟨B, φ, h_step_55675 ▸ aux_sym_4200, fun n => aux_sym_1392 (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have aux_sym_3246 : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (finsetDef_139 c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (aux_mem_lem_1014 c), by simp [ha']⟩
        · have ha0 := matrix_zmod_ne_zero_lem_2 g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, h_step_27866⟩ := hnot ha0 (matrix_zmod_ne_zero_lem_2 _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [matrix_zmod_lem_11, matrix_zmod_lem_11, h_step_27866, matrix_zmod_eq_lem_10]
      obtain ⟨U, hU, h_step_27866⟩ := h_step_8352 p _ _ 1 (by omega)
        (Finset.card_image_le.trans (card_le_lem_240 c)) aux_sym_3246
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at h_step_27866
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have h_step_23599 : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext h_step_27866
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← h_step_23599]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (aux_iff_lem_2063 c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ aux_sym_1303 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.1 z -
          zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (zmodComplexDef_17 (auxDef_13531 c) p a z -
        zmodComplexDef_17 (auxDef_13531 c) p a (γ • g • complexDef_102 c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, zmod_eq_of_prime_lem_4 h_step_8035 _ γ a]
    have h_step_44942 : Continuous R := by
      have : R = fun z => ∏ aux_sym_1303 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.1 z -
            zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun aux_sym_1303 hab => ?_
      have h_step_6154 := ((hP aux_sym_1303).1 (Finset.mem_of_mem_erase hab)).1
      exact ((h_step_46302 _ h_step_6154).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • complexDef_102 c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := dist_norm_le_of_complex_lem (h_step_46302 a ha) z₀
    obtain ⟨ε₂, hε₂, h_step_18966⟩ := Metric.continuous_iff.1 h_step_44942 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have aux_sym_1538 : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have aux_sym_5488 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_step_10338 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_step_18966 z aux_sym_5488
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖zmodComplexDef_17 (auxDef_13531 c) p a z - zmodComplexDef_17 (auxDef_13531 c) p a z₀‖ ≤ C₁ * r :=
      (hlip z aux_sym_1538).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖zmodComplexDef_17 (auxDef_13531 c) p a z - zmodComplexDef_17 (auxDef_13531 c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_step_10338 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ aux_sym_1303 ∈ P, ∃ h : zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.1 τ -
        zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro aux_sym_1303 hab
      obtain ⟨ha, hb, hab'⟩ := (hP aux_sym_1303).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm aux_sym_1303.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm aux_sym_1303.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep aux_sym_1303.1 aux_sym_1303.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun aux_sym_1303 hab => K.pow_mem (hfac aux_sym_1303 hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ aux_sym_1303 ∈ P.attach, (⟨_, (hfac aux_sym_1303.1 aux_sym_1303.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun aux_sym_1303 => (zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.1 τ -
        zmodComplexDef_17 (auxDef_13531 c) p aux_sym_1303.2 (g • complexDef_102 c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun aux_sym_1303 _ => by rw [map_pow, (hfac aux_sym_1303.1 aux_sym_1303.2).2, one_pow]

end AuxNs3019
