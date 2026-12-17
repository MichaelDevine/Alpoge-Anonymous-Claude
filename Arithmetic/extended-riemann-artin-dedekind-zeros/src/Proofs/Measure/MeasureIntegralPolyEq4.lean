module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Polynomial.PolyMatrixSubmoduleNeZero
public import Proofs.Polynomial.PolyMatrixDet38
public import Proofs.Measure.MeasureIntegrableIntegral78

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905.MeasureIntegralNs39
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs1905

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {F G : K[X]} {𝔟 : AuxNs4727 M}

theorem eq_of_nnreal_lem_484 (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.aux_decl_133 A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem det_ne_zero_lem_40 : (aux_sym_439 ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : aux_sym_439 ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem aux_le_lem_1767 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G)
    (hψ : polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) := by
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : aux_sym_6382 F 0 = 0 := by simp [aux_sym_6382, natDegree_eq_zero_of_isUnit hu]
    omega
  have aux_sym_5102 : G.eval 0 = 0 := by
    have h := hψ
    change aux_sym_177 (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold aux_sym_177 at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨h_step_41509, aux_sym_5102⟩

def nnrealDef_193 (𝔟 : AuxNs4727 M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.aux_sym_281 (aux_sym_439 ((0 : K) : OnePoint K)) ((auxDef_5823 z φ).aux_decl_133 (n : ℝ≥0))

theorem aux_mono_lem_156 (𝔟 : AuxNs4727 M) (z : M.F) (n : ℕ) : Monotone (nnrealDef_193 𝔟 z n) := by
  intro φ φ' hφ
  refine AuxNs4727.aux_le_lem_8316 𝔟 det_ne_zero_lem_40 fun a => le_of_nnreal_lem_113 (fun b => ?_) _ a
  rw [aux_eq_lem_2038, aux_eq_lem_2038]
  exact z.anti (by linarith)

theorem nnreal_sum_le_lem (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586)
    (hψ : polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, nnrealDef_193 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      nnrealDef_193 (polyDef_86 F G (aux_sym_6382 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (det_ne_zero_lem_40 : (aux_sym_439 ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := PolyMatrixNs22.sum_le_lem_333 (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (auxDef_5823 z ((((r : ℕ) : ℝ) + θ) / e)).aux_decl_133 (n : ℝ≥0))
    ((auxDef_5823 ((e : ℝ≥0) • z) θ).aux_decl_133 ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have h_step_10954 : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((auxDef_5823 z ((((r : ℕ) : ℝ) + θ) / e)).aux_decl_133 (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [eq_of_nnreal_lem_484 (n : ℝ≥0) (auxDef_5823 z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), aux_eq_lem_2038]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((auxDef_5823 ((e : ℝ≥0) • z) θ).aux_decl_133 ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [eq_of_nnreal_lem_484 ((e * n : ℕ) : ℝ≥0) (auxDef_5823 ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), aux_eq_lem_2038]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, aux_sym_6440.aux_sym_10291 he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold nnrealDef_193
  rw [AuxNs4727.aux_eq_lem_9097 _ hg (aux_lem_15078 _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => AuxNs4727.aux_eq_lem_9097 𝔟 hg (aux_lem_15078 z _ n)]
  simp only [AuxNs4727.matrixDef_241]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    aux_eq_lem_5962 hFG hδ h_step_1602]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.aux_sym_332) = ((e * n : ℕ) : ℝ) * 𝔟.aux_sym_332 := by push_cast; ring
  linarith

theorem integral_sum_eq_lem_4 {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem nnreal_le_lem_14 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586)
    (hψ : polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.aux_sym_281 (aux_sym_439 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K))) z ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_281 (aux_sym_439 ((0 : K) : OnePoint K)) ((aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := aux_le_lem_1767 hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G)
      (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (det_ne_zero_lem_40 : (aux_sym_439 ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.aux_sym_281 (aux_sym_439 ((0 : K) : OnePoint K)) (z.aux_decl_133 (n : ℝ≥0)) ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_281 (aux_sym_439 ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).aux_decl_133 ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [AuxNs4727.integral_eq_lem_8 𝔟 hg z n, AuxNs4727.integral_eq_lem_8 _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => nnrealDef_193 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply aux_mono_lem_156
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, nnrealDef_193 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, nnrealDef_193 (polyDef_86 F G (aux_sym_6382 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [integral_sum_eq_lem_4 (aux_mono_lem_156 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (aux_mono_lem_156 _ _ _).intervalIntegrable fun θ _ => ?_
    exact nnreal_sum_le_lem hFG hδ h_step_1602 hψ he he1 z n θ
  have h_step_17064 := (AuxNs4727.tendsto_nhds_lem_165 𝔟 hg z).const_mul (e : ℝ)
  have h_step_33952 := (AuxNs4727.tendsto_nhds_lem_165 (polyDef_86 F G (aux_sym_6382 F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' h_step_17064 h_step_33952 hint

end aux_sym_10207.AuxNs1905.MeasureIntegralNs39
