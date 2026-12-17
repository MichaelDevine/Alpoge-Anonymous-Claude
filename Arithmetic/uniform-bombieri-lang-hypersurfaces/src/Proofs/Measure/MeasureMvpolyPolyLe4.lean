import Proofs.Measure.MeasureMvpolyPolyEq6
import Proofs.Measure.MeasureMvpolyComplex13

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs5491
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem poly_complex_le_lem_6 {e : ℕ} (he : 0 < e) {u : ℂ → ℝ} {a c : ℝ}
    (hu : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |u s - a * Real.log (‖s‖ ^ 2)| ≤ c) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), |∑ s ∈ Polynomial.nthRootsFinset e t, u s - a * Real.log (‖t‖ ^ 2)| ≤ e * c := by
  obtain ⟨ρ, hA, hρ⟩ := ((AuxNs329.eventually_nhds_subset_of_complex_lem he hu).and self_mem_nhdsWithin).exists
  filter_upwards [AuxNs329.complex_nhds_ne_lem one_pos hρ] with t ht
  have hcard := AuxNs329.poly_card_eq_of_complex_lem he ht.1
  have aux_sym_7719 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have hsum : a * Real.log (‖t‖ ^ 2) = ∑ s ∈ Polynomial.nthRootsFinset e t, a * Real.log (‖s‖ ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => a * Real.log (‖t‖ ^ 2) / e) fun s hs => by
      rw [← (Polynomial.mem_nthRootsFinset he t).1 hs, norm_pow, pow_right_comm, Real.log_pow _ e]
      field_simp]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ aux_sym_7719]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun s hs => hA ?_).trans_eq ?_)
  · have hs' := (Polynomial.mem_nthRootsFinset he t).1 hs
    refine ⟨fun h0 => ht.1 (by rw [← hs', h0, zero_pow he.ne']), ?_⟩
    rw [← norm_pow, hs']
    simpa using ht.2
  · rw [hcard, nsmul_eq_mul]

theorem complex_eventually_le_of_mvpoly_lem (h : C.mvpolyComplexContinuousDef β e σ r) {φ : X → ℝ} {a : Fin k → ℝ}
    (ha : ∀ i, complexEventuallyNhdsDef_13 (σ i) φ (a i)) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |∑ᶠ x ∈ C.aux_sym_124 (fun _ => complexOptionDef_17 b 1 t), φ x - (∑ i with β i = b, a i) * Real.log (‖t‖ ^ 2)| ≤ c := by
  choose c hc using ha
  refine ⟨∑ i with β i = b, e i * c i, ?_⟩
  filter_upwards [AuxNs329.complex_nhds_ne_lem one_pos h.1,
    eventually_all.2 fun i => poly_complex_le_lem_6 (h.2.2.1 i).1 (hc i)] with t ht hi
  rw [AuxNs329.poly_sum_eq_of_mvpoly_lem h hb ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

theorem sum_le_of_mvpoly_complex_lem (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {φ : X → ℝ} (hφ : ContinuousOn φ C.Ω) :
    ∃ c, ∀ z ∈ K, |∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), φ x| ≤ c :=
  hK.exists_bound_of_continuousOn ((mvpoly_continuous_ne_zero_lem sh hC hφ).comp
    (f := fun (z : ℂ) (_ : Fin 1) => z) (by fun_prop) hΔ)

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs5491
