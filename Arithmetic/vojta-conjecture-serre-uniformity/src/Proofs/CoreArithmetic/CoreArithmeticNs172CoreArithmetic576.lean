module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CombinatoricsGraph.CoreArithmeticNs172MatrixLinearEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem core_arithmetic_prop_lem_576 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : CoreArithmeticNs868 p A f φ) : CoreArithmeticNs868 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem coeff_lt_lem_12 (p : ℕ) : CoreArithmeticNs868 p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem sum_prod_mem_lem_36 {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, CoreArithmeticNs868 p (A i) (f i) (φ i)) :
    CoreArithmeticNs868 p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coeff_lt_lem_12 p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine core_arithmetic_prop_lem_576 (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem witt_mem_lem {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem core_arithmetic_mem_lem_804 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine witt_mem_lem.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem core_arithmetic_mem_lem_520 {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem core_arithmetic_exists_of_prime_coeff_lem (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ matrixZmodPrimeDef p) (h_mem_hyp_4048 : c * y = (p : ℂ) ^ M)
    (mvpoly_poly_tot_deg_le_lem_206 : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * zmodDef_236 p x.1 x.2 τ) ^ k = c)
    (matrix_linear_eq_lem_5150 : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs868 p (2 * p) (fun τ => (p : ℂ) ^ E * zmodDef_236 p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ matrixZmodPrimeDef p ∧ β' n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m * zmodDef_236 p a b τ) β ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m / zmodDef_236 p a b τ) β' := by
  classical
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := matrixZmodPrimeDef p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * zmodDef_236 p x.1 x.2 τ with hV
  have h_le_hyp_1510 : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ CoreArithmeticNs868 p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, h_prod_mem_hyp_30, hβ⟩ := matrix_linear_eq_lem_5150 x hx
      exact ⟨β, fun _ => ⟨witt_mem_lem.2 h_prod_mem_hyp_30, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using h_le_hyp_1510
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : CoreArithmeticNs868 p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * zmodDef_236 p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    core_arithmetic_prop_lem_576 (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).sum_mem_lem_8 ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : CoreArithmeticNs868 p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    sum_prod_mem_lem_36 hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : CoreArithmeticNs868 p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).sum_mem_lem_8 _
  have h₂ : CoreArithmeticNs868 p A₂ (fun τ => (p : ℂ) ^ (M + E) / zmodDef_236 p a b τ) φ₂ := by
    refine core_arithmetic_prop_lem_576 (fun τ => ?_) h₂'
    have hτ := mvpoly_poly_tot_deg_le_lem_206 τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have h_dvd_hyp_170 : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : zmodDef_236 p a b τ ≠ 0 := by
      intro h0
      apply h_dvd_hyp_170
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * h_mem_hyp_4048
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine witt_mem_lem.1 (S.mul_mem (S.pow_mem core_arithmetic_mem_lem_520 _)
      (S.mul_mem (core_arithmetic_mem_lem_804 (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine witt_mem_lem.1 (S.mul_mem (S.pow_mem core_arithmetic_mem_lem_520 _)
      (S.mul_mem (core_arithmetic_mem_lem_804 (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.core_arithmetic_prop_lem_926 A₂
    exact ⟨h.complex_analytic_prop_of_matrix_zmod_lem_2 hp, h⟩
  · have h := h₂.core_arithmetic_prop_lem_926 (2 * p)
    rw [add_comm] at h
    exact ⟨h.complex_analytic_prop_of_matrix_zmod_lem_2 hp, h⟩

theorem core_arithmetic_eq_lem_23338 (hS : IsMvpolyPolySumExistsPred4) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) : IsPrimeZmodExistsPred22 := by
  intro p _ a b ha hb hab hab'
  refine ⟨matrix_linear_ne_of_prime_zmod_lem_4 p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, h_mem_hyp_4048, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    prod_zmod_exists_of_prime_lem_2 hS matrix_eq_zero_lem_168 p a b ha hb hab hab'
  refine core_arithmetic_exists_of_prime_coeff_lem p _ a b s k M c y hs hk hc hyR h_mem_hyp_4048 mvpoly_poly_tot_deg_le_lem_206 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', h_prod_mem_hyp_30, hβ, -⟩ := coeff_exists_of_prime_zmod_lem_2 p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, h_prod_mem_hyp_30, hβ⟩

end Corollaries.CoreArithmeticNs172
