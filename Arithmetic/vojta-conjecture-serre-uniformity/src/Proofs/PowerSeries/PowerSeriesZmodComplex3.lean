module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries10
public import Proofs.PowerSeries.PowerSeriesComplexNorm
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.PowerSeries.PowerSeriesComplexDeriv2

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem power_series_of_complex_lem_2 (p : ℕ) (c : ℂ) :
    AuxNs1619 p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  convert hasSum_single (0 : ℕ) _ using 1
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

private theorem prod_mem_of_power_series_complex_lem_2 {ι : Type*} {p A : ℕ} (hp : 0 < p) (t : Finset ι)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, AuxNs1619 p A (f i) (φ i)) :
    AuxNs1619 p (t.card * A) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using power_series_of_complex_lem_2 p 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem zmod_complex_ne_zero_lem_4 (hS : mvpolyPolyRingHomDef) (aux_sym_5952 : complexDef_569) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k m : ℕ) (c y : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      c ≠ 0 ∧ y ∈ aux_sym_540 p ∧ c * y = (p : ℂ) ^ m ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ) ^ k = c := by
  classical
  obtain ⟨s, k, c, aux_sym_10975, hk, hs, hc⟩ := zmod_complex_ne_zero_lem_2 hS aux_sym_5952 p a b ha hb hab hab'
  have hp : 0 < p := (aux_lem_19523 p).pos
  have aux_sym_4200 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      x ∈ s → (∀ n, PowerSeries.coeff n β ∈ aux_sym_540 p) ∧
        AuxNs1619 p (2 * p) (fun τ => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ) β ∧
        y ∈ aux_sym_540 p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
        PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨h1, h2, h3, h4⟩ := hs x hx
      obtain ⟨β, r, m, y, H⟩ := power_series_complex_eq_zero_of_zmod_lem_2 p x.1 x.2 h1 h2 h3 h4
      exact ⟨β, r, m, y, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose β r m y hβ using aux_sym_4200
  have hfac : ∀ x, ∃ γ : PowerSeries ℂ, x ∈ s → β x = PowerSeries.X ^ r x * γ := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨γ, hγ⟩ := PowerSeries.X_pow_dvd_iff.2 (hβ x hx).2.2.2.1
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose γ hγ using hfac
  have hlead : ∀ x ∈ s, PowerSeries.coeff 0 (γ x) = PowerSeries.coeff (r x) (β x) := by
    intro x hx
    rw [hγ x hx]
    have := PowerSeries.coeff_X_pow_mul (γ x) (r x) 0
    rw [zero_add] at this
    exact this.symm
  have aux_sym_8036 : ∀ x ∈ s, PowerSeries.coeff (r x) (β x) ≠ 0 := by
    intro x hx h0
    have := (hβ x hx).2.2.2.2
    rw [h0, zero_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne') this.symm
  set R := k * ∑ x ∈ s, r x with hR
  set G := (∏ x ∈ s, γ x) ^ k with hG
  set B := k * (s.card * (2 * p)) with hB
  have hFG : (∏ x ∈ s, β x) ^ k = PowerSeries.X ^ R * G := by
    rw [Finset.prod_congr rfl hγ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow,
      ← pow_mul, mul_comm (∑ x ∈ s, r x) k]
  have h_step_41509 : PowerSeries.coeff 0 G = (∏ x ∈ s, PowerSeries.coeff (r x) (β x)) ^ k := by
    rw [hG, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_prod,
      Finset.prod_congr rfl fun x hx => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hlead x hx]]
  have h_step_5871 : PowerSeries.coeff 0 G ≠ 0 := by
    rw [h_step_41509]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 aux_sym_8036)
  have h1 : AuxNs1619 p B (fun _ => c) ((∏ x ∈ s, β x) ^ k) := by
    have H := (prod_mem_of_power_series_complex_lem_2 hp s (fun x τ => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ) β
      fun x hx => (hβ x hx).2.1).pow hp k
    have h_step_55675 : (fun τ => (∏ x ∈ s, (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ) ^ k) = fun _ => c :=
      funext hc
    rw [h_step_55675] at H
    exact H
  have h2 : AuxNs1619 p B (fun _ => c) (PowerSeries.X ^ B * PowerSeries.C c) := by
    have H := (power_series_of_complex_lem_2 p c).power_series_of_complex_lem_3 B
    rwa [zero_add] at H
  have heq := h1.aux_lem_392 hp h2
  rw [hFG] at heq
  have h_step_36023 := congrArg (PowerSeries.coeff R) heq
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at h_step_36023
  simp only [le_refl, ite_true, Nat.sub_self] at h_step_36023
  have aux_sym_4071 : c = PowerSeries.coeff 0 G := by
    split_ifs at h_step_36023
    · exact h_step_36023.symm
    · exact absurd h_step_36023 h_step_5871
    · exact absurd h_step_36023 h_step_5871
  refine ⟨s, k, k * ∑ x ∈ s, m x, c, (∏ x ∈ s, y x) ^ k, aux_sym_10975, hk, hs, ?_, ?_, ?_, hc⟩
  · rw [aux_sym_4071]
    exact h_step_5871
  · exact pow_mem (prod_mem fun x hx => (hβ x hx).2.2.1) k
  · rw [aux_sym_4071, h_step_41509, ← mul_pow, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun x hx => (hβ x hx).2.2.2.2, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm]

end AuxNs3019.AuxNs345
