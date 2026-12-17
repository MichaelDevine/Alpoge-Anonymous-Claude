module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.PowerSeries.PowerSeriesZmodComplex3

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem of_power_series_complex_lem_2 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : AuxNs1619 p A f φ) : AuxNs1619 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem aux_lem_6575 (p : ℕ) : AuxNs1619 p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem prod_mem_of_power_series_complex_lem_2 {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, AuxNs1619 p (A i) (f i) (φ i)) :
    AuxNs1619 p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_6575 p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine of_power_series_complex_lem_2 (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem aux_iff_lem_36 {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem power_series_mem_of_subring_complex_lem_2 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine aux_iff_lem_36.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem power_series_complex_mem_of_subring_lem {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem complex_mem_of_power_series_zmod_lem (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ aux_sym_540 p) (h_step_52055 : c * y = (p : ℂ) ^ M)
    (aux_sym_8200 : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * zmodComplexDef_13 p x.1 x.2 τ) ^ k = c)
    (aux_sym_4200 : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ aux_sym_540 p) ∧
      AuxNs1619 p (2 * p) (fun τ => (p : ℂ) ^ E * zmodComplexDef_13 p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ aux_sym_540 p ∧ β' n ∈ aux_sym_540 p) ∧
      AuxNs6518 p A (fun τ => p ^ m * zmodComplexDef_13 p a b τ) β ∧
      AuxNs6518 p A (fun τ => p ^ m / zmodComplexDef_13 p a b τ) β' := by
  classical
  have hp : 0 < p := (aux_lem_19523 p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := aux_sym_540 p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * zmodComplexDef_13 p x.1 x.2 τ with hV
  have h_step_5570 : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ AuxNs1619 p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, h_step_37646, hβ⟩ := aux_sym_4200 x hx
      exact ⟨β, fun _ => ⟨aux_iff_lem_36.2 h_step_37646, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using h_step_5570
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : AuxNs1619 p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * zmodComplexDef_13 p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    of_power_series_complex_lem_2 (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).aux_lem_188 ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : AuxNs1619 p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    prod_mem_of_power_series_complex_lem_2 hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : AuxNs1619 p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).aux_lem_188 _
  have h₂ : AuxNs1619 p A₂ (fun τ => (p : ℂ) ^ (M + E) / zmodComplexDef_13 p a b τ) φ₂ := by
    refine of_power_series_complex_lem_2 (fun τ => ?_) h₂'
    have hτ := aux_sym_8200 τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have h_step_38647 : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : zmodComplexDef_13 p a b τ ≠ 0 := by
      intro h0
      apply h_step_38647
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * h_step_52055
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine aux_iff_lem_36.1 (S.mul_mem (S.pow_mem power_series_complex_mem_of_subring_lem _)
      (S.mul_mem (power_series_mem_of_subring_complex_lem_2 (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine aux_iff_lem_36.1 (S.mul_mem (S.pow_mem power_series_complex_mem_of_subring_lem _)
      (S.mul_mem (power_series_mem_of_subring_complex_lem_2 (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.power_series_of_complex_lem_3 A₂
    exact ⟨h.aux_sym_7205 hp, h⟩
  · have h := h₂.power_series_of_complex_lem_3 (2 * p)
    rw [add_comm] at h
    exact ⟨h.aux_sym_7205 hp, h⟩

theorem aux_lem_30211 (hS : mvpolyPolyRingHomDef) (aux_sym_5952 : complexDef_569) : zmodComplexDef_18 := by
  intro p _ a b ha hb hab hab'
  refine ⟨ne_of_zmod_lem_11 p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, h_step_52055, aux_sym_8200⟩ :=
    zmod_complex_ne_zero_lem_4 hS aux_sym_5952 p a b ha hb hab hab'
  refine complex_mem_of_power_series_zmod_lem p _ a b s k M c y hs hk hc hyR h_step_52055 aux_sym_8200 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', h_step_37646, hβ, -⟩ := power_series_complex_eq_zero_of_zmod_lem_2 p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, h_step_37646, hβ⟩

end AuxNs3019.AuxNs345
