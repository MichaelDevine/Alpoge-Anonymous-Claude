module
public import Proofs.Measure.MeasureIntegralFilterIff2
public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs3783
variable {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R R' : ℝ}

theorem aux_sym_7862 (hy : AuxNs3783 y δ R) : y.AuxNs381 R :=
  ⟨fun _ ha => top_unique (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem aux_lem_33218 (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.AuxNs381 R) : AuxNs3783 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem aux_lem_11740 (hy : AuxNs3783 y δ R) (h : R ≤ R') : AuxNs3783 y δ R' :=
  aux_lem_33218 hy.1 ⟨fun a ha => (aux_sym_7862 hy).low a (by linarith), fun a ha => (aux_sym_7862 hy).high a (by linarith)⟩

theorem aux_lem_26789 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) : AuxNs3783 y δ (⌊R / δ⌋₊ * δ) := by
  have hN : R < (⌊R / δ⌋₊ + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  refine ⟨hy.1, top_unique ?_, fun a ha => ?_⟩
  · calc ⊤ = y.step (δ * ⌈-R / δ⌉) := by rw [← hy.1 (-R), hy.2.1]
      _ ≤ _ := y.anti ?_
    have c : -(⌊R / δ⌋₊ : ℝ) ≤ ⌈-R / δ⌉ := by
      exact_mod_cast (Int.le_ceil_iff (z := -(⌊R / δ⌋₊ : ℤ))).2 (by push_cast; rw [lt_div_iff₀ hδ]; linarith)
    linarith [mul_le_mul_of_nonneg_left c hδ.le]
  · have c : (⌊R / δ⌋₊ : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have c' : (⌊R / δ⌋₊ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.add_one_le_iff.2 c
    rw [hy.1 a]
    exact hy.2.2 _ (by linarith [mul_le_mul_of_nonneg_left c' hδ.le])

theorem aux_lem_204 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h | h
  · exact .inl ((aux_sym_7862 hy).low a h)
  rcases le_or_gt a R with h' | h'
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;>
      exact (div_le_div_iff_of_pos_right hδ).2 (by linarith)
  · exact .inr (.inl (hy.2.2 a h'))

theorem aux_decl_211 {L' : Type} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (hy : AuxNs3783 y δ R) :
    AuxNs3783 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht y) δ R :=
  ⟨fun a => by rw [aux_sym_6440.aux_sym_824, aux_sym_6440.aux_sym_824, ← hy.1 a], by rw [aux_sym_6440.aux_sym_824, hy.2.1, ht],
    fun a ha => by rw [aux_sym_6440.aux_sym_824, hy.2.2 a ha]; exact aux_sym_7861.aux_eq_lem_16269 (by rw [aux_sym_6589, aux_sym_7861.val_bot])⟩
end AuxNs3783

namespace aux_sym_6440
variable {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R : ℝ}

theorem aux_lem_19094 (hδ : 0 < δ) (hR : y.AuxNs381 R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    AuxNs3783 ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) δ (R + 2 * δ) := by
  have e : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by
    rw [aux_sym_3903, aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
  refine ⟨fun a => by rw [e, e, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast],
    (e _).trans (hR.low _ ?_), fun a ha => (e a).trans (hR.high _ ?_)⟩
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-(R + 2 * δ) / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.2]
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.1]

theorem integral_le_lem_40 (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.aux_decl_82 δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hy
  have gi := integrable_lem_55 hy χ h₀ h₁
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun θ => δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (y.step (θ + δ * i)) :=
    ⟨_, rfl⟩
  have F : ∀ θ ∈ Icc 0 δ, ∫ a, χ ((y.aux_decl_82 δ θ hδ).step a) = G θ := fun θ hθ => by
    have c := fun a : ℝ => mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    have c' := fun a : ℝ => mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    simp only [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at c c'
    calc ∫ a, χ ((y.aux_decl_82 δ θ hδ).step a) = ∫ a, (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) (a - θ) := by
          simp only [aux_eq_lem_12189]
      _ = ∫ t, χ (y.step (θ + δ * ⌈t / δ⌉)) := integral_sub_right_eq_self (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) θ
      _ = G θ := by
          rw [integral_finset_eq_lem_2 (f := fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) hδ (r := K)
            (fun a => by simp only [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast])
            (fun a ha => by rw [hR.low _ (by linarith [c a, hθ.2]), h₁])
            (fun a ha => by rw [hR.high _ (by linarith [c' a, hθ.1]), h₀]), hG]
          simp only [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
  have aux_sym_3364 : ∀ N : ℕ, ∑ i ∈ Finset.Ioc (-(K : ℤ)) (-K + N), ∫ x in (δ * i)..(δ + δ * i), χ (y.step x) =
      ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (-(K : ℤ) + N + 1 : ℤ)), χ (y.step x) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have e : Finset.Ioc (-(K : ℤ)) (-K + (N + 1 : ℕ)) = insert (-(K : ℤ) + N + 1) (Finset.Ioc (-(K : ℤ)) (-K + N)) := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm, ih,
        intervalIntegral.integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      congr 1
      push_cast
      ring
  have aux_sym_5294 : Integrable G := by
    rw [hG]; exact (integrable_finsetSum _ fun i _ => gi.comp_add_right _).const_mul δ
  have avg : ∫ θ in (0)..δ, G θ = δ * ∫ a, χ (y.step a) := by
    have supp : ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (K + 1 : ℤ)), χ (y.step x) = ∫ a, χ (y.step a) := by
      refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hn
      rcases not_and_or.1 hn with h' | h'
      · have := not_lt.1 h'
        push_cast at this
        exact hx (by rw [hR.low x (by linarith), h₁])
      · have := not_le.1 h'
        push_cast at this
        exact hx (by rw [hR.high x (by linarith), h₀])
    have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
    have := aux_sym_3364 (2 * K)
    rw [e₁] at this
    simp only [hG]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => (gi.comp_add_right _).intervalIntegrable, ← supp, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_comp_add_right (fun x => χ (y.step x)), zero_add]
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  have pos : 0 < ∫ θ in (0)..δ, (G θ - ∫ a, χ (y.step a)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (aux_sym_5294.intervalIntegrable.sub intervalIntegrable_const)
      (fun θ hθ => sub_pos.2 ((F θ ⟨hθ.1.le, hθ.2.le⟩) ▸ H θ ⟨hθ.1.le, hθ.2⟩)) hδ
  rw [intervalIntegral.integral_sub aux_sym_5294.intervalIntegrable intervalIntegrable_const, avg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at pos
  linarith
end aux_sym_6440

namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem integral_log_le_lem_6 (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R)
    (hz : AuxNs3783 z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.aux_sym_139 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.aux_decl_418 hδ hR aux_sym_10730 aux_sym_403 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.aux_lem_26789 hδ
  have hz' := hz.aux_lem_26789 hδ
  rw [hy'.integral_lem_8 hδ χ h₀ h₁ le_rfl, hz'.integral_lem_8 hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').integral_lem_8 hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end AuxNs273
end aux_sym_4249
