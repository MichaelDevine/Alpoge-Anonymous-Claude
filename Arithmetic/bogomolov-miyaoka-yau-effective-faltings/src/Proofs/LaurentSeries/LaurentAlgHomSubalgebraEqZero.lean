import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentAlgHomFinsetEqZero
import Proofs.LaurentSeries.LaurentMatrixAlgHomEqZero

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentAlgHomNs3

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_of_laurent_alg_hom_lem_3 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem coeff_eq_zero_lem_18 {C : AuxStruct209 R g} (hE : C.AuxNs124) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [AuxStruct209.c] using this

private theorem aux_lem_8673 {k : ℕ} (h_step_41736 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) h_step_41736

theorem aux_lt_lem_1075 (hS : AuxNs347) {D D' : AuxStruct209 R g} (hg : 0 < g) (h_step_41736 : IsUnit (small g : R))
    (hD : D.AuxNs91) (hE : D.AuxNs124) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.finsetDef_398 D.aux_sym_7455 β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.aux_sym_7455) :
    (2 * g - h.1 < n → D'.aux_decl_124 h.1 = D.aux_decl_124 h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.aux_decl_124 h.1 = (2 * g : ℕ) * D.aux_decl_124 h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨h_step_4027, h_step_35492, h_step_26686, Φ, ⟨hΦ, h_step_35653⟩, aux_sym_875⟩ := hD'
  have h_step_45692 : IsUnit ((2 * g : ℕ) : R) :=
    aux_lem_8673 h_step_41736 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have h_step_2030 : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) aux_sym_875
    simp only [AuxStruct209.aux_sym_262, map_add, map_sum, eq_of_laurent_alg_hom_lem_27, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have h_step_17180 : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ (-(h'.1 : ℤ)) _ (coeff_eq_zero_lem_18 hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with h_step_18713
  have aux_sym_5024 : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (LaurentAlgHomNs2.coeff_eq_zero_of_laurent_alg_hom_lem_5 Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [h_step_2030, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [h_step_17180 h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← h_step_18713] at this
          push_cast at this ⊢
          linear_combination -this
        exact (h_step_45692.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have h_step_43576 := aux_sym_5024 n hn le_rfl
  have htop : D.top ∈ D.aux_sym_7455 := by
    have aux_sym_8036 : D.aux_sym_7455.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, h_step_51780⟩ := Finset.exists_mem_eq_sup D.aux_sym_7455 aux_sym_8036 id
    unfold AuxStruct209.top
    rw [h_step_51780]
    exact hi
  have hle : ∀ i ∈ D.aux_sym_7455, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have h_step_32622 : D'.top = D.top := by unfold AuxStruct209.top; rw [h_step_26686]
  have h_step_269 := h.2
  set J := D.top + 2 * g - h.1 with h_step_4891
  have h_step_55246 : J ∉ D.aux_sym_7455 := fun aux_sym_5952 => by have := hle J aux_sym_5952; omega
  have h_step_42058 : D'.AuxNs124 := LaurentMatrixNs2.of_laurent_alg_hom_lem_3 hS hD hE h_step_35492 h_step_26686 ⟨hΦ, h_step_35653⟩
  have h_step_39665 : Φ (D.f J) ∈ D'.ring := by
    rw [← h_step_35653]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have h_step_23171 : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.aux_sym_8234 J h_step_55246 J h_step_55246
    simpa using this
  obtain ⟨h_step_30801, h_step_1869⟩ := coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ (-(J : ℤ)) (D.f J) (coeff_eq_zero_lem_18 hE J)
  rw [h_step_23171] at h_step_1869
  have hδ := LaurentAlgHomNs2.coeff_eq_zero_of_laurent_alg_hom_lem_5 Φ hΦ n (by exact_mod_cast hn) h_step_43576 (-(J : ℤ)) (D.f J) (coeff_eq_zero_lem_18 hE J)
  simp only [← h_step_18713] at hδ
  have aux_sym_4200 : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.aux_decl_124 h.1 := by
    intro hw
    have hb := ((hS.aux_sym_9134 R g D' h_step_35492).1 (Φ (D.f J))).mp h_step_39665
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [h_step_30801 _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [h_step_1869, one_mul]
      simp only [AuxStruct209.aux_decl_124, h_step_32622]
      rfl
    · intro l hl h_step_17263
      have h_step_30278 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.aux_sym_7455
      · rw [h_step_35492.zero l (h_step_26686 ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [coeff_eq_zero_lem_18 h_step_42058 l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.aux_sym_8234 J h_step_55246 l hlg]
      simp [show l ≠ J by omega]
    · intro h_step_27904
      simp at h_step_27904
  have h_step_7364 : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.aux_decl_124 h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, AuxStruct209.aux_decl_124]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← aux_sym_4200 (by omega), h_step_7364, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (LaurentAlgHomNs2.coeff_eq_zero_of_laurent_alg_hom_lem_5 Φ hΦ n (by exact_mod_cast hn) h_step_43576 _ _ hy).2
    rw [h_step_2030, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ _ _ (coeff_eq_zero_lem_18 hE h.1)).2,         hD.aux_sym_8234 h.1 hh h.1 hh]
        simp
      · intro h' _ aux_sym_8036
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => aux_sym_8036 (Fin.ext e)
          have := h'.2
          rw [h_step_17180 h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← h_step_18713] at hc
    push_cast at hc ⊢
    linear_combination hc
  have h_step_6023 : J = D.top + n := by omega
  rw [← aux_sym_4200 (by omega), h_step_7364, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, h_step_23171, ← ha, h_step_6023]
  push_cast
  ring

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentAlgHomNs3
