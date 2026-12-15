module
public import Proofs.ArtinGalois.ArtinGaloisNs258ArtinGalois1332
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def IsExpNormExistsPred4 (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem CoreArithmeticNs3328.convex_measure_mem_lem_14 {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : CoreArithmeticNs3328 v F a)
    (hb : CoreArithmeticNs3328 v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem CoreArithmeticNs3328.matrix_linear_iff_lem_8 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : CoreArithmeticNs3328 v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem core_arithmetic_eq_lem_22450 : CoreArithmeticNs3328 v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem coeff_lt_lem_2 : CoreArithmeticNs3328 v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem core_arithmetic_prop_lem_3078 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : CoreArithmeticNs3328 v F a) (c : L) :
    CoreArithmeticNs3328 v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem core_arithmetic_exists_lem_306 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : IsExpNormExistsPred4 v q F) :
    ∃ a, CoreArithmeticNs3328 v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ core_arithmetic_eq_lem_22450⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have h_step_hyp_47216 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have IsPolyCoeffNatDegLePred6 : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le IsPolyCoeffNatDegLePred6
      _ < _ := by simpa using hN
  have h_mem_hyp_2696 : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (h_step_hyp_47216 α₀ h)
  obtain ⟨α₁, h_step_hyp_4326, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, h_mem_hyp_2696⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (h_step_hyp_47216 β hβ).le.trans (hmax α₀ h_mem_hyp_2696)

open Classical in
variable (v) in
def supp_eq_lem_16 (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, CoreArithmeticNs3328 v F a then h.choose else 0

theorem CoreArithmeticNs3328.core_arithmetic_eq_lem_12786 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : CoreArithmeticNs3328 v F a) :
    supp_eq_lem_16 v F = a := by
  have h : ∃ a, CoreArithmeticNs3328 v F a := ⟨a, ha⟩
  rw [supp_eq_lem_16, dif_pos h]
  exact h.choose_spec.convex_measure_mem_lem_14 ha

theorem core_arithmetic_prop_lem_1618 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : IsExpNormExistsPred4 v q F) :
    CoreArithmeticNs3328 v F (supp_eq_lem_16 v F) := by
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_306 hq hF
  rwa [ha.core_arithmetic_eq_lem_12786]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def mvpolyPolyDef_458 (hq : q < 1) (hτ : ∀ r, IsExpNormExistsPred4 v q (τ r)) (hG : ArtinGaloisStruct582) : Valuation A ℤᵐ⁰ where
  toFun r := supp_eq_lem_16 v (τ r)
  map_zero' := by rw [map_zero]; exact core_arithmetic_eq_lem_22450.core_arithmetic_eq_lem_12786
  map_one' := by rw [map_one]; exact coeff_lt_lem_2.core_arithmetic_eq_lem_12786
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (core_arithmetic_prop_lem_1618 hq (hτ r))
      (core_arithmetic_prop_lem_1618 hq (hτ s))).core_arithmetic_eq_lem_12786
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (core_arithmetic_prop_lem_1618 hq (hτ (r + s))).2
    show supp_eq_lem_16 v (τ (r + s)) ≤ max (supp_eq_lem_16 v (τ r)) (supp_eq_lem_16 v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((core_arithmetic_prop_lem_1618 hq (hτ r)).1 α)
      ((core_arithmetic_prop_lem_1618 hq (hτ s)).1 α))

theorem core_arithmetic_eq_lem_6930 (hq : q < 1) (hτ : ∀ r, IsExpNormExistsPred4 v q (τ r)) (hG : ArtinGaloisStruct582) (r : A) :
    mvpolyPolyDef_458 τ hq hτ hG r = supp_eq_lem_16 v (τ r) := rfl

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
