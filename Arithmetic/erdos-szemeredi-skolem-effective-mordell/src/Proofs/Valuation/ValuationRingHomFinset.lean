module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation20
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def auxDef_2499 (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem AuxNs5667.aux_lem_392 {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : AuxNs5667 v F a)
    (hb : AuxNs5667 v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem AuxNs5667.aux_iff_lem_18 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : AuxNs5667 v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem aux_lem_29041 : AuxNs5667 v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem aux_lem_1445 : AuxNs5667 v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem aux_lem_26277 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : AuxNs5667 v F a) (c : L) :
    AuxNs5667 v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem aux_exists_lem_124 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : auxDef_2499 v q F) :
    ∃ a, AuxNs5667 v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ aux_lem_29041⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have h_step_41736 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have aux_sym_8921 : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le aux_sym_8921
      _ < _ := by simpa using hN
  have h_step_34762 : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (h_step_41736 α₀ h)
  obtain ⟨α₁, h_step_3802, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, h_step_34762⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (h_step_41736 β hβ).le.trans (hmax α₀ h_step_34762)

open Classical in
variable (v) in
def aux_decl_535 (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, AuxNs5667 v F a then h.choose else 0

theorem AuxNs5667.aux_eq_lem_8254 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : AuxNs5667 v F a) :
    aux_decl_535 v F = a := by
  have h : ∃ a, AuxNs5667 v F a := ⟨a, ha⟩
  rw [aux_decl_535, dif_pos h]
  exact h.choose_spec.aux_lem_392 ha

theorem aux_lem_13752 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : auxDef_2499 v q F) :
    AuxNs5667 v F (aux_decl_535 v F) := by
  obtain ⟨a, ha⟩ := aux_exists_lem_124 hq hF
  rwa [ha.aux_eq_lem_8254]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def valuationDef_13 (hq : q < 1) (hτ : ∀ r, auxDef_2499 v q (τ r)) (hG : valuationDef_21) : Valuation A ℤᵐ⁰ where
  toFun r := aux_decl_535 v (τ r)
  map_zero' := by rw [map_zero]; exact aux_lem_29041.aux_eq_lem_8254
  map_one' := by rw [map_one]; exact aux_lem_1445.aux_eq_lem_8254
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (aux_lem_13752 hq (hτ r))
      (aux_lem_13752 hq (hτ s))).aux_eq_lem_8254
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (aux_lem_13752 hq (hτ (r + s))).2
    show aux_decl_535 v (τ (r + s)) ≤ max (aux_decl_535 v (τ r)) (aux_decl_535 v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((aux_lem_13752 hq (hτ r)).1 α)
      ((aux_lem_13752 hq (hτ s)).1 α))

theorem aux_eq_lem_4504 (hq : q < 1) (hτ : ∀ r, auxDef_2499 v q (τ r)) (hG : valuationDef_21) (r : A) :
    valuationDef_13 τ hq hτ hG r = aux_decl_535 v (τ r) := rfl

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
