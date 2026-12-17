module
public import Proofs.General.AuxLemmas67
public import Proofs.NumberField.NumberFieldPolyRingHomLe5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial aux_sym_5167.aux_sym_10678.Core AuxNs3125

def auxDef_13072 (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : AuxNs2220 ℚ η ζ} (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def AuxNs2220.AuxNs4126.complexDef_290 (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def AuxNs2220.AuxNs4126.complexDef_567 (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem AuxNs2220.AuxNs4126.aux_lem_24359 {a : A} (ha : S.complexDef_290 a₀ τ a) (i : ζ) : S.complexDef_567 a₀ τ i (S.s i a) := by
  have h1 := S.aux_sym_5344 i a
  have h2 := S.aux_sym_5344 i a₀
  rw [← aeval_def] at h1 h2
  unfold AuxNs2220.AuxNs4126.complexDef_567
  rw [← h1, ← h2]
  exact aux_sym_10927 τ _ ha

theorem AuxNs2220.AuxNs4126.norm_exp_le_of_poly_lem {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (h_step_55487 : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.aux_sym_5578 i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (h_step_18726 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.aux_sym_5578 i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (h_step_47962 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (h_step_7003 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (h_step_22028 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (h_step_42541 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_step_54316 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (h_step_14283 : ∀ i σ, S.complexDef_567 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_step_2789 : ∀ i σ, ¬ S.complexDef_567 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (h_step_5961 : ∀ a, S.complexDef_290 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (h_step_37525 : ∀ a, ¬ S.complexDef_290 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : aux_sym_2427 L η ζ A E) (hT : (S.aux_sym_84 θ e' e 1 β).AuxNs1035 T) (h_step_1921 : T.AuxNs149 k₁ k₂) :
    ∀ t ∈ T.aux_sym_4531, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, h_step_45884, hi, ha⟩ := hT
  dsimp only [AuxNs2220.AuxNs4126.aux_sym_84, AuxNs2220.aux_sym_84] at hs hvp h_step_45884 hi ha
  rw [map_one] at hvp
  obtain ⟨h_step_20125, h_step_48663, h_step_9194⟩ := h_step_1921
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have h_step_21478 : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have h_step_27841 : ∀ i σ, T.aux_sym_5344 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have h_step_9833 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have h_step_36618 : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.aux_sym_5578 i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← h_step_21478, (hi i σ).2.2, aeval_def]
  have h_step_14180 : ∀ a, T.aux_sym_2 a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have h_step_31741 : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← h_step_21478, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← h_step_21478, (ha a).2.2 j, aeval_def]
  have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have h_step_28678 : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := exp_le_lem_82 δ
  have h_step_9775 : (δ : ℝ) + 1 ≤ 3 ^ δ := aux_le_lem_7321 δ
  have h_step_29080 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have h_step_21099 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h_step_9279 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h_step_45557 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have aux_sym_10642 : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le h_step_47962
  have h_step_49034 : (0 : ℝ) < β := aux_sym_10642.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold aux_sym_2427.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ h_step_36883 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, h_step_27841, h_step_27841]; exact h_step_22028 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have h_step_30656 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have h_step_10085 : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← h_step_10085]; exact norm_le_of_ring_hom_complex_lem_15 τ h_step_30656 (by rw [(h_step_20125 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have aux_sym_8976 : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_step_9833]
      exact mul_le_mul (h_step_42541 _ _) (hg' _ _) h_step_30656.le (norm_nonneg _)
    refine (norm_le_of_ring_hom_complex_lem_15 τ (by positivity) (by rw [(h_step_20125 i a).2, hvp]) aux_sym_8976).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have h_step_52738 : ∀ i a, S.complexDef_290 a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have aux_sym_8976 : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_step_9833, hs]
      exact mul_le_mul (h_step_14283 _ _ (S.aux_lem_24359 a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) h_step_30656.le
        (norm_nonneg _)
    refine (norm_le_of_ring_hom_complex_lem_15 τ (by positivity) (by rw [(h_step_20125 i a).2, hvp]) aux_sym_8976).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have h_step_48919 : ‖τ T.aux_sym_8261‖ ≤ 2 := by
    have h := norm_le_of_ring_hom_complex_lem_15 τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [h_step_9194, hvp])
      (by simp only [h_step_14180]; exact hsum)
    norm_num at h; exact h
  have h_step_34208 : ‖τ T.β‖ = β := by
    rw [h_step_45884, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg h_step_49034.le]
  have h_step_22354 : ∀ a, ‖τ (T.aux_sym_7971 a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (h_step_48663 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, h_step_34208] at h
    exact h
  have h_step_10091 : ∀ a, ‖τ (T.aux_sym_7971 a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := h_step_22354 a
    rw [h_step_31741] at h1
    have h2 := hbe a
    have aux_sym_2439 := norm_nonneg (τ (T.aux_sym_7971 a))
    have : ‖τ (T.aux_sym_7971 a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (h_step_47962.trans hβ) aux_sym_2439).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.aux_sym_7971 a)‖ = ‖τ (T.aux_sym_7971 a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), h_step_45557, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have h_step_40163 : ∀ a, S.complexDef_290 a₀ τ a → ‖τ (T.aux_sym_7971 a)‖ ≤ 1 := by
    intro a hb
    have h1 := h_step_22354 a
    rw [h_step_31741, norm_aeval_eq_of_number_field_lem τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.aux_sym_7971 a)‖ * β ≤ 1 * β) h_step_49034
  set G := Real.exp (h + 2 * δ + 3) with hG
  have h_step_23409 : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have aux_sym_2947 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have aux_sym_4939 : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [h_step_23409]
    have h_step_53731 : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul h_step_9279 h_step_28678 (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right h_step_53731 (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have aux_sym_7114 : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have aux_sym_7803 : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have h_step_811 : (2 : ℝ) ≤ G := by linarith
  have h_step_17688 : ∀ j a, ‖τ (T.aux_sym_6666 j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.aux_eq_lem_3688 j a
    rw [hw, map_mul, norm_mul, h_step_14180]
    by_cases hb : S.complexDef_290 a₀ τ a
    · have h_step_2971 : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) h_step_29080
      have h_step_29070 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_step_40163 a hb]
        · rw [hyT, norm_aeval_eq_of_number_field_lem τ _ _ hb]; linarith [hy0 l]
        · rw [h_step_27841]; linarith [h_step_7003 i (T.s i a)]
        · linarith [hia i a]
        · linarith [h_step_52738 i a hb]
      have he := h_step_5961 a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have h_step_33515 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_step_10091 a]
        · rw [hyT]; linarith [hy l a]
        · rw [h_step_27841]; linarith [h_step_7003 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := h_step_37525 a hb
      have aux_sym_4595 : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := aux_sym_4595.trans (by linarith)
  have h_step_16707 : ∀ i σ, ‖τ (T.aux_sym_5344 i σ)‖ ≤ G := fun i σ => by rw [h_step_27841]; linarith [h_step_7003 i σ]
  have h_step_24138 : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [h_step_9833]; linarith [h_step_54316 i σ]
  have h_step_21793 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, h_step_9833, h_step_36618]
    by_cases hb : S.complexDef_567 a₀ τ i σ
    · rw [norm_aeval_eq_of_number_field_lem τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (h_step_54316 i σ) (h_step_18726 i) (norm_nonneg _) (by norm_num)
        _ ≤ G := aux_sym_7803
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (h_step_2789 i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, h_step_45557]; linarith
  have h_step_25770 : ‖τ T.aux_sym_8261‖ ≤ G := by linarith
  exact T.norm_le_of_ring_hom_complex_lem_12 τ δ c G (by linarith) hA hE hc h_step_17688 h_step_16707 h_step_24138 h_step_21793 h_step_25770

end

namespace AuxNs3125

theorem aux_le_lem_6442 (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ auxDef_13072 δ k₂ c := by
  unfold auxDef_13072
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem aux_le_lem_2348 {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (aux_sym_1930 : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ auxDef_13072 δ k₂ c * (B + 1) := by
  have hC := aux_le_lem_6442 δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ auxDef_13072 δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem exp_le_lem_8 (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (auxDef_13072 δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := exp_le_lem_72 (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have h_step_366 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ auxDef_13072 δ k₂ c := by
    unfold auxDef_13072
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ auxDef_13072 δ k₂ c * h :=
    mul_le_mul_of_nonneg_right h_step_366 hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end AuxNs3125

theorem galois_number_field_ne_zero_lem (h_step_10155 : numberFieldPolyRingHomDef) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : AuxNs2220 ℚ η ζ)
    (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.aux_sym_5578 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.aux_sym_5578 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, aux_sym_270 δ ((auxDef_13072 δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.aux_sym_84 θ e' e vp β).AuxStruct27 k₂ ∧
      (∀ T, (S.aux_sym_84 θ e' e vp β).AuxNs1035 T → T.AuxNs149 k₁ k₂ → ∀ t ∈ T.aux_sym_4531, ‖τ t‖ ≤ Real.exp ((auxDef_13072 δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ h_step_16647 hy0 h_step_18726
  classical
  simp only [v] at hΘ hρ h_step_16647 hy0 h_step_18726 ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h_step_28678 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_step_19585 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_step_28678
  have h_step_39519 : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have h_step_19507 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have h_step_37164 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have h_step_32836 : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have aux_sym_6142 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h_step_17353 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ aux_sym_4554 b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    poly_norm_le_of_number_field_lem h_step_10155 (numberFieldPolyAlgHomDef_3 (𝒞.aux_sym_7331 i) (S.ρ i) (S.inj.2 i) (S.aux_sym_9828.2 i) (S.s i a₀)) τ B 2
      (complexFinsetCardDef_3 fun σ => τ (S.ρ i σ)) hB (by norm_num) (complex_eq_lem_265 _)
      (complex_eq_of_number_field_poly_lem τ (𝒞.aux_sym_7331 i) (S.ρ i) (S.aux_sym_9828.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_card_le_of_complex_lem_26 (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [h_step_39519 i])⟩)
      (fun σ σ' aux_sym_8036 => (hρ i σ).2.2 σ' (Ne.symm aux_sym_8036))
  choose θ h_step_35984 h_step_47741 h_step_50379 using h_step_17353
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h_step_28018 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      aux_sym_4554 b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - auxDef_10958 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    poly_norm_le_of_number_field_lem h_step_10155 (numberFieldPolyAlgHomDef_3 (𝒞.aux_sym_7331 i) (S.ρ i) (S.inj.2 i) (S.aux_sym_9828.2 i) (S.s i a₀)) τ B (B + 2)
      (auxDef_10958 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (complex_eq_lem_644 _ _ _)
      (complex_eq_of_number_field_poly_lem τ (𝒞.aux_sym_7331 i) (S.ρ i) (S.aux_sym_9828.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_le_of_complex_lem_17 _ (by simp) hr1 _).trans (by linarith [h_step_39519 i])⟩)
      (fun σ σ' aux_sym_8036 => (hρ i σ).2.2 σ' (Ne.symm aux_sym_8036))
  choose e' h_step_15571 h_step_52341 h_step_6453 using h_step_28018
  obtain ⟨NE, h_step_55487⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, h_step_37817, h_step_19857, h_step_39253⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      aux_sym_4554 b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - auxDef_10958 (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    poly_norm_le_of_number_field_lem h_step_10155 (numberFieldPolyAlgHomDef_3 𝒞.W S.Θ S.inj.1 S.aux_sym_9828.1 a₀) τ B NE (auxDef_10958 (τ (S.Θ a₀)) 1 0) hB
      (by rw [h_step_55487]; linarith) (complex_eq_lem_644 _ _ _) (complex_eq_of_number_field_poly_lem τ 𝒞.W S.Θ S.aux_sym_9828.1)
      (fun a => ⟨(hΘ a).1, (norm_le_of_complex_lem_17 _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' aux_sym_8036 => (hΘ a).2.2.2 a' (Ne.symm aux_sym_8036))
  obtain ⟨β, h_step_10953, h_step_6493, h_step_51269⟩ := le_of_exp_lem_18 _ B hB h_step_16647 (hΘ a₀).2.1
  have h_step_49034 : (0 : ℝ) < β := ((Real.exp_pos _).trans_le h_step_16647).trans_le h_step_10953
  have h_step_45916 : β ≠ 0 := by exact_mod_cast h_step_49034.ne'
  have h_step_7003 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := norm_card_le_of_complex_lem_26 _ σ
    linarith [h_step_50379 i σ, h_step_37164 i]
  have h_step_22028 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' aux_sym_8036
    have h3 : 1 ≤ ‖complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      norm_le_of_complex_lem_31 (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) aux_sym_8036
    have h4 := norm_sub_le_norm_sub_add_norm_sub (complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have aux_sym_10106 := norm_sub_rev (complexFinsetCardDef_3 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [h_step_50379 i σ, h_step_50379 i σ']
  have h_step_42233 : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_step_8313 : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_step_47030 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans h_step_19585
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h_step_42414 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_step_11702 : ∀ i σ, (S.complexDef_567 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.complexDef_567 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := h_step_6453 i σ
    rw [h_step_47030] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [auxDef_10958, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [auxDef_10958, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_step_42233]
  have h_step_14283 : ∀ i σ, S.complexDef_567 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (h_step_11702 i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h_step_2789 : ∀ i σ, ¬ S.complexDef_567 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (h_step_11702 i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [h_step_8313, h_step_42233]
    linarith
  have h_step_42541 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.complexDef_567 a₀ τ i σ
    · linarith [h_step_14283 i σ hb]
    · have h := (h_step_11702 i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have h_step_54316 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.complexDef_567 a₀ τ i σ
    · have h := (h_step_11702 i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [h_step_2789 i σ hb]
  have h_step_14122 : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [h_step_55487]; linarith)
  have h_step_34717 : ∀ a, S.complexDef_290 a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := h_step_39253 a
    rwa [auxDef_10958, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have h_step_37525 : ∀ a, ¬ S.complexDef_290 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := h_step_39253 a
    rwa [auxDef_10958, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have h_step_5961 : ∀ a, S.complexDef_290 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := h_step_34717 a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have h_step_41736 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [exp_le_lem_72 δ]
    have aux_sym_969 : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := exp_le_lem_72 k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, h_step_55487]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have h_step_1239 := norm_sum_le_of_complex_lem_5 (fun a => τ (aeval (S.Θ a) e)) (S.complexDef_290 a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) h_step_14122 k₂ hk h_step_34717 h_step_37525 h_step_41736
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using h_step_1239
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have aux_sym_9197 : (1 : ℝ) ≤ auxDef_13072 δ k₂ c := by have := aux_le_lem_6442 δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(h_step_35984 i).trans_le (by exact_mod_cast hE i), fun k => (coeff_le_of_poly_lem_44 (h_step_47741 i) k).trans
          (aux_le_lem_2348 hB (by linarith) (by positivity) (h_step_37164 i))⟩
      · exact ⟨(h_step_15571 i).trans_le (by exact_mod_cast hE i), fun k => (coeff_le_of_poly_lem_44 (h_step_52341 i) k).trans
          (aux_le_lem_2348 hB (by linarith) (by positivity) (h_step_37164 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨h_step_37817.trans_le (by exact_mod_cast hA), fun k => (coeff_le_of_poly_lem_44 h_step_19857 k).trans
          (aux_le_lem_2348 hB (by rw [h_step_55487]) (by positivity) h_step_32836)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact h_step_51269.trans (le_mul_of_one_le_left (by linarith) aux_sym_9197)
  ·
    dsimp only [AuxNs2220.AuxNs4126.AuxStruct27, AuxNs2220.AuxNs4126.aux_sym_84, AuxNs2220.aux_sym_84]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr h_step_45916, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra aux_sym_8036
      have h := h_step_22028 i σ σ' aux_sym_8036
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := h_step_42541 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT h_step_1921 t ht
    have h_step_45927 : 2 * B + 2 * δ + 2 ≤ NE := by rw [h_step_55487]; linarith
    exact (S.norm_exp_le_of_poly_lem a₀ τ hB hh hA hE hc hD h_step_45927 (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 h_step_18726 h_step_10953 h_step_16647 h_step_7003 h_step_22028 h_step_42541 h_step_54316 h_step_14283 h_step_2789 h_step_5961 h_step_37525 hsum T hT h_step_1921
      t ht).trans (exp_le_lem_8 δ k₂ c hh)
  ·
    rw [abs_of_pos h_step_49034]; exact h_step_6493

theorem aux_lem_18958 : auxDef_10116 := fun _ h_step_10155 δ k₁ k₂ c hk => ⟨auxDef_13072 δ k₂ c, galois_number_field_ne_zero_lem h_step_10155 δ k₁ k₂ c hk⟩

end aux_sym_5167.aux_sym_10678.Loc
