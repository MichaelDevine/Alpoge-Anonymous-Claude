module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq
public import Proofs.AbelianHeights.LocCardCoeffNorm

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial Arithmetic2.WittSubspaceWeightNs10.Core AbelianHeightsNs266

def IsArtinGaloisEqPred2068 (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : ArtinGaloisNs950 ℚ η ζ} (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def ArtinGaloisNs950.ConvexMeasureNs1308.IsArtinGaloisEqPred1048 (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def ArtinGaloisNs950.ConvexMeasureNs1308.IsArtinGaloisEqPred1982 (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem ArtinGaloisNs950.ConvexMeasureNs1308.artin_galois_eq_lem_7628 {a : A} (ha : S.IsArtinGaloisEqPred1048 a₀ τ a) (i : ζ) : S.IsArtinGaloisEqPred1982 a₀ τ i (S.s i a) := by
  have h1 := S.mvpolyPolyDef_720 i a
  have h2 := S.mvpolyPolyDef_720 i a₀
  rw [← aeval_def] at h1 h2
  unfold ArtinGaloisNs950.ConvexMeasureNs1308.IsArtinGaloisEqPred1982
  rw [← h1, ← h2]
  exact abelian_heights_eq_lem_3214 τ _ ha

theorem ArtinGaloisNs950.ConvexMeasureNs1308.artin_galois_prop_of_exp_card_lem {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (h_step_hyp_62672 : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.submoduleDef_176 i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (h_step_hyp_21172 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.submoduleDef_176 i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (h_le_hyp_13302 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (h_step_hyp_7972 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (h_norm_ne_hyp_2 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (h_exp_hyp_130 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_norm_hyp_172 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (h_norm_le_hyp_44 : ∀ i σ, S.IsArtinGaloisEqPred1982 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_norm_not_hyp : ∀ i σ, ¬ S.IsArtinGaloisEqPred1982 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (h_norm_hyp_14 : ∀ a, S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (h_norm_not_hyp_2 : ∀ a, ¬ S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : AbelianHeightsNs136 L η ζ A E) (hT : (S.artinGaloisDef_14 θ e' e 1 β).MatrixLinearNs364 T) (h_step_hyp_2238 : T.ConvexMeasureSitesNs2 k₁ k₂) :
    ∀ t ∈ T.forms, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, h_mem_hyp_3552, hi, ha⟩ := hT
  dsimp only [ArtinGaloisNs950.ConvexMeasureNs1308.artinGaloisDef_14, ArtinGaloisNs950.artinGaloisDef_14] at hs hvp h_mem_hyp_3552 hi ha
  rw [map_one] at hvp
  obtain ⟨h_step_hyp_22748, h_step_hyp_54966, h_step_hyp_10458⟩ := h_step_hyp_2238
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have h_step_hyp_24242 : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have h_step_hyp_31566 : ∀ i σ, T.mvpolyPolyDef_720 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have h_step_hyp_11200 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have h_eq_hyp_6356 : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.submoduleDef_176 i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← h_step_hyp_24242, (hi i σ).2.2, aeval_def]
  have h_step_hyp_16064 : ∀ a, T.tensor_liouville_eq_lem a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have h_step_hyp_35976 : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← h_step_hyp_24242, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← h_step_hyp_24242, (ha a).2.2 j, aeval_def]
  have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have h_step_hyp_32546 : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := exp_le_lem_162 δ
  have h_abs_le_hyp_62 : (δ : ℝ) + 1 ≤ 3 ^ δ := abelian_heights_le_lem_808 δ
  have h_ideal_hyp_78 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have h_eq_hyp_3718 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h_eq_hyp_1590 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h_nat_deg_eq_hyp_30 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have abs_sum_le_lem_246 : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le h_le_hyp_13302
  have h_lt_hyp_2036 : (0 : ℝ) < β := abs_sum_le_lem_246.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold AbelianHeightsNs136.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ h_step_hyp_41796 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, h_step_hyp_31566, h_step_hyp_31566]; exact h_norm_ne_hyp_2 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have h_lt_hyp_1244 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have h_step_hyp_11484 : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← h_step_hyp_11484]; exact norm_le_lem_792 τ h_lt_hyp_1244 (by rw [(h_step_hyp_22748 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_step_hyp_11200]
      exact mul_le_mul (h_exp_hyp_130 _ _) (hg' _ _) h_lt_hyp_1244.le (norm_nonneg _)
    refine (norm_le_lem_792 τ (by positivity) (by rw [(h_step_hyp_22748 i a).2, hvp]) polynomial_rings_le_of_mvpoly_poly_lem_152).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have h_norm_hyp_164 : ∀ i a, S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_step_hyp_11200, hs]
      exact mul_le_mul (h_norm_le_hyp_44 _ _ (S.artin_galois_eq_lem_7628 a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) h_lt_hyp_1244.le
        (norm_nonneg _)
    refine (norm_le_lem_792 τ (by positivity) (by rw [(h_step_hyp_22748 i a).2, hvp]) polynomial_rings_le_of_mvpoly_poly_lem_152).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have h_eq_hyp_8556 : ‖τ T.matrixDef_726‖ ≤ 2 := by
    have h := norm_le_lem_792 τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [h_step_hyp_10458, hvp])
      (by simp only [h_step_hyp_16064]; exact hsum)
    norm_num at h; exact h
  have h_step_hyp_38728 : ‖τ T.β‖ = β := by
    rw [h_mem_hyp_3552, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg h_lt_hyp_2036.le]
  have h_eq_hyp_3954 : ∀ a, ‖τ (T.artin_galois_le_lem_2710 a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (h_step_hyp_54966 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, h_step_hyp_38728] at h
    exact h
  have h_norm_hyp_28 : ∀ a, ‖τ (T.artin_galois_le_lem_2710 a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := h_eq_hyp_3954 a
    rw [h_step_hyp_35976] at h1
    have h2 := hbe a
    have polynomial_rings_eq_lem_1442 := norm_nonneg (τ (T.artin_galois_le_lem_2710 a))
    have : ‖τ (T.artin_galois_le_lem_2710 a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (h_le_hyp_13302.trans hβ) polynomial_rings_eq_lem_1442).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.artin_galois_le_lem_2710 a)‖ = ‖τ (T.artin_galois_le_lem_2710 a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), h_nat_deg_eq_hyp_30, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have h_norm_hyp_116 : ∀ a, S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (T.artin_galois_le_lem_2710 a)‖ ≤ 1 := by
    intro a hb
    have h1 := h_eq_hyp_3954 a
    rw [h_step_hyp_35976, norm_eq_lem_350 τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.artin_galois_le_lem_2710 a)‖ * β ≤ 1 * β) h_lt_hyp_2036
  set G := Real.exp (h + 2 * δ + 3) with hG
  have h_step_hyp_26470 : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have val_fld_1674 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have val_fld_2938 : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [h_step_hyp_26470]
    have h_eq_hyp_9418 : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul h_eq_hyp_1590 h_step_hyp_32546 (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right h_eq_hyp_9418 (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have val_fld_4290 : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have val_fld_4718 : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have h_le_hyp_204 : (2 : ℝ) ≤ G := by linarith
  have h_step_hyp_19990 : ∀ j a, ‖τ (T.polynomialRingsDef_766 j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.abelian_heights_exists_lem_42 j a
    rw [hw, map_mul, norm_mul, h_step_hyp_16064]
    by_cases hb : S.IsArtinGaloisEqPred1048 a₀ τ a
    · have h_mvpoly_poly_eq_hyp_2 : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) h_ideal_hyp_78
      have h_le_hyp_8098 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_norm_hyp_116 a hb]
        · rw [hyT, norm_eq_lem_350 τ _ _ hb]; linarith [hy0 l]
        · rw [h_step_hyp_31566]; linarith [h_step_hyp_7972 i (T.s i a)]
        · linarith [hia i a]
        · linarith [h_norm_hyp_164 i a hb]
      have he := h_norm_hyp_14 a hb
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
        have h_le_hyp_9416 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_norm_hyp_28 a]
        · rw [hyT]; linarith [hy l a]
        · rw [h_step_hyp_31566]; linarith [h_step_hyp_7972 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := h_norm_not_hyp_2 a hb
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := polynomial_rings_eq_of_mvpoly_poly_lem_560.trans (by linarith)
  have h_norm_hyp_44 : ∀ i σ, ‖τ (T.mvpolyPolyDef_720 i σ)‖ ≤ G := fun i σ => by rw [h_step_hyp_31566]; linarith [h_step_hyp_7972 i σ]
  have h_norm_hyp_74 : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [h_step_hyp_11200]; linarith [h_norm_hyp_172 i σ]
  have h_norm_hyp_64 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, h_step_hyp_11200, h_eq_hyp_6356]
    by_cases hb : S.IsArtinGaloisEqPred1982 a₀ τ i σ
    · rw [norm_eq_lem_350 τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (h_norm_hyp_172 i σ) (h_step_hyp_21172 i) (norm_nonneg _) (by norm_num)
        _ ≤ G := val_fld_4718
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (h_norm_not_hyp i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, h_nat_deg_eq_hyp_30]; linarith
  have h_norm_le_hyp_90 : ‖τ T.matrixDef_726‖ ≤ G := by linarith
  exact T.abelian_heights_prop_of_card_norm_lem τ δ c G (by linarith) hA hE hc h_step_hyp_19990 h_norm_hyp_44 h_norm_hyp_74 h_norm_hyp_64 h_norm_le_hyp_90

end

namespace AbelianHeightsNs266

theorem artin_galois_le_lem_2270 (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ IsArtinGaloisEqPred2068 δ k₂ c := by
  unfold IsArtinGaloisEqPred2068
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem artin_galois_le_lem_772 {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ IsArtinGaloisEqPred2068 δ k₂ c * (B + 1) := by
  have hC := artin_galois_le_lem_2270 δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ IsArtinGaloisEqPred2068 δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem exp_le_lem_24 (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (IsArtinGaloisEqPred2068 δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := exp_exists_lem_6 (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have h_le_hyp_88 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ IsArtinGaloisEqPred2068 δ k₂ c := by
    unfold IsArtinGaloisEqPred2068
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ IsArtinGaloisEqPred2068 δ k₂ c * h :=
    mul_le_mul_of_nonneg_right h_le_hyp_88 hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end AbelianHeightsNs266

theorem artin_galois_prop_of_galois_card_lem (h_step_hyp_11562 : ExpCardDegStruct) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : ArtinGaloisNs950 ℚ η ζ)
    (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.submoduleDef_176 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.submoduleDef_176 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, ConvexMeasurePermNs δ ((IsArtinGaloisEqPred2068 δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.artinGaloisDef_14 θ e' e vp β).GeneralPosition k₂ ∧
      (∀ T, (S.artinGaloisDef_14 θ e' e vp β).MatrixLinearNs364 T → T.ConvexMeasureSitesNs2 k₁ k₂ → ∀ t ∈ T.forms, ‖τ t‖ ≤ Real.exp ((IsArtinGaloisEqPred2068 δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ h_le_hyp_4588 hy0 h_step_hyp_21172
  classical
  simp only [v] at hΘ hρ h_le_hyp_4588 hy0 h_step_hyp_21172 ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h_step_hyp_32546 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_exp_le_hyp_34 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_step_hyp_32546
  have h_nat_deg_ne_zero_hyp_8 : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have h_ne_zero_hyp_666 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have h_step_hyp_42134 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have h_step_hyp_37186 : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h_exists_hyp_152 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ AbelianHeightsNs252 b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    card_deg_lt_of_exp_lem h_step_hyp_11562 (injProdDef (𝒞.witt_subspace_eq_lem_2366 i) (S.ρ i) (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i) (S.s i a₀)) τ B 2
      (IsCardLtPred fun σ => τ (S.ρ i σ)) hB (by norm_num) (abelian_heights_eq_lem_1056 _)
      (abelian_heights_exists_of_prod_lem τ (𝒞.witt_subspace_eq_lem_2366 i) (S.ρ i) (S.prod_mem_of_submodule_lem_12.2 i))
      (fun σ => ⟨(hρ i σ).1, (card_norm_le_lem_38 (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [h_nat_deg_ne_zero_hyp_8 i])⟩)
      (fun σ σ' coeff_ne_zero_of_val_lem => (hρ i σ).2.2 σ' (Ne.symm coeff_ne_zero_of_val_lem))
  choose θ h_step_hyp_40730 h_step_hyp_53942 h_step_hyp_56926 using h_exists_hyp_152
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h_exists_hyp_248 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      AbelianHeightsNs252 b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - expIntegralDef (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    card_deg_lt_of_exp_lem h_step_hyp_11562 (injProdDef (𝒞.witt_subspace_eq_lem_2366 i) (S.ρ i) (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i) (S.s i a₀)) τ B (B + 2)
      (expIntegralDef (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (abelian_heights_eq_lem_2674 _ _ _)
      (abelian_heights_exists_of_prod_lem τ (𝒞.witt_subspace_eq_lem_2366 i) (S.ρ i) (S.prod_mem_of_submodule_lem_12.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_le_of_abs_lem_4 _ (by simp) hr1 _).trans (by linarith [h_nat_deg_ne_zero_hyp_8 i])⟩)
      (fun σ σ' coeff_ne_zero_of_val_lem => (hρ i σ).2.2 σ' (Ne.symm coeff_ne_zero_of_val_lem))
  choose e' h_step_hyp_17660 h_step_hyp_59152 h_step_hyp_7360 using h_exists_hyp_248
  obtain ⟨NE, h_step_hyp_62672⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, h_step_hyp_42824, h_step_hyp_22464, h_step_hyp_44442⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      AbelianHeightsNs252 b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - expIntegralDef (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    card_deg_lt_of_exp_lem h_step_hyp_11562 (injProdDef 𝒞.W S.Θ S.inj.1 S.prod_mem_of_submodule_lem_12.1 a₀) τ B NE (expIntegralDef (τ (S.Θ a₀)) 1 0) hB
      (by rw [h_step_hyp_62672]; linarith) (abelian_heights_eq_lem_2674 _ _ _) (abelian_heights_exists_of_prod_lem τ 𝒞.W S.Θ S.prod_mem_of_submodule_lem_12.1)
      (fun a => ⟨(hΘ a).1, (norm_le_of_abs_lem_4 _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' coeff_ne_zero_of_val_lem => (hΘ a).2.2.2 a' (Ne.symm coeff_ne_zero_of_val_lem))
  obtain ⟨β, h_le_hyp_2972, h_le_hyp_1730, h_step_hyp_57952⟩ := log_height_le_of_exp_lem _ B hB h_le_hyp_4588 (hΘ a₀).2.1
  have h_lt_hyp_2036 : (0 : ℝ) < β := ((Real.exp_pos _).trans_le h_le_hyp_4588).trans_le h_le_hyp_2972
  have h_ne_zero_hyp_1696 : β ≠ 0 := by exact_mod_cast h_lt_hyp_2036.ne'
  have h_step_hyp_7972 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := card_norm_le_lem_38 _ σ
    linarith [h_step_hyp_56926 i σ, h_step_hyp_42134 i]
  have h_norm_ne_hyp_2 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' coeff_ne_zero_of_val_lem
    have h3 : 1 ≤ ‖IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      norm_le_of_inj_lem (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) coeff_ne_zero_of_val_lem
    have h4 := norm_sub_le_norm_sub_add_norm_sub (IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have core_arithmetic_eq_lem_23628 := norm_sub_rev (IsCardLtPred (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [h_step_hyp_56926 i σ, h_step_hyp_56926 i σ']
  have h_exp_hyp_122 : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_exp_hyp_24 : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_exp_hyp_156 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans h_exp_le_hyp_34
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h_exp_hyp_124 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_step_hyp_13268 : ∀ i σ, (S.IsArtinGaloisEqPred1982 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.IsArtinGaloisEqPred1982 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := h_step_hyp_7360 i σ
    rw [h_exp_hyp_156] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [expIntegralDef, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [expIntegralDef, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_exp_hyp_122]
  have h_norm_le_hyp_44 : ∀ i σ, S.IsArtinGaloisEqPred1982 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (h_step_hyp_13268 i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h_norm_not_hyp : ∀ i σ, ¬ S.IsArtinGaloisEqPred1982 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (h_step_hyp_13268 i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [h_exp_hyp_24, h_exp_hyp_122]
    linarith
  have h_exp_hyp_130 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.IsArtinGaloisEqPred1982 a₀ τ i σ
    · linarith [h_norm_le_hyp_44 i σ hb]
    · have h := (h_step_hyp_13268 i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have h_norm_hyp_172 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.IsArtinGaloisEqPred1982 a₀ τ i σ
    · have h := (h_step_hyp_13268 i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [h_norm_not_hyp i σ hb]
  have h_exp_hyp_48 : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [h_step_hyp_62672]; linarith)
  have h_norm_hyp_102 : ∀ a, S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := h_step_hyp_44442 a
    rwa [expIntegralDef, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have h_norm_not_hyp_2 : ∀ a, ¬ S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := h_step_hyp_44442 a
    rwa [expIntegralDef, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have h_norm_hyp_14 : ∀ a, S.IsArtinGaloisEqPred1048 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := h_norm_hyp_102 a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have h_step_hyp_47216 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [exp_exists_lem_6 δ]
    have core_arithmetic_eq_lem_1694 : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := exp_exists_lem_6 k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, h_step_hyp_62672]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have h_step_hyp_1454 := norm_sum_le_of_card_lem (fun a => τ (aeval (S.Θ a) e)) (S.IsArtinGaloisEqPred1048 a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) h_exp_hyp_48 k₂ hk h_norm_hyp_102 h_norm_not_hyp_2 h_step_hyp_47216
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using h_step_hyp_1454
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have val_fld_5610 : (1 : ℝ) ≤ IsArtinGaloisEqPred2068 δ k₂ c := by have := artin_galois_le_lem_2270 δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(h_step_hyp_40730 i).trans_le (by exact_mod_cast hE i), fun k => (log_height_coeff_le_lem_2 (h_step_hyp_53942 i) k).trans
          (artin_galois_le_lem_772 hB (by linarith) (by positivity) (h_step_hyp_42134 i))⟩
      · exact ⟨(h_step_hyp_17660 i).trans_le (by exact_mod_cast hE i), fun k => (log_height_coeff_le_lem_2 (h_step_hyp_59152 i) k).trans
          (artin_galois_le_lem_772 hB (by linarith) (by positivity) (h_step_hyp_42134 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨h_step_hyp_42824.trans_le (by exact_mod_cast hA), fun k => (log_height_coeff_le_lem_2 h_step_hyp_22464 k).trans
          (artin_galois_le_lem_772 hB (by rw [h_step_hyp_62672]) (by positivity) h_step_hyp_37186)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact h_step_hyp_57952.trans (le_mul_of_one_le_left (by linarith) val_fld_5610)
  ·
    dsimp only [ArtinGaloisNs950.ConvexMeasureNs1308.GeneralPosition, ArtinGaloisNs950.ConvexMeasureNs1308.artinGaloisDef_14, ArtinGaloisNs950.artinGaloisDef_14]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr h_ne_zero_hyp_1696, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra coeff_ne_zero_of_val_lem
      have h := h_norm_ne_hyp_2 i σ σ' coeff_ne_zero_of_val_lem
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := h_exp_hyp_130 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT h_step_hyp_2238 t ht
    have h_le_hyp_12782 : 2 * B + 2 * δ + 2 ≤ NE := by rw [h_step_hyp_62672]; linarith
    exact (S.artin_galois_prop_of_exp_card_lem a₀ τ hB hh hA hE hc hD h_le_hyp_12782 (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 h_step_hyp_21172 h_le_hyp_2972 h_le_hyp_4588 h_step_hyp_7972 h_norm_ne_hyp_2 h_exp_hyp_130 h_norm_hyp_172 h_norm_le_hyp_44 h_norm_not_hyp h_norm_hyp_14 h_norm_not_hyp_2 hsum T hT h_step_hyp_2238
      t ht).trans (exp_le_lem_24 δ k₂ c hh)
  ·
    rw [abs_of_pos h_lt_hyp_2036]; exact h_le_hyp_1730

theorem artin_galois_eq_lem_5922 : IsCoreArithmeticEqPred2128 := fun _ h_step_hyp_11562 δ k₁ k₂ c hk => ⟨IsArtinGaloisEqPred2068 δ k₂ c, artin_galois_prop_of_galois_card_lem h_step_hyp_11562 δ k₁ k₂ c hk⟩

end Arithmetic2.WittSubspaceWeightNs10.Loc
