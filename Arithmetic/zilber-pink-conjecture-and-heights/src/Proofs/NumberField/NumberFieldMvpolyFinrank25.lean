import Proofs.NumberField.NumberFieldPlaceMvpoly22
import Proofs.WittVector.WittNumberFieldMvpoly25

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349 aux_sym_5167.V.aux_sym_309
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open Fintype (card)

namespace AuxNs3555

theorem of_number_field_mvpoly_lem_18 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AuxNs1139 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AuxNs1139 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := AuxNs5739.coeff_eval_of_mvpoly_lem_2 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_step_54353 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := AuxNs5739.coeff_eval_of_mvpoly_lem_2 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_step_18188 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_step_18188, h_step_54353, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem aux_le_lem_10065 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have h := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393
  rw [div_le_iff₀ hd]
  linarith

end AuxNs3555

open AuxNs3555 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3555 aux_sym_5167.V.aux_sym_309.AuxNs5739 in
theorem aux_lem_13874 : AuxNs3555 := by
  intro scale denominator G G' hGG' aux_sym_8214 merge aux_sym_2690 input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    h_step_39163 h_step_39156 hsize hcover hδ aux_sym_9176 hr
  classical
  have hG := hGG'.1
  have house := aux_sym_5167.V.aux_sym_309.aux_lem_23513
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have aux_sym_6035 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_step_5863, h_step_28798, h_step_37129, hpres⟩ := aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (aux_lem_11972 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (aux_lem_11972 hcover (by omega)) (aux_sym_6714 h_step_5863 (by omega)) (aux_sym_6714 h_step_28798 (by omega))
    (fun l => aux_sym_6714 (h_step_37129 l) (by omega))
  obtain ⟨aux_sym_3535, h_step_30659⟩ : ∃ aux_sym_3535 : ℕ, aux_sym_3535 = auxDef_3738 G g := ⟨_, rfl⟩
  obtain ⟨AuxStruct196, h_step_3486, h_step_10881⟩ := merge ζ φ (n * k) (aux_sym_3535 + g * g + g) (aux_sym_3535 : ℝ) (by omega)
    (by exact_mod_cast (show aux_sym_3535 ≤ aux_sym_3535 + g * g + g by omega))
  obtain ⟨km, aux_sym_9143⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + AuxStruct196 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have h_step_17945 : card (σ ⊕ ν) ≤ g := by omega
  have h_step_24319 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have h_step_41868 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul h_step_17945 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_step_3248 : k + 1 ≤ km := by omega
  have h_step_18379 : 0 < km := by omega
  have h_step_47642 : (AuxStruct196 : ℝ) ≤ km := by exact_mod_cast (show AuxStruct196 ≤ km by omega)
  have h_step_16452 : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have h_step_54714 : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have h_step_14534 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_step_47240 : (0 : ℝ) < km := by exact_mod_cast h_step_18379
  have h_step_48850 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_step_47240 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_step_14534 aux_sym_6035.le, hδ]
  obtain ⟨aux_sym_3479, h_step_56129⟩ : ∃ aux_sym_3479 : ℕ, aux_sym_3479 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_step_18826 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_step_34359 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_step_31073, h_step_33031, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_311 (σ ⊕ ν) φ) (auxDef_230 ζ φ) (Option σ) den num
    aux_sym_311.aux_sym_167 (.inr (.inr 0)) n km e aux_sym_3479 r hn h_step_18379
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (aux_sym_6714 h_step_5863 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega))
    (by
      have : (g : ℝ) ≤ aux_sym_3479 := by exact_mod_cast (show g ≤ aux_sym_3479 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_step_19897 : 0 < h_step_31073 := by
    by_contra h
    have : (G aux_sym_3479 : ℝ) * h_step_31073 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_step_33031, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G aux_sym_3479 + (4 * AuxStruct196 + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G aux_sym_3479 ≤ G' g ∧ T ≤ G' g := by
    have aux_sym_7933 : g ≤ G^[0] g := le_rfl
    have aux_sym_6553 : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show g + 1 ≤ G g; omega
    have h_step_8500 : 1 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show 1 ≤ G g; omega
    have h_step_34192 : 2 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show 2 ≤ G g; omega
    have h_step_45240 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_step_39172 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
    have h_step_21943 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.aux_sym_32 l1 h_step_34192
    have aux_sym_9620 := hG.aux_sym_32 l1 h_step_45240
    have a1 := (aux_le_lem_5683 hG aux_sym_6553 sq).2
    have a2 := (aux_le_lem_5683 hG aux_sym_7933 l1).2
    have a3 := (aux_le_lem_5683 hG h_step_8500 a1).1
    have aux_sym_6438 := (aux_le_lem_5683 hG a3 a2).1
    have aux_sym_6135 := (aux_le_lem_5683 hG l1 aux_sym_6438).2
    have aux_sym_1912 := (le_of_eq h_step_30659).trans (aux_le_lem_5683 hG aux_sym_6135 a1).1
    have aux_sym_8407 := (aux_le_lem_5683 hG aux_sym_7933 aux_sym_7933).2
    have aux_sym_5404 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_1912 aux_sym_8407).1 aux_sym_7933).1
    have nm := h_step_3486.trans (hG.aux_le_lem_6 aux_sym_5404)
    have c2 := hG.aux_le_lem_6 (aux_le_lem_5683 hG aux_sym_7933 aux_sym_8407).1
    have aux_sym_10046 := hG.aux_le_lem_6 (aux_le_lem_5683 hG c2 aux_sym_7933).1
    have h_step_21085 := (le_of_eq aux_sym_9143).trans (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_10046 nm).1 aux_sym_9620).1
    have h_step_23974 := (le_of_eq h_step_56129).trans (aux_le_lem_5683 hG (aux_le_lem_5683 hG h_step_21085 c2).1 (aux_le_lem_5683 hG h_step_39172 sq).2).1
    have f1 := hG.aux_le_lem_6 h_step_23974
    have aux_sym_9222 : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (aux_le_lem_5683 hG h_step_21943 h_step_45240).1
    have aux_sym_8421 := (aux_le_lem_5683 hG aux_sym_9222 f1).2
    have aux_sym_1493 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG h_step_45240 nm).2 h_step_8500).1
    have t10 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_8421 (aux_le_lem_5683 hG aux_sym_1493 aux_sym_7933).2).1 h_step_8500).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨aux_sym_9724, h_step_22640⟩ : ∃ aux_sym_9724 : ℝ, aux_sym_9724 = min 1 (min (h_step_31073 / (card γ + 3)) (δ / (4 * AuxStruct196 + 1))) := ⟨_, rfl⟩
  have h_step_23957 : 0 < aux_sym_9724 := by rw [h_step_22640]; positivity
  have h_step_50593 : aux_sym_9724 ≤ 1 := by rw [h_step_22640]; exact min_le_left _ _
  have h_step_1137 : aux_sym_9724 ≤ h_step_31073 / (card γ + 3) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_step_21548 : aux_sym_9724 ≤ δ / (4 * AuxStruct196 + 1) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_step_51935 : (0 : ℝ) < card γ + 3 := by positivity
  have h_step_35682 : (0 : ℝ) < 4 * AuxStruct196 + 1 := by positivity
  have h_step_2666 : ((card γ : ℝ) + 2) * aux_sym_9724 ≤ h_step_31073 := by
    have := (le_div_iff₀ h_step_51935).mp h_step_1137
    linarith
  have h_step_733 : 4 * (AuxStruct196 : ℝ) * aux_sym_9724 ≤ δ := by
    have := (le_div_iff₀ h_step_35682).mp h_step_21548
    linarith
  have h_step_24925 : aux_sym_9724 ≤ h_step_31073 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [h_step_2666, this, h_step_23957]
  have h_step_22850 : 1 ≤ (G' g : ℝ) * aux_sym_9724 := by
    have hTR : (T : ℝ) = (card γ + 3) * G aux_sym_3479 + (4 * AuxStruct196 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have aux_sym_9572 : 1 ≤ (T : ℝ) * aux_sym_9724 := by
      rw [h_step_22640, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G aux_sym_3479 + (4 * AuxStruct196 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_step_51935, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_step_33031 h_step_51935.le
        have h2 : (0 : ℝ) ≤ ((4 * AuxStruct196 + 1) * g + 1) * h_step_31073 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_step_35682, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_step_35682.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G aux_sym_3479 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact aux_sym_9572.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) h_step_23957.le)
  have h_step_41258 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at h_step_22850; linarith
    · exact h
  refine ⟨aux_sym_9724, h_step_22850, ?_⟩
  intro F _ _ J c t ϑ a b h_step_19785 hI hc h_step_36891 aux_sym_4395 hD aux_sym_5102 hβ hfin hinf horder
  have hs1 : 1 ≤ numberFieldFinrankLogDef_10 (G' g) F := ((scale F).2 (G' g)).1
  have hfE : aux_sym_7889 F ≤ numberFieldFinrankLogDef_10 (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ h_step_41258
  have h_step_35628 : 0 < J := by
    by_contra h
    have : aux_sym_9724 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_23957.le (not_lt.mp h)
    linarith only [this, h_step_19785, hs1]
  have h_step_16697 : aux_sym_9724 * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_50593
  have hJ1 : 1 ≤ J := by linarith only [h_step_16697, h_step_19785, hs1]
  have h_step_25641 : aux_sym_7889 F ≤ aux_sym_9724 * J := hfE.trans h_step_19785
  have h_step_45943 : aux_sym_7889 F ≤ J := h_step_25641.trans h_step_16697
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_step_31856 : (0 : ℝ) ≤ g * J := by positivity
  have h_step_23322 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right aux_sym_9176 h_step_35628.le
  have h_step_25441 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_step_35628]
  have aux_sym_10160 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, h_step_16697, h_step_31856]
  have h_step_14728 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_step_36891 l).trans (h_step_23322.trans h_step_25441)
  have h_step_43734 : ht ϑ ≤ (g + 1) * J := aux_sym_4395.trans (h_step_23322.trans h_step_25441)
  have hz : ∀ f i, ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) ≤ (aux_sym_3535 : ℝ) * J := fun f i => by
    rw [h_step_30659]; exact le_of_mvpoly_poly_lem_5 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ aux_sym_10160 h_step_14728 h_step_43734
  have h_step_17477 : ∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) ≤ (aux_sym_3535 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_step_30659]; exact le_of_mvpoly_poly_lem_5 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ aux_sym_10160 h_step_14728 h_step_43734⟩
  obtain ⟨aux_sym_9701, aux_sym_3429, h_step_50380, h_step_45883, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, aux_sym_6810, h_step_4016, h_step_51083, aux_sym_5826⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (aux_sym_9724 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, aux_sym_9724 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (h_step_36891 l).trans h_step_23322
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_30259 : ∑ g ∈ Finset.univ, ht (c g) + 2 * aux_sym_7889 F ≤ h_step_31073 * J := by
    have := mul_le_mul_of_nonneg_right h_step_2666 h_step_35628.le
    nlinarith only [hSc, h_step_25641, this]
  have h_step_31434 : ∑ g ∈ Finset.univ, ht (c g) + 2 * aux_sym_7889 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right h_step_54714 h_step_35628.le
    have h2 : (card γ : ℝ) * (aux_sym_9724 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left h_step_16697 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_step_45943, h1, h2]
  have h_step_20935 : ∑ l ∈ Finset.univ, ht (t l) + 2 * aux_sym_7889 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_step_16452 h_step_35628.le
    nlinarith only [hSt, h_step_45943, this]
  obtain ⟨nn, ww, aux_sym_6666, gg, U, M, μ, h_step_43627, h_step_39372, h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526, hnorm⟩ :=
    h_step_10881 F J (fun f i => mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D)
      (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b h_step_45943 hz h_step_17477 hfin hinf
  obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((house F).2 x 0).2.2.2.1
  have h_step_12390 : 0 ≤ h_step_43627 := (h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1
  let x : aux_sym_311 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt aux_sym_6810)
    (Sum.elim (fun q => if q.2 = 2 then aux_sym_6666 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : auxDef_230 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let aux_sym_5578 : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim aux_sym_9701 aux_sym_3429
  let τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_39372 / J else if q.2 = 3 then (km : ℝ) else h_step_43627 / J)
        (fun j => if j = 0 then (km : ℝ) else aux_sym_2211 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_step_43627 / J)
  have hxd : ∀ f s, x (aux_sym_311.aux_decl_360 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = aux_sym_6666 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (aux_sym_5826 l (Finset.mem_univ _)).1) aux_sym_5102
  dsimp only at hP
  obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
  have h_step_18403 := fun j s => sum_prod_lem_33 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (aux_sym_636 c t 𝒜.D)
    (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f true)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (aux_sym_6666 f : F) * nn f true ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f false)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have aux_sym_8200 : ∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_50380)
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_4016)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (h_step_36821 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_23455)
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 aux_sym_7333)
    · rw [h_step_18403, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero aux_sym_8200 hS0)
  have hden : algebraMap (𝓞 F) F (aux_sym_636 c' x den) =
      aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := alg_hom_of_number_field_mvpoly_lem _ _ _
  have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show aux_sym_636 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) * aux_sym_8526⟩
  have h_step_1326 : (AuxStruct196 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_step_47642 h_step_35628.le
  have aux_sym_2202 : NumberFieldMvpolyStruct den num km (G aux_sym_3479) h_step_31073 J c' aux_sym_5578 τ aux_sym_9701 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G aux_sym_3479)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right h_step_24925 h_step_35628.le
      linarith only [hmono, h_step_19785, this]
    · intro o
      cases o with
      | none => exact h_step_45883.trans h_step_30259
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_step_30259
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_step_51083.trans h_step_20935, le_rfl⟩
        | some l => exact ⟨(aux_sym_5826 l (Finset.mem_univ _)).2.trans h_step_20935, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f false) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f true) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (aux_sym_6666 f) ≤ h_step_39372 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · show h_step_39372 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_1326
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 (gg f) ≤ km * J
          exact (hyg f).2.trans h_step_1326
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 U ≤ km * J
          exact h_step_19085.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 M ≤ aux_sym_2211 M / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · show aux_sym_2211 M / J ≤ km
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_45943 (Nat.cast_nonneg AuxStruct196))).trans h_step_1326
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show aux_sym_2211 μ ≤ km * J
          exact h_step_27654.trans h_step_1326
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show aux_sym_2211 (ww f s i) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
    · intro h0
      have h_step_51736 : aux_sym_636 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_step_51736, map_zero])
    · intro l
      show aux_sym_636 c' x den * w' l = aux_sym_636 c' x (num l)
      apply inj
      rw [map_mul, hden, alg_hom_of_number_field_mvpoly_lem]
      exact hrel l
    · exact ⟨h_step_50380, (aux_le_lem_10065 aux_sym_9701).trans (h_step_45883.trans h_step_31434)⟩
  have h_step_53492 : 0 ≤ aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) := by
    have := h_step_40677 M
    have := (h_step_40677 _).trans (hyg aux_sym_1305).1
    positivity
  have h_step_32336 : (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) + 1 / km) * J ≤
      aux_sym_4393 (aux_sym_5578 (.inl (.inr (.inr 0)))) := by
    show _ ≤ aux_sym_4393 U
    have expand : (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) + 1 / km) * J =
        aux_sym_2211 M + (h_step_39372 + ((n * k : ℕ) : ℝ) * h_step_43627) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have aux_sym_1338 : δ * J ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ aux_sym_6653]; linarith only [horder]
    have h_a : (AuxStruct196 : ℝ) * aux_sym_7889 F ≤ AuxStruct196 * (aux_sym_9724 * J) := mul_le_mul_of_nonneg_left h_step_25641 (Nat.cast_nonneg AuxStruct196)
    have h_c : 4 * (AuxStruct196 : ℝ) * aux_sym_9724 * J ≤ δ * J := mul_le_mul_of_nonneg_right h_step_733 h_step_35628.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_48850 h_step_35628.le
    nlinarith only [hnorm, aux_sym_1338, h_step_29749, h_a, h_c, h_e]
  have aux_sym_9871 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), km < p → IsUnit (s aux_sym_9701) →
      AuxNs409 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
        (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) e km := by
    intro p _ s hp hsN
    have hu : s aux_sym_9701 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_step_32556 := of_number_field_mvpoly_lem_18 hI aux_sym_9701 aux_sym_3429 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, aux_sym_8602, h_step_43335, h_step_47082, hQ⟩ := h_step_39156 p (by omega) _ h_step_32556
    have h_step_37944 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
      show s (aux_sym_3429 g) = s aux_sym_9701 * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ h_step_43627 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_39372 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_step_43627 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_step_37944 m Q A R h aux_sym_8602 h_step_43335 h_step_47082 hQ τ (h_step_43627 / J) (h_step_39372 / J) (div_nonneg h_step_12390 h_step_35628.le) hτ km hkk'
  have aux_sym_4336 := h_step_2738 F J _ c' aux_sym_5578 τ aux_sym_9701 aux_sym_2202 h_step_53492 h_step_32336 aux_sym_9871
  exact of_number_field_alg_hom_lem_3 house _ mt h_step_4016 (fun l => aux_sym_6810 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (aux_sym_5826 (.inl l) (Finset.mem_univ _)).1) aux_sym_4336

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
