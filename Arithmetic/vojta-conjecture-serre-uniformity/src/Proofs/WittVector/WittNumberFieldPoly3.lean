import Proofs.WittVector.WittNumberFieldMvpoly44
import Proofs.NumberField.NumberFieldPolyAlgHom13
import Proofs.NumberField.NumberFieldMvpolyPolyEq39
import Proofs.WittVector.WittNumberFieldMvpoly41
import Proofs.WittVector.WittMvpolyPoly52
import Proofs.NumberField.NumberFieldPolyMatrix29
import Proofs.NumberField.NumberFieldPolyDet

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_4249 AuxNs3337
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (matrixCoeffDef_5 polyDef_186 eq_of_poly_ring_hom_lem_53 poly_le_lem_53 poly_le_lem_86)
open aux_sym_349 (aux_sym_2211)
open aux_sym_10058 (aux_lem_28738)

theorem aux_lem_6565 : AuxNs1095 := aux_lem_25149 aux_lem_6182

theorem aux_lem_23618 : numberFieldPolyRingHomDef_3 := by
  intro n N F _ _ A B L h_step_37854 hAn h_step_6099 hA hB hR
  classical
  have hz : aux_sym_2211 (0 : 𝓞 F) = 0 := by simp [aux_sym_2211, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := matrixCoeffDef_5 n A.natDegree A B with hM
  have hMb : ∀ i j, aux_sym_2211 (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, h_step_20940, hl₁, hK₁⟩ := aux_lem_28738 F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with h_step_7816
  obtain ⟨E₂, h_step_26162, hl₂, hK₂⟩ := aux_lem_28738 F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero h_step_20940 h_step_26162, ?_, fun K _ φ hE => ?_⟩
  · have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have aux_sym_6924 : 0 ≤ (n : ℝ) * L := mul_nonneg aux_sym_1930 hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : aux_sym_2211 E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : aux_sym_2211 E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc aux_sym_2211 (E₁ * E₂) ≤ aux_sym_2211 E₁ + aux_sym_2211 E₂ := aux_le_lem_1580 _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have aux_sym_6647 : M₀.map φ = 0 := by
        ext i j
        simp only [h_step_7816, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 h_step_37854))
      rw [aux_sym_6647, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have aux_sym_8921 : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have aux_sym_8036 : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨aux_sym_8036, fun h h₁ h₂ => ?_⟩
    have k₁ := poly_le_lem_53 (e := n) aux_sym_8921.le aux_sym_8036 (natDegree_map_le.trans h_step_6099) h₁ h₂
    have k₂ := poly_le_lem_86 (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 h_step_37854) (natDegree_map_le.trans h_step_6099)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, eq_of_poly_ring_hom_lem_53, eq_of_poly_ring_hom_lem_53] at k₄
    omega

open AuxNs4750.AuxNs4666 aux_sym_8613 in
theorem aux_lem_10422 : AuxNs4666 := by
  have h0 := D.aux_lem_7076
  have hp := D.aux_lem_4950
  intro a N F _ _ aux_sym_5294 Λ ha hN h_step_28050 hB hirr
  have hΛ : 0 ≤ Λ := hB.aux_sym_189
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.auxDef_5863 a N := Nat.succ_le_of_lt (by unfold D.auxDef_5863; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.auxDef_5863 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.auxDef_5863 a N); linarith
  have h_step_5920 : D.mvpolyPolyAevalDef_18 (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) = aux_sym_5294 := eq_of_poly_coeff_lem_17 h_step_28050.deg.le h_step_28050.wt
  obtain ⟨h_step_35411, h_step_11313⟩ := D.aux_lem_29557 a N F (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) Λ hΛ (of_poly_lem_97 h_step_28050) (hB.aux_sym_5556 a N)
  rw [h_step_5920] at h_step_35411 h_step_11313
  obtain ⟨h_step_7086, h_step_38496, h_step_30111, h_step_35224⟩ := aux_lem_28738 F _ _ (D.polyMatrixDef_4 a N aux_sym_5294) _ hl h_step_35411
  obtain ⟨aux_sym_3964, h_step_19859, h_step_29158, h_step_47523⟩ := aux_lem_28738 F _ _ (D.polyMatrixDef_6 a N aux_sym_5294) _ hl h_step_11313
  have h_step_52251 := h_step_28050.map (algebraMap (𝓞 F) F)
  obtain ⟨h_step_20747, h_step_36002⟩ := h0 D.aux_lem_23543 F N (up aux_sym_5294) h_step_52251.monic h_step_52251.deg hN1 hirr
  obtain ⟨h_step_14269, -, h_step_18412, -⟩ := D.aux_lem_19160 a N (𝓞 F) aux_sym_5294 F (algebraMap (𝓞 F) F) hN1 (of_poly_lem_252 h_step_52251)
  have aux_sym_4806 := h_step_14269 fun u w hu _ hR => h_step_20747 u w hu.1 hR
  have h_step_17654 := h_step_18412 fun x y _ hy hxy => h_step_36002 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_7086 * aux_sym_3964, mul_ne_zero h_step_38496 h_step_19859, ?_, ?_⟩
  · have aux_sym_8370 := fun m n => D.log_le_lem_626 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at aux_sym_8370
    calc aux_sym_2211 (h_step_7086 * aux_sym_3964) ≤ aux_sym_2211 h_step_7086 + aux_sym_2211 aux_sym_3964 := aux_le_lem_1580 _ _
      _ ≤ _ := add_le_add (h_step_30111.trans (aux_sym_8370 _ _)) (h_step_29158.trans (aux_sym_8370 _ _))
      _ = (D.auxDef_6623 a N 1 : ℝ) * (1 + Λ) := by unfold D.auxDef_6623; push_cast; ring
      _ ≤ aux_sym_363 a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold aux_sym_363
          exact_mod_cast aux_le_lem_2598 (d := 1) ha hN
  · intro p _ φ h_step_43532 h_step_16365
    rw [map_mul] at h_step_43532
    have rR := h_step_35224 (aux_sym_7932 p) φ (left_ne_zero_of_mul h_step_43532)
    have aux_sym_9080 := h_step_47523 (aux_sym_7932 p) φ (right_ne_zero_of_mul h_step_43532)
    have h_step_15045 := h_step_28050.map φ
    obtain ⟨-, h_step_21327, -, h_step_16106⟩ := D.aux_lem_19160 a N (𝓞 F) aux_sym_5294 (aux_sym_7932 p) φ hN1 (of_poly_lem_252 h_step_15045)
    by_contra hni
    rw [h_step_15045.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, aux_sym_706, hg0⟩ := hni fun h1 => by
      have := h_step_15045.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨h_step_12876, h_step_49023⟩ := hp D.aux_lem_7209 (aux_sym_7932 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      h_step_15045.deg h_step_16365 (of_poly_lem_11 h_step_15045)
    rcases h_step_49023 with ⟨u, w, hu, hw', hR, aux_sym_8036⟩ | ⟨x, y, hx, hy, hxy, aux_sym_8036⟩
    · have := h_step_21327 h_step_12876 u w hu hw' hR aux_sym_8036; omega
    · have := h_step_16106 x y hx hy hxy aux_sym_8036; omega

theorem aux_lem_24510 : AuxNs6688 := by
  intro a N l F _ _ aux_sym_5294 m0 z Λ L hS hD hirr hB hl hm0 h_step_18726 hz2 hx0 hw0 h_step_4814 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h_step_24673 : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have h_step_14704 : 0 ≤ L := (aux_sym_349.aux_le_lem_8466 _).trans h_step_18726
  obtain ⟨h_step_38876, hBD, h_step_27561⟩ := of_log_lem_24 hS hB hl ha hN
  have h_step_39227 : (derivative aux_sym_5294).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨h_step_29732, h_step_30459⟩ := aux_lem_6565 a N F aux_sym_5294 (derivative aux_sym_5294) (2 * Λ + aux_sym_363 a N 1) ha hN hS h_step_39227
    (poly_coeff_le_lem_71 hS) h_step_27561 hBD
  obtain ⟨h_step_18310, hBc⟩ := aux_lem_6565 a N F aux_sym_5294 (polyDef_81 l aux_sym_5294) (2 * Λ + aux_sym_363 a N 1) ha hN hS
    (poly_le_lem_78 hS l) (poly_coeff_le_lem_47 hS l) h_step_27561 h_step_38876
  obtain ⟨A, h_step_53407⟩ : ∃ A, A = aux_sym_2804 aux_sym_5294 (derivative aux_sym_5294) := ⟨_, rfl⟩
  obtain ⟨B, h_step_18648⟩ : ∃ B, B = aux_sym_2804 aux_sym_5294 (polyDef_81 l aux_sym_5294) := ⟨_, rfl⟩
  obtain ⟨aux_sym_867, h_step_16432⟩ : ∃ aux_sym_867 : ℝ, aux_sym_867 = aux_sym_363 a N 1 ^ 4 * (1 + (2 * Λ + aux_sym_363 a N 1)) := ⟨_, rfl⟩
  rw [← h_step_53407] at h_step_29732 h_step_30459
  rw [← h_step_18648] at h_step_18310 hBc
  rw [← h_step_16432] at h_step_30459 hBc
  have h_step_44192 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = aux_sym_2804 (aux_sym_5294.map (mapRingHom ψ)) (derivative (aux_sym_5294.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_step_53407, eq_of_poly_ring_hom_lem_57 ψ hS.monic, derivative_map]
  have h_step_42371 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = aux_sym_2804 (aux_sym_5294.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (aux_sym_5294.map (mapRingHom ψ)) - D.aux_decl_179 (aux_sym_5294.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_step_18648, eq_of_poly_ring_hom_lem_57 ψ hS.monic, poly_of_ring_hom_lem_3]
    rfl
  have h_step_37854 : A ≠ 0 := by
    intro h
    have e := h_step_44192 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨aux_sym_10280, aux_sym_4735, h_step_36135, h_step_49481⟩ := aux_lem_23618 (a * N ^ 2) N F A B aux_sym_867 h_step_37854 h_step_29732 h_step_18310 h_step_30459 hBc (by
    intro h h1 h2
    have e1 := h_step_44192 F (algebraMap (𝓞 F) F)
    have e2 := h_step_42371 F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (aux_sym_2804 (aux_sym_5294.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (aux_sym_5294.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, aux_sym_2947, h_step_9707, h_step_27051⟩ := aux_lem_10422 a N F aux_sym_5294 Λ ha hN hS hB hirr
  obtain ⟨aux_sym_5554, h_step_39816⟩ : ∃ aux_sym_5554 : 𝓞 F,
      aux_sym_5554 = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have h_step_34138 : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have h_step_20341 : aux_sym_5554 ≠ 0 := by
    intro h
    have e := finset_coeff_mem_of_poly_lem_5 (algebraMap (𝓞 F) F) A h_step_29732 (2 * N) (z 0) (z 2) h_step_34138
    rw [← h_step_39816, h, map_zero, h_step_44192 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ h_step_34138 h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : aux_sym_363 a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold aux_sym_363; push_cast; ring
  have h_step_2420 : aux_sym_867 = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [h_step_16432, hb1]
  have h_step_37839 : 0 ≤ aux_sym_867 := by rw [h_step_2420]; exact mul_nonneg (by positivity) (by positivity)
  have h_step_13752 : aux_sym_2211 (z 2) ≤ L := by nlinarith [aux_sym_349.aux_le_lem_8466 (z 2)]
  have h_step_12338 : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      aux_sym_2211 (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ aux_sym_867 + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := aux_le_lem_1580 (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := aux_le_lem_1580 (A.coeff j) (z 0 ^ j)
    have h3 := aux_le_lem_2234 (z 0) j
    have h4 := aux_le_lem_2234 (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := h_step_30459 j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * aux_sym_2211 (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * aux_sym_2211 (z 2)) := by push_cast; ring
    have aux_sym_10106 : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * aux_sym_2211 (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * aux_sym_2211 (z 0) ≤ j * L := mul_le_mul_of_nonneg_left h_step_18726 (Nat.cast_nonneg _)
    have h_step_21241 : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have h_step_29629 : aux_sym_2211 aux_sym_5554 ≤ aux_sym_867 + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have aux_sym_989 : 0 ≤ aux_sym_867 + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.log_card_le_of_finset_lem_11 _ _ aux_sym_989 h_step_12338
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [h_step_39816]
    exact this
  have h_step_8279 : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := aux_lem_19674 (e := 1) h_step_8279 le_rfl h_step_24673 h_step_14704 h_step_2420
  simp only [mul_one, one_mul] at hfin
  push_cast at h_step_36135
  refine ⟨aux_sym_10280 * E2 * (z 0 * (z 2 * (m0 * aux_sym_5554))),
    mul_ne_zero (mul_ne_zero aux_sym_4735 aux_sym_2947) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero h_step_4814 h_step_20341))), ?_, ?_⟩
  · rw [hb1] at h_step_9707 ⊢
    linarith [aux_le_lem_1580 (aux_sym_10280 * E2) (z 0 * (z 2 * (m0 * aux_sym_5554))), aux_le_lem_1580 aux_sym_10280 E2, aux_le_lem_1580 (z 0) (z 2 * (m0 * aux_sym_5554)),
      aux_le_lem_1580 (z 2) (m0 * aux_sym_5554), aux_le_lem_1580 m0 aux_sym_5554]
  · intro p _ σ h_step_41104 h_step_16365
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* aux_sym_7932 p, ψ = (D.aux_decl_983 (p := p) (K := aux_sym_7932 p)).comp σ := ⟨_, rfl⟩
    have h_step_40989 : ∀ u, ψ u = D.aux_decl_983 (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (aux_sym_10280 * E2 * (z 0 * (z 2 * (m0 * aux_sym_5554)))) ≠ 0 := by
      rw [h_step_40989]; exact (h_step_41104.map D.aux_decl_983).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨h_step_51821, h_step_30357⟩, h_step_32227, h_step_41403, h_step_31453, h_step_45743⟩ := hM
    obtain ⟨h_step_33805, h_step_33794⟩ := h_step_49481 (aux_sym_7932 p) ψ h_step_51821
    have h_step_15045 : (aux_sym_5294.map (mapRingHom σ)).map (mapRingHom (D.aux_decl_983 (p := p) (K := aux_sym_7932 p))) = aux_sym_5294.map (mapRingHom ψ) := by
      rw [hψ]; exact eq_of_poly_ring_hom_lem_41 σ _ aux_sym_5294
    refine ⟨of_ring_hom_lem_163 σ hS, ?_, ?_, ?_, h_step_40989 _ ▸ h_step_32227, h_step_40989 _ ▸ h_step_41403, h_step_40989 _ ▸ h_step_31453, ?_⟩
    · rw [h_step_15045]
      exact ⟨ha, hN, of_ring_hom_lem_163 ψ hS, by rw [← h_step_44192 (aux_sym_7932 p) ψ]; exact h_step_33805,
        fun h h1 h2 => by rw [← h_step_44192 (aux_sym_7932 p) ψ] at h1 ⊢; rw [← h_step_42371 (aux_sym_7932 p) ψ] at h2; exact h_step_33794 h h1 h2⟩
    · rw [h_step_15045]; exact h_step_27051 p ψ h_step_30357 h_step_16365
    · rw [h_step_15045, ← h_step_44192 (aux_sym_7932 p) ψ, ← h_step_40989, ← h_step_40989]
      have e := finset_coeff_mem_of_poly_lem_5 ψ A h_step_29732 (2 * N) (z 0) (z 2) h_step_41403
      rw [← h_step_39816] at e
      intro h0
      apply h_step_45743
      rw [e, h0, mul_zero]
    · intro q
      rw [aux_lem_3266 a N (𝓞 F) (WittVector p (aux_sym_7932 p)) σ aux_sym_5294 m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← mvpoly_eval_eq_of_ring_hom_lem_17, hrel q, map_zero]

end aux_sym_5167.AuxNs4750.AuxNs3829
