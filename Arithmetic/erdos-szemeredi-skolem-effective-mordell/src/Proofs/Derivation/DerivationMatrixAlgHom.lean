module
public import Proofs.Derivation.DerivationMvpolyMatrix24
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.Valuation.ValuationDerivationMvpolyEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303.AuxNs6872
open Fintype (card)

theorem aux_lem_2538 : auxDef_13960 := by
  intro aux_sym_7773 aux_sym_9408 h_step_3579 h_step_8352 h_step_13557 hIB h_step_42658 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_step_10179 f hτ
    hfU hfind h_step_32556 w C A B
  classical
  obtain ⟨hb2, hsa, h_step_14730, h_step_15269, hbasis, -, -, -, -, h_step_4656, -, -⟩ := h_step_10179
  have h_step_48612 : 𝒢.s ≤ a' := h_step_14730.1
  have h_step_24691 : a' ≤ L := h_step_14730.2.1
  have hX : 2 ≤ X := h_step_14730.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_step_51665 : 0 < a' := aux_le_lem_146 hb2
  have h_step_48111 : auxDef_4738 r a ≤ a' := aux_le_lem_4268 hb2
  have h_step_13424 : a ≤ auxDef_4738 r a := aux_le_lem_6474 r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have h_step_1872 : r ≤ a' := by omega
  have h_step_19581 : card β ≤ a' := by omega
  have h_step_46222 : card ι ≤ a' := by have := h_step_15269.1; omega
  have h_step_28090 : 𝒢.aux_sym_311 X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.aux_sym_311 X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have h_step_27145 := aux_le_lem_6832 a' L r h_step_1872
  obtain ⟨c1, hc1⟩ : ∃ c, c = aux_sym_4185 a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, aux_sym_514⟩ : ∃ c, c = aux_sym_4185 a' 2 := ⟨_, rfl⟩
  obtain ⟨aux_sym_10146, hc3⟩ : ∃ c, c = aux_sym_4185 a' 3 := ⟨_, rfl⟩
  obtain ⟨aux_sym_10046, h_step_8279⟩ : ∃ c, c = aux_sym_4185 a' 4 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6327, h_step_46974⟩ : ∃ c, c = aux_sym_4185 a' 6 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6736, hR1⟩ : ∃ R, R = (r + 1) * aux_sym_4185 a' 1 := ⟨_, rfl⟩
  have h_step_30505 : (r + 6) * aux_sym_4185 a' 1 = aux_sym_6736 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [h_step_30505] at h_step_27145
  have h21 : c1 ≤ c2 := by rw [hc1, aux_sym_514]; exact aux_le_lem_2441 a' (by norm_num)
  have h32 : c2 ≤ aux_sym_10146 := by rw [aux_sym_514, hc3]; exact aux_le_lem_2441 a' (by norm_num)
  have h_step_53731 : aux_sym_10146 ≤ aux_sym_10046 := by rw [hc3, h_step_8279]; exact aux_le_lem_2441 a' (by norm_num)
  have h_step_13174 : 1 ≤ c1 := by rw [hc1]; exact aux_lt_lem_312 a' 1
  rw [← hc1, ← aux_sym_514, ← hc3, ← h_step_8279, ← h_step_46974] at h_step_27145
  obtain ⟨h_step_43083, h_step_14704⟩ : ∃ L', L' = L + c1 + aux_sym_10146 := ⟨_, rfl⟩
  obtain ⟨L1, aux_sym_9303⟩ : ∃ L', L' = h_step_43083 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6390, aux_sym_7299⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_658, h_step_56133⟩ : ∃ L', L' = L + c1 + aux_sym_10146 + c2 + (aux_sym_6736 + 5 * c1) := ⟨_, rfl⟩
  have h_step_29834 : ∀ L' k, L ≤ L' → L' + aux_sym_4185 a' k ≤ L + aux_sym_6327 → 𝒢.AuxNs1374 a' X L' k := fun L' k h1 h2 =>
    ⟨h_step_48612, h_step_24691.trans h1, hX, fun H hH hs => h_step_14730.2.2.2 H hH
      (aux_lem_30828 hX1 le_rfl (aux_sym_7553 (h_step_46974 ▸ h2)) hs)⟩
  have h_step_30786 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.aux_sym_8954 X L' g → 𝒢.aux_sym_8954 X L'' g :=
    fun h hg => 𝒢.aux_sym_8761 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + aux_sym_6327 →
      𝒢.aux_sym_8954 X L' g → (∀ i, 𝒢.aux_sym_8954 X L' (d (𝒢.T i))) → 𝒢.aux_sym_8954 X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      aux_sym_514 ▸ (h_step_3579 F 𝒢 a' X L').2.2.2.2.2.1 g d (h_step_29834 L' 2 h1 (aux_sym_514 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + aux_sym_6327 → 𝒢.aux_sym_8954 X L' g →
      𝒢.aux_sym_8954 X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((h_step_3579 F 𝒢 a' X L').2.2.2.2.1 g (h_step_29834 L' 0 h1 (by simpa [aux_sym_4185] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.aux_sym_8954 X L' g → 𝒢.aux_sym_8954 X L' g' →
      𝒢.aux_sym_8954 X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ aux_lem_30819 𝒢 (h_step_3579 F 𝒢 a' X L').2.2.2.1 h_step_48612 h_step_51665 h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.aux_sym_8954 X L' g → 𝒢.aux_sym_8954 X L' g' →
      𝒢.aux_sym_8954 X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ aux_lem_24050 𝒢 (h_step_3579 F 𝒢 a' X L').2.2.2.1 h_step_48612 h_step_51665 h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have h_step_50307 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(h_step_15269.2 l).1.1, (h_step_15269.2 l).2⟩
  have h_step_12211 : ∀ l, ξ l ≠ 0 := fun l h => (h_step_50307 l).2 (by rw [h]; exact aux_sym_290 _)
  have hfR : ∀ m, 𝒢.aux_sym_8954 X h_step_43083 (f m) := fun m => h_step_30786 (by omega) ((hfU.2 m).1)
  have h_step_25288 : ∀ l, 𝒢.aux_sym_8954 X h_step_43083 (ξ l) := fun l => h_step_30786 (by omega) (h_step_15269.2 l).1
  have h_step_30103 : ∀ b m, 𝒢.aux_sym_8954 X L1 (u b (f m)) := fun b m =>
    aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (hfR m) fun i => h_step_30786 (by omega) (huF.2 b i)
  have h_step_18994 : ∀ i l, 𝒢.aux_sym_8954 X L1 (v i (ξ l)) := fun i l =>
    aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (h_step_25288 l) fun k => h_step_30786 (by omega) (h_step_28090.2 i k)
  obtain ⟨If, hIf, h_step_26063⟩ := aux_sym_9408 F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 u f) (fun m => (hfA m).2)
    hfind
  have h_step_55057 := lin_indep_lem_43 𝒢 h_step_8352 (h_step_29834 L1 2 (by omega) (by rw [← aux_sym_514]; omega))
    h_step_46222 v ξ I h_step_18994 h_step_4656
  obtain ⟨h_step_32206, h_step_18651, h_step_41263⟩ := aux_sym_9408 F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.aux_sym_6674 v ξ) (fun l => (h_step_50307 l).2)
    h_step_55057
  have aux_sym_4852 := ne_zero_of_derivation_det_lem 𝒢 u f If hfA (fun b m => (h_step_30103 b m).1) hIf
  have h_step_18486 := ne_zero_of_derivation_det_lem 𝒢 v ξ h_step_32206 h_step_50307 (fun i l => (h_step_18994 i l).1) h_step_18651
  obtain ⟨aux_sym_2591, h_step_32599⟩ := h_step_13557 F 𝒢 a' X (L + aux_sym_4185 a' 1) β (f ∘ If) u
    (h_step_29834 _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨h_step_19581, fun b => hfU.2 (If b)⟩
    (𝒢.of_derivation_lem_215 hX1 le_rfl (by omega) huF) aux_sym_4852
  obtain ⟨h_step_48221, h_step_46372, -, h_step_53962, -, -⟩ := h_step_32599
  obtain ⟨aux_sym_10993, h_step_22719⟩ := h_step_13557 F 𝒢 a' X L (Fin r) (ξ ∘ h_step_32206) v (h_step_29834 L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using h_step_1872, fun k => h_step_15269.2 (h_step_32206 k)⟩ h_step_28090 h_step_18486
  obtain ⟨h_step_38718, h_step_7960, -, h_step_3713, h_step_27612, -⟩ := h_step_22719
  rw [← hc1, ← hc3] at h_step_48221 h_step_53962
  rw [← hc3] at h_step_38718 h_step_3713
  set aux_sym_2916 := matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 u f) If with h_step_19339
  set aux_sym_8306 := matrixDef_211 (𝒢.z.val ∘ ξ) (𝒢.aux_sym_6674 v ξ) h_step_32206 with h_step_54861
  have h_step_40964 : aux_sym_2591.map 𝒢.z.val = aux_sym_2916⁻¹ := h_step_46372
  have h_step_49536 : aux_sym_10993.map 𝒢.z.val = aux_sym_8306⁻¹ := h_step_7960
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', aux_sym_2591 b b' • u b' with hu'
  set aux_sym_9072 : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, aux_sym_10993 k i • v i with h_step_4865
  set W : Fin r → ι → 𝒢.K := fun k l => aux_sym_9072 k (ξ l) / ξ l with h_step_33335
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (h_step_32206 k)) / ξ (h_step_32206 k) * W k l with h_step_41166
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (h_step_32206 k)) / ξ (h_step_32206 k) * W k l :=
    fun i l => sum_eq_of_derivation_matrix_lem v aux_sym_10993 ξ h_step_32206 h_step_12211 h_step_27612 i l
  have h_step_2845 : ∀ b m, 𝒢.aux_sym_8954 X L1 (u' b (f m)) := fun b m =>
    aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (hfR m) fun i => h_step_14704 ▸ h_step_53962.2 b i
  have h_step_46649 : ∀ b l, 𝒢.aux_sym_8954 X L1 (u' b (ξ l)) := fun b l =>
    aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (h_step_25288 l) fun i => h_step_14704 ▸ h_step_53962.2 b i
  have h_step_36213 : ∀ k l, 𝒢.aux_sym_8954 X L1 (aux_sym_9072 k (ξ l)) := fun k l =>
    aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (h_step_25288 l) fun i => h_step_30786 (by omega) (h_step_3713.2 k i)
  have hfI : ∀ m, 𝒢.aux_sym_8954 X L1 (f m)⁻¹ := fun m =>
    h_step_30786 (by omega) (hInv h_step_43083 _ (by omega) (by omega) (hfR m))
  have h_step_16436 : ∀ l, 𝒢.aux_sym_8954 X L1 (ξ l)⁻¹ := fun l =>
    h_step_30786 (by omega) (hInv h_step_43083 _ (by omega) (by omega) (h_step_25288 l))
  have h_step_52882 : ∀ b m, 𝒢.aux_sym_8954 X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_2845 b m) (hfI m)
  have h_step_14299 : ∀ b l, 𝒢.aux_sym_8954 X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_46649 b l) (h_step_16436 l)
  have aux_sym_7253 : ∀ k l, 𝒢.aux_sym_8954 X L2 (W k l) := fun k l => by
    simp only [h_step_33335]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_36213 k l) (h_step_16436 l)
  have h_step_10149 : ∀ b l, 𝒢.aux_sym_8954 X aux_sym_658 (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.aux_sym_8954 X aux_sym_6390 (u' b (ξ (h_step_32206 k)) / ξ (h_step_32206 k) * W k l) := fun k => by
      rw [aux_sym_7299]; exact hMul L2 (by omega) (h_step_14299 b (h_step_32206 k)) (aux_sym_7253 k l)
    have h2 := sum_of_card_lem_6 𝒢 (fun L' => (h_step_3579 F 𝒢 a' X L').2.2.2.1) h_step_48612 h_step_51665 hX
      (fun k => u' b (ξ (h_step_32206 k)) / ξ (h_step_32206 k) * W k l) Finset.univ aux_sym_6390 (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (aux_sym_6390 + aux_sym_6736) (by omega) (h_step_30786 (by omega) (h_step_14299 b l)) h2
    exact h_step_30786 (by omega) h3
  have h_step_50315 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (h_step_30103 b m).1
  have h_step_10242 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (aux_sym_9303 ▸ hD h_step_43083 _ _ (by omega) (by omega) (h_step_25288 l) fun i => h_step_30786 (by omega) (huF.2 b i)).1
  have h_step_17868 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (h_step_18994 i l).1
  have hrf : 𝒢.aux_sym_6674 u' f = aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u f := by
    rw [← h_step_40964]; exact 𝒢.sum_eq_of_derivation_matrix_lem_2 aux_sym_2591 u f (fun b b' => (h_step_48221 b b').1) h_step_50315
  have h_step_6497 : 𝒢.aux_sym_6674 u' ξ = aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u ξ := by
    rw [← h_step_40964]; exact 𝒢.sum_eq_of_derivation_matrix_lem_2 aux_sym_2591 u ξ (fun b b' => (h_step_48221 b b').1) h_step_10242
  have hrv : 𝒢.aux_sym_6674 aux_sym_9072 ξ = aux_sym_8306⁻¹ * 𝒢.aux_sym_6674 v ξ := by
    rw [← h_step_49536]; exact 𝒢.sum_eq_of_derivation_matrix_lem_2 aux_sym_10993 v ξ (fun k i => (h_step_38718 k i).1) h_step_17868
  have h_step_13826 : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(aux_lem_517 𝒢.z 𝒢.isLocal (h_step_2845 b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(aux_lem_517 𝒢.z 𝒢.isLocal (h_step_46649 b l).1 (h_step_50307 l).1 (h_step_50307 l).2).2, ← h_step_6497]; rfl
  have h_step_7449 : ∀ k l, 𝒢.z.val (W k l) = (aux_sym_8306⁻¹ * 𝒢.aux_sym_6674 v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [h_step_33335]
    rw [(aux_lem_517 𝒢.z 𝒢.isLocal (h_step_36213 k l).1 (h_step_50307 l).1 (h_step_50307 l).2).2, ← hrv]; rfl
  have h_step_29782 : ∀ b l, 𝒢.z.val (h b l) = (aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (aux_sym_2916⁻¹ * 𝒢.aux_sym_6674 u ξ) b (h_step_32206 k) / 𝒢.z.val (ξ (h_step_32206 k)) *
        ((aux_sym_8306⁻¹ * 𝒢.aux_sym_6674 v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (h_step_32206 k)) / ξ (h_step_32206 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (h_step_14299 b (h_step_32206 k)).1 (aux_sym_7253 k l).1
    simp only [h_step_41166]
    rw [aux_lem_432 𝒢.z (h_step_14299 b l).1 (sum_lem_4 𝒢.z _ _ fun k _ => hm k).1,
      (sum_lem_4 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aux_lem_585 𝒢.z (h_step_14299 b (h_step_32206 k)).1 (aux_sym_7253 k l).1, hqv, h_step_7449]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.aux_sym_6674 u ξ) (h_step_32206 k) / 𝒢.z.val (ξ (h_step_32206 k))) ᵥ*
    aux_sym_8306⁻¹) with hC'
  have h_step_14333 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := sum_of_matrix_det_lem_2 (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.aux_sym_6674 u f) (𝒢.aux_sym_6674 u ξ) (𝒢.aux_sym_6674 v ξ) If
      h_step_32206 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, h_step_29782]
    rw [← h_step_54861] at e
    rw [← h_step_19339] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [h_step_13826]; exact h_step_26063 b m
  have h_step_39649 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [h_step_7449]; exact h_step_41263 k l
  have h_step_43491 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ auxDef_4738 r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h_step_48525 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h_step_48525 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (aux_sym_658 + aux_sym_4185 a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        of_alg_hom_lem_223 y' (h b l) fun O hQ hO =>
          alg_hom_sum_mem_of_derivation_lem 𝒢 h_step_32556 h_step_12211 aux_sym_7773 (u' b) h_step_32206 W hW O (h_step_43491 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact aux_le_lem_7798 (by simpa using hfU.1) h_step_15269.1 (by omega) hb2
      refine hIB F 𝒢 a' X aux_sym_658 d _ y' (h b l) w h_step_48612 (by omega) hX hμ ?_ (h_step_10149 b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact h_step_30786 (by omega) (h_step_52882 b m)
        · exact h_step_30786 (by omega) (aux_sym_7253 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact h_step_39649 k l'
    have hS : card β * X ^ ((d + 1) * size (aux_sym_658 + aux_sym_4185 a' 4)) ≤
        (X ^ size (L + aux_sym_4185 a' 6)) ^ (d + 1) := by
      set S := size (aux_sym_658 + aux_sym_4185 a' 4)
      have h1 : card β ≤ X ^ S := aux_le_lem_6670 hX (by rw [← h_step_8279]; omega)
      have h2 : 2 * S ≤ size (L + aux_sym_4185 a' 6) :=
        (aux_le_lem_5326 _).trans (aux_sym_7553 (by rw [← h_step_8279, ← h_step_46974]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + aux_sym_4185 a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + aux_sym_4185 a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + aux_sym_4185 a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [h_step_14333]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (aux_sym_658 + aux_sym_4185 a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (aux_sym_658 + aux_sym_4185 a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := h_step_42658 𝒢.K F 𝒢.z (auxDef_4738 r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have h_step_7991 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have h_step_23650 : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (h_step_7991 _ (h_step_10149 b l).1).mpr (alg_hom_sum_mem_of_derivation_lem 𝒢 h_step_32556 h_step_12211 aux_sym_7773 (u' b) h_step_32206 W hW O 𝒲.nat
        (fun m => (h_step_7991 _ (h_step_52882 b m).1).mp (hgb b m)) (fun k l' => (h_step_7991 _ (aux_sym_7253 k l').1).mp (h_step_39649 k l'))
        l)
    rw [h_step_14333]
    refine sum_le_of_finset_lem_15 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (h_step_23650 b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end aux_sym_5167.V.AuxNs1303
