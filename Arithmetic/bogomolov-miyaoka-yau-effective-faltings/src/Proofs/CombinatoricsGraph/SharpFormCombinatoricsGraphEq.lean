module
public import Proofs.MatrixLinear.SharpFormMatrixLinearPred110
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs2902SumEq722

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm.MatrixLinearNs2902
open Fintype (card)

theorem combinatorics_graph_eq_lem_382 : IsMatrixLinearEqPred1990 := by
  intro val_fld_4704 core_arithmetic_eq_lem_21894 h_step_hyp_4060 h_step_hyp_9506 h_step_hyp_15350 hIB h_step_hyp_48220 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_closed_hyp_32 f hτ
    hfU hfind h_exists_hyp_278 w C A B
  classical
  obtain ⟨hb2, hsa, h_le_hyp_4028, h_mem_hyp_1244, hbasis, -, -, -, -, h_step_hyp_5298, -, -⟩ := h_closed_hyp_32
  have h_le_hyp_13482 : 𝒢.s ≤ a' := h_le_hyp_4028.1
  have h_le_hyp_6866 : a' ≤ L := h_le_hyp_4028.2.1
  have hX : 2 ≤ X := h_le_hyp_4028.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_lt_hyp_2124 : 0 < a' := matrix_linear_le_lem_52 hb2
  have h_le_hyp_13342 : polynomialRingsDef_442 r a ≤ a' := matrix_linear_le_lem_992 hb2
  have h_step_hyp_15194 : a ≤ polynomialRingsDef_442 r a := polynomial_rings_le_lem_1210 r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have h_le_hyp_518 : r ≤ a' := by omega
  have h_le_hyp_5446 : card β ≤ a' := by omega
  have h_le_hyp_12864 : card ι ≤ a' := by have := h_mem_hyp_1244.1; omega
  have h_step_hyp_31844 : 𝒢.WittSubspaceNs64 X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.WittSubspaceNs64 X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have h_eq_hyp_4688 := matrix_linear_le_lem_1588 a' L r h_le_hyp_518
  obtain ⟨c1, hc1⟩ : ∃ c, c = sumDef_256 a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, norm_le_lem_26⟩ : ∃ c, c = sumDef_256 a' 2 := ⟨_, rfl⟩
  obtain ⟨matrix_linear_eq_lem_12938, hc3⟩ : ∃ c, c = sumDef_256 a' 3 := ⟨_, rfl⟩
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426⟩ : ∃ c, c = sumDef_256 a' 4 := ⟨_, rfl⟩
  obtain ⟨polynomial_rings_prop_lem_1164, h_step_hyp_53056⟩ : ∃ c, c = sumDef_256 a' 6 := ⟨_, rfl⟩
  obtain ⟨ArtinGaloisNs1956, hR1⟩ : ∃ R, R = (r + 1) * sumDef_256 a' 1 := ⟨_, rfl⟩
  have h_eq_hyp_5282 : (r + 6) * sumDef_256 a' 1 = ArtinGaloisNs1956 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [h_eq_hyp_5282] at h_eq_hyp_4688
  have h21 : c1 ≤ c2 := by rw [hc1, norm_le_lem_26]; exact abelian_heights_le_lem_308 a' (by norm_num)
  have h32 : c2 ≤ matrix_linear_eq_lem_12938 := by rw [norm_le_lem_26, hc3]; exact abelian_heights_le_lem_308 a' (by norm_num)
  have h_eq_hyp_9418 : matrix_linear_eq_lem_12938 ≤ combinatoricsGraphDef_634 := by rw [hc3, h_eq_hyp_1426]; exact abelian_heights_le_lem_308 a' (by norm_num)
  have h_le_hyp_3630 : 1 ≤ c1 := by rw [hc1]; exact abelian_heights_le_lem_298 a' 1
  rw [← hc1, ← norm_le_lem_26, ← hc3, ← h_eq_hyp_1426, ← h_step_hyp_53056] at h_eq_hyp_4688
  obtain ⟨h_eq_hyp_7516, h_le_hyp_4022⟩ : ∃ L', L' = L + c1 + matrix_linear_eq_lem_12938 := ⟨_, rfl⟩
  obtain ⟨L1, val_fld_5668⟩ : ∃ L', L' = h_eq_hyp_7516 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨ArtinGaloisNs1838, val_fld_4420⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨SchemesCurvesNs64, h_step_hyp_63388⟩ : ∃ L', L' = L + c1 + matrix_linear_eq_lem_12938 + c2 + (ArtinGaloisNs1956 + 5 * c1) := ⟨_, rfl⟩
  have h_step_hyp_33862 : ∀ L' k, L ≤ L' → L' + sumDef_256 a' k ≤ L + polynomial_rings_prop_lem_1164 → 𝒢.SchemesCurvesNs180 a' X L' k := fun L' k h1 h2 =>
    ⟨h_le_hyp_13482, h_le_hyp_6866.trans h1, hX, fun H hH hs => h_le_hyp_4028.2.2.2 H hH
      (core_arithmetic_le_lem_6308 hX1 le_rfl (polynomial_rings_le_lem_1326 (h_step_hyp_53056 ▸ h2)) hs)⟩
  have h_step_hyp_34918 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.MatrixLinearNs2330 X L' g → 𝒢.MatrixLinearNs2330 X L'' g :=
    fun h hg => 𝒢.polynomial_rings_le_lem_1544 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + polynomial_rings_prop_lem_1164 →
      𝒢.MatrixLinearNs2330 X L' g → (∀ i, 𝒢.MatrixLinearNs2330 X L' (d (𝒢.T i))) → 𝒢.MatrixLinearNs2330 X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      norm_le_lem_26 ▸ (h_step_hyp_4060 F 𝒢 a' X L').2.2.2.2.2.1 g d (h_step_hyp_33862 L' 2 h1 (norm_le_lem_26 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + polynomial_rings_prop_lem_1164 → 𝒢.MatrixLinearNs2330 X L' g →
      𝒢.MatrixLinearNs2330 X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((h_step_hyp_4060 F 𝒢 a' X L').2.2.2.2.1 g (h_step_hyp_33862 L' 0 h1 (by simpa [sumDef_256] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.MatrixLinearNs2330 X L' g → 𝒢.MatrixLinearNs2330 X L' g' →
      𝒢.MatrixLinearNs2330 X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ matrix_linear_prop_lem_2382 𝒢 (h_step_hyp_4060 F 𝒢 a' X L').2.2.2.1 h_le_hyp_13482 h_lt_hyp_2124 h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.MatrixLinearNs2330 X L' g → 𝒢.MatrixLinearNs2330 X L' g' →
      𝒢.MatrixLinearNs2330 X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ matrix_linear_prop_lem_1814 𝒢 (h_step_hyp_4060 F 𝒢 a' X L').2.2.2.1 h_le_hyp_13482 h_lt_hyp_2124 h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have h_mem_hyp_3902 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(h_mem_hyp_1244.2 l).1.1, (h_mem_hyp_1244.2 l).2⟩
  have h_ne_zero_hyp_416 : ∀ l, ξ l ≠ 0 := fun l h => (h_mem_hyp_3902 l).2 (by rw [h]; exact artin_galois_eq_zero_lem_6 _)
  have hfR : ∀ m, 𝒢.MatrixLinearNs2330 X h_eq_hyp_7516 (f m) := fun m => h_step_hyp_34918 (by omega) ((hfU.2 m).1)
  have h_step_hyp_28618 : ∀ l, 𝒢.MatrixLinearNs2330 X h_eq_hyp_7516 (ξ l) := fun l => h_step_hyp_34918 (by omega) (h_mem_hyp_1244.2 l).1
  have h_step_hyp_34146 : ∀ b m, 𝒢.MatrixLinearNs2330 X L1 (u b (f m)) := fun b m =>
    val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (hfR m) fun i => h_step_hyp_34918 (by omega) (huF.2 b i)
  have h_step_hyp_21472 : ∀ i l, 𝒢.MatrixLinearNs2330 X L1 (v i (ξ l)) := fun i l =>
    val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (h_step_hyp_28618 l) fun k => h_step_hyp_34918 (by omega) (h_step_hyp_31844.2 i k)
  obtain ⟨If, hIf, h_step_hyp_29492⟩ := core_arithmetic_eq_lem_21894 F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 u f) (fun m => (hfA m).2)
    hfind
  have h_eq_hyp_9638 := lin_indep_prop_of_submodule_lem_4 𝒢 h_step_hyp_9506 (h_step_hyp_33862 L1 2 (by omega) (by rw [← norm_le_lem_26]; omega))
    h_le_hyp_12864 v ξ I h_step_hyp_21472 h_step_hyp_5298
  obtain ⟨h_step_hyp_36496, h_step_hyp_21072, h_step_hyp_46690⟩ := core_arithmetic_eq_lem_21894 F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.polynomial_rings_eq_lem_4394 v ξ) (fun l => (h_mem_hyp_3902 l).2)
    h_eq_hyp_9638
  have core_arithmetic_lt_lem_364 := matrix_linear_ne_zero_of_det_lem_4 𝒢 u f If hfA (fun b m => (h_step_hyp_34146 b m).1) hIf
  have h_eq_hyp_3244 := matrix_linear_ne_zero_of_det_lem_4 𝒢 v ξ h_step_hyp_36496 h_mem_hyp_3902 (fun i l => (h_step_hyp_21472 i l).1) h_step_hyp_21072
  obtain ⟨MatrixLinearNs746, h_val_hyp_196⟩ := h_step_hyp_15350 F 𝒢 a' X (L + sumDef_256 a' 1) β (f ∘ If) u
    (h_step_hyp_33862 _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨h_le_hyp_5446, fun b => hfU.2 (If b)⟩
    (𝒢.polynomial_rings_prop_lem_1452 hX1 le_rfl (by omega) huF) core_arithmetic_lt_lem_364
  obtain ⟨h_step_hyp_54448, h_step_hyp_52398, -, h_step_hyp_60986, -, -⟩ := h_val_hyp_196
  obtain ⟨CoreArithmeticNs4006, h_step_hyp_25710⟩ := h_step_hyp_15350 F 𝒢 a' X L (Fin r) (ξ ∘ h_step_hyp_36496) v (h_step_hyp_33862 L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using h_le_hyp_518, fun k => h_mem_hyp_1244.2 (h_step_hyp_36496 k)⟩ h_step_hyp_31844 h_eq_hyp_3244
  obtain ⟨h_step_hyp_43822, h_step_hyp_9050, -, h_step_hyp_4212, h_step_hyp_31292, -⟩ := h_step_hyp_25710
  rw [← hc1, ← hc3] at h_step_hyp_54448 h_step_hyp_60986
  rw [← hc3] at h_step_hyp_43822 h_step_hyp_4212
  set PolynomialRingsNs654 := abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 u f) If with h_det_hyp_42
  set CombinatoricsGraphNs820 := abelianHeightsDef_496 (𝒢.z.val ∘ ξ) (𝒢.polynomial_rings_eq_lem_4394 v ξ) h_step_hyp_36496 with h_step_hyp_61964
  have h_step_hyp_46378 : MatrixLinearNs746.map 𝒢.z.val = PolynomialRingsNs654⁻¹ := h_step_hyp_52398
  have h_step_hyp_55934 : CoreArithmeticNs4006.map 𝒢.z.val = CombinatoricsGraphNs820⁻¹ := h_step_hyp_9050
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', MatrixLinearNs746 b b' • u b' with hu'
  set matrix_eq_lem_2474 : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, CoreArithmeticNs4006 k i • v i with h_step_hyp_5540
  set W : Fin r → ι → 𝒢.K := fun k l => matrix_eq_lem_2474 k (ξ l) / ξ l with h_eq_hyp_5796
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (h_step_hyp_36496 k)) / ξ (h_step_hyp_36496 k) * W k l with h_step_hyp_46598
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (h_step_hyp_36496 k)) / ξ (h_step_hyp_36496 k) * W k l :=
    fun i l => sum_eq_of_matrix_lem_68 v CoreArithmeticNs4006 ξ h_step_hyp_36496 h_ne_zero_hyp_416 h_step_hyp_31292 i l
  have h_step_hyp_3284 : ∀ b m, 𝒢.MatrixLinearNs2330 X L1 (u' b (f m)) := fun b m =>
    val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (hfR m) fun i => h_le_hyp_4022 ▸ h_step_hyp_60986.2 b i
  have h_step_hyp_52688 : ∀ b l, 𝒢.MatrixLinearNs2330 X L1 (u' b (ξ l)) := fun b l =>
    val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (h_step_hyp_28618 l) fun i => h_le_hyp_4022 ▸ h_step_hyp_60986.2 b i
  have h_step_hyp_41004 : ∀ k l, 𝒢.MatrixLinearNs2330 X L1 (matrix_eq_lem_2474 k (ξ l)) := fun k l =>
    val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (h_step_hyp_28618 l) fun i => h_step_hyp_34918 (by omega) (h_step_hyp_4212.2 k i)
  have hfI : ∀ m, 𝒢.MatrixLinearNs2330 X L1 (f m)⁻¹ := fun m =>
    h_step_hyp_34918 (by omega) (hInv h_eq_hyp_7516 _ (by omega) (by omega) (hfR m))
  have h_step_hyp_18602 : ∀ l, 𝒢.MatrixLinearNs2330 X L1 (ξ l)⁻¹ := fun l =>
    h_step_hyp_34918 (by omega) (hInv h_eq_hyp_7516 _ (by omega) (by omega) (h_step_hyp_28618 l))
  have h_eq_hyp_9244 : ∀ b m, 𝒢.MatrixLinearNs2330 X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_hyp_3284 b m) (hfI m)
  have h_step_hyp_16228 : ∀ b l, 𝒢.MatrixLinearNs2330 X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_hyp_52688 b l) (h_step_hyp_18602 l)
  have val_fld_4384 : ∀ k l, 𝒢.MatrixLinearNs2330 X L2 (W k l) := fun k l => by
    simp only [h_eq_hyp_5796]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_step_hyp_41004 k l) (h_step_hyp_18602 l)
  have h_step_hyp_11556 : ∀ b l, 𝒢.MatrixLinearNs2330 X SchemesCurvesNs64 (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.MatrixLinearNs2330 X ArtinGaloisNs1838 (u' b (ξ (h_step_hyp_36496 k)) / ξ (h_step_hyp_36496 k) * W k l) := fun k => by
      rw [val_fld_4420]; exact hMul L2 (by omega) (h_step_hyp_16228 b (h_step_hyp_36496 k)) (val_fld_4384 k l)
    have h2 := matrix_linear_le_of_mvpoly_poly_lem_52 𝒢 (fun L' => (h_step_hyp_4060 F 𝒢 a' X L').2.2.2.1) h_le_hyp_13482 h_lt_hyp_2124 hX
      (fun k => u' b (ξ (h_step_hyp_36496 k)) / ξ (h_step_hyp_36496 k) * W k l) Finset.univ ArtinGaloisNs1838 (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (ArtinGaloisNs1838 + ArtinGaloisNs1956) (by omega) (h_step_hyp_34918 (by omega) (h_step_hyp_16228 b l)) h2
    exact h_step_hyp_34918 (by omega) h3
  have h_step_hyp_56838 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (h_step_hyp_34146 b m).1
  have h_step_hyp_11648 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (val_fld_5668 ▸ hD h_eq_hyp_7516 _ _ (by omega) (by omega) (h_step_hyp_28618 l) fun i => h_step_hyp_34918 (by omega) (huF.2 b i)).1
  have h_step_hyp_20198 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (h_step_hyp_21472 i l).1
  have hrf : 𝒢.polynomial_rings_eq_lem_4394 u' f = PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u f := by
    rw [← h_step_hyp_46378]; exact 𝒢.sum_eq_of_matrix_lem_288 MatrixLinearNs746 u f (fun b b' => (h_step_hyp_54448 b b').1) h_step_hyp_56838
  have h_step_hyp_7406 : 𝒢.polynomial_rings_eq_lem_4394 u' ξ = PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u ξ := by
    rw [← h_step_hyp_46378]; exact 𝒢.sum_eq_of_matrix_lem_288 MatrixLinearNs746 u ξ (fun b b' => (h_step_hyp_54448 b b').1) h_step_hyp_11648
  have hrv : 𝒢.polynomial_rings_eq_lem_4394 matrix_eq_lem_2474 ξ = CombinatoricsGraphNs820⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 v ξ := by
    rw [← h_step_hyp_55934]; exact 𝒢.sum_eq_of_matrix_lem_288 CoreArithmeticNs4006 v ξ (fun k i => (h_step_hyp_43822 k i).1) h_step_hyp_20198
  have h_step_hyp_15664 : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (h_step_hyp_3284 b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (h_step_hyp_52688 b l).1 (h_mem_hyp_3902 l).1 (h_mem_hyp_3902 l).2).2, ← h_step_hyp_7406]; rfl
  have h_step_hyp_8462 : ∀ k l, 𝒢.z.val (W k l) = (CombinatoricsGraphNs820⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [h_eq_hyp_5796]
    rw [(polynomial_rings_mem_lem_6 𝒢.z 𝒢.isLocal (h_step_hyp_41004 k l).1 (h_mem_hyp_3902 l).1 (h_mem_hyp_3902 l).2).2, ← hrv]; rfl
  have h_step_hyp_33808 : ∀ b l, 𝒢.z.val (h b l) = (PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (PolynomialRingsNs654⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 u ξ) b (h_step_hyp_36496 k) / 𝒢.z.val (ξ (h_step_hyp_36496 k)) *
        ((CombinatoricsGraphNs820⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (h_step_hyp_36496 k)) / ξ (h_step_hyp_36496 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (h_step_hyp_16228 b (h_step_hyp_36496 k)).1 (val_fld_4384 k l).1
    simp only [h_step_hyp_46598]
    rw [artin_galois_mem_lem_14 𝒢.z (h_step_hyp_16228 b l).1 (sum_mem_lem_4 𝒢.z _ _ fun k _ => hm k).1,
      (sum_mem_lem_4 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_16228 b (h_step_hyp_36496 k)).1 (val_fld_4384 k l).1, hqv, h_step_hyp_8462]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.polynomial_rings_eq_lem_4394 u ξ) (h_step_hyp_36496 k) / 𝒢.z.val (ξ (h_step_hyp_36496 k))) ᵥ*
    CombinatoricsGraphNs820⁻¹) with hC'
  have h_step_hyp_16272 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := sum_eq_of_matrix_det_lem_14 (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.polynomial_rings_eq_lem_4394 u f) (𝒢.polynomial_rings_eq_lem_4394 u ξ) (𝒢.polynomial_rings_eq_lem_4394 v ξ) If
      h_step_hyp_36496 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, h_step_hyp_33808]
    rw [← h_step_hyp_61964] at e
    rw [← h_det_hyp_42] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [h_step_hyp_15664]; exact h_step_hyp_29492 b m
  have h_step_hyp_44912 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [h_step_hyp_8462]; exact h_step_hyp_46690 k l
  have h_step_hyp_49164 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ polynomialRingsDef_442 r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h_eq_hyp_8490 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h_eq_hyp_8490 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (SchemesCurvesNs64 + sumDef_256 a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        matrix_linear_prop_lem_2544 y' (h b l) fun O hQ hO =>
          matrix_linear_prop_of_sum_lem_64 𝒢 h_exists_hyp_278 h_ne_zero_hyp_416 val_fld_4704 (u' b) h_step_hyp_36496 W hW O (h_step_hyp_49164 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact matrix_linear_le_lem_1814 (by simpa using hfU.1) h_mem_hyp_1244.1 (by omega) hb2
      refine hIB F 𝒢 a' X SchemesCurvesNs64 d _ y' (h b l) w h_le_hyp_13482 (by omega) hX hμ ?_ (h_step_hyp_11556 b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact h_step_hyp_34918 (by omega) (h_eq_hyp_9244 b m)
        · exact h_step_hyp_34918 (by omega) (val_fld_4384 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact h_step_hyp_44912 k l'
    have hS : card β * X ^ ((d + 1) * size (SchemesCurvesNs64 + sumDef_256 a' 4)) ≤
        (X ^ size (L + sumDef_256 a' 6)) ^ (d + 1) := by
      set S := size (SchemesCurvesNs64 + sumDef_256 a' 4)
      have h1 : card β ≤ X ^ S := matrix_linear_le_lem_1544 hX (by rw [← h_eq_hyp_1426]; omega)
      have h2 : 2 * S ≤ size (L + sumDef_256 a' 6) :=
        (matrix_linear_le_lem_1226 _).trans (polynomial_rings_le_lem_1326 (by rw [← h_eq_hyp_1426, ← h_step_hyp_53056]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + sumDef_256 a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + sumDef_256 a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + sumDef_256 a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [h_step_hyp_16272]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (SchemesCurvesNs64 + sumDef_256 a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (SchemesCurvesNs64 + sumDef_256 a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := h_step_hyp_48220 𝒢.K F 𝒢.z (polynomialRingsDef_442 r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have h_mem_hyp_658 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have h_step_hyp_26740 : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (h_mem_hyp_658 _ (h_step_hyp_11556 b l).1).mpr (matrix_linear_prop_of_sum_lem_64 𝒢 h_exists_hyp_278 h_ne_zero_hyp_416 val_fld_4704 (u' b) h_step_hyp_36496 W hW O 𝒲.nat
        (fun m => (h_mem_hyp_658 _ (h_eq_hyp_9244 b m).1).mp (hgb b m)) (fun k l' => (h_mem_hyp_658 _ (val_fld_4384 k l').1).mp (h_step_hyp_44912 k l'))
        l)
    rw [h_step_hyp_16272]
    refine sum_le_lem_154 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (h_step_hyp_26740 b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end Arithmetic2.V.SharpForm
