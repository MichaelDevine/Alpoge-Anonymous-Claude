module
public import Proofs.PolynomialRings.PolynomialRingsNs728MvpolyPolySupp
public import Proofs.MatrixLinear.PolynomialRingsNs728AbstractMatrixLinear108

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.SharpForm.PolynomialRingsNs728 Arithmetic2.V.SharpForm.PolynomialRingsSizedNs Submodule
open Fintype (card)

theorem matrix_linear_eq_lem_868 : PolynomialRingsNs728 := by
  intro h_subset_hyp_210 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro h_le_hyp_4028 hU hg core_arithmetic_eq_lem_15176 hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with h_eq_hyp_5796
  have hsa : 𝒢.s ≤ a := h_le_hyp_4028.1
  have h_lt_hyp_154 : a ≤ L := h_le_hyp_4028.2.1
  have hX : 2 ≤ X := h_le_hyp_4028.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have h_le_hyp_11598 : 20 ≤ sumDef_256 a 2 := by
    unfold sumDef_256
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have h_eq_hyp_1426 : 20 * sumDef_256 a 2 ≤ sumDef_256 a 4 := by
    rw [show 4 = 2 + 2 from rfl, polynomial_rings_le_lem_1240]
    exact Nat.mul_le_mul_right _ h_le_hyp_11598
  have h_le_hyp_5458 : sumDef_256 a 1 ≤ sumDef_256 a 2 := abelian_heights_le_lem_308 a (by norm_num)
  have h_le_hyp_296 : sumDef_256 a 0 ≤ sumDef_256 a 2 := abelian_heights_le_lem_308 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.MatrixLinearNs2330 X L₁ x → 𝒢.MatrixLinearNs2330 X L₂ x :=
    fun h hx => polynomial_rings_le_lem_1544 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.MatrixLinearNs2330 X L₁ x → 𝒢.MatrixLinearNs2330 X L₁ y →
      𝒢.MatrixLinearNs2330 X (L₁ + sumDef_256 a 1) (x * y) := fun h => matrix_linear_prop_lem_2382 hR hsa h hX polynomial_rings_lt_lem_106
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.MatrixLinearNs2330 X L₁ x → 𝒢.MatrixLinearNs2330 X L₁ y →
      𝒢.MatrixLinearNs2330 X (L₁ + sumDef_256 a 1) (x - y) := fun h => matrix_linear_prop_lem_1814 hR hsa h hX polynomial_rings_lt_lem_106
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.MatrixLinearNs2330 X L₁ (t i)) →
      𝒢.MatrixLinearNs2330 X (L₁ + sumDef_256 a 1) (∑ i, t i) := fun t h ht => matrix_linear_le_of_mvpoly_poly_lem_52 hR hsa h hX hU.1 t ht
  have diff_deriv_eq_lem_12 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.MatrixLinearNs2330 X L (d (𝒢.T j))) → 𝒢.MatrixLinearNs2330 X L x →
      𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (matrix_linear_prop_lem_1478 h_le_hyp_4028 le_rfl (by omega)) hx hd
  have h_step_hyp_31584 : ∀ i, 𝒢.MatrixLinearNs2330 X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (matrix_linear_prop_lem_1478 h_le_hyp_4028 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have h_step_hyp_45240 : 𝒢.WittSubspaceNs64 X L 𝒢.D := polynomial_rings_eq_lem_6296 hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d (f i)) →
      𝒢.MatrixLinearNs2330 X (L + 2 * sumDef_256 a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (h_step_hyp_31584 i)))
  have h_step_hyp_51758 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d (f i))) →
      𝒢.MatrixLinearNs2330 X (L + 4 * sumDef_256 a 2) (sumDef_378 f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * sumDef_256 a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * sumDef_256 a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have h_step_hyp_14588 : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d (f i))) →
      (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d (g i))) → (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d' (f i))) →
      (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d' (g i))) → 𝒢.MatrixLinearNs2330 X (L + 5 * sumDef_256 a 2) (submoduleSumDef_2 f g d d') :=
    fun d d' artin_galois_eq_lem_6832 matrix_linear_eq_lem_5466 h_diff_hyp_66 h_le_hyp_3794 =>
    mono (by omega) (hsum (L₁ := L + 4 * sumDef_256 a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * sumDef_256 a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * sumDef_256 a 2) (by omega) (mono (by omega) (h_le_hyp_3794 i)) (hq d i (artin_galois_eq_lem_6832 i))))
        (mono (by omega) (hmul (L₁ := L + 2 * sumDef_256 a 2) (by omega) (mono (by omega) (matrix_linear_eq_lem_5466 i)) (hq d' i (h_diff_hyp_66 i))))))
  have hDf : ∀ j i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (𝒢.D j (f i)) := fun j i => diff_deriv_eq_lem_12 _ (h_step_hyp_45240.2 j) (hU.2 i).1
  have h_eq_hyp_986 : ∀ j i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (𝒢.D j (g i)) := fun j i => diff_deriv_eq_lem_12 _ (h_step_hyp_45240.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (v b (f i)) := fun b i => diff_deriv_eq_lem_12 _ (core_arithmetic_eq_lem_15176.2 b) (hU.2 i).1
  have h_step_hyp_11082 : ∀ b i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (v b (g i)) := fun b i => diff_deriv_eq_lem_12 _ (core_arithmetic_eq_lem_15176.2 b) (hg i)
  obtain ⟨nu, u, h_step_hyp_48592, h_step_hyp_59656⟩ := ((hL ℚ 𝒢 a X L (matrix_linear_prop_lem_1478 h_le_hyp_4028 le_rfl (by omega))).2.2 μ v core_arithmetic_eq_lem_15176).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_step_hyp_56340
  have h_submodule_mem_hyp_80 : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (h_step_hyp_59656 (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (h_submodule_mem_hyp_80 j)
  have h_step_hyp_48326 : ∀ j x, 𝒢.MatrixLinearNs2330 X (L + 2 * sumDef_256 a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + sumDef_256 a 2) (matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (by omega))).2.2 _ V h_step_hyp_48592).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (h_step_hyp_45240.2 j i)) x
    exact mono (by omega) h
  obtain ⟨IsTensorLiouvilleExistsPred64, hBD⟩ : ∃ IsTensorLiouvilleExistsPred64 : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, IsTensorLiouvilleExistsPred64 j b = submoduleSumDef_2 f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_hyp_42634, h_step_hyp_38582⟩ : ∃ h_step_hyp_42634 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, h_step_hyp_42634 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_hyp_14908, h_step_hyp_62952⟩ : ∃ h_step_hyp_14908 : Fin 𝒢.s → 𝒢.K, ∀ j, h_step_hyp_14908 j = sumDef_378 f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_hyp_61330, h_step_hyp_61556⟩ : ∃ h_step_hyp_61330 : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      h_step_hyp_61330 p j = IsTensorLiouvilleExistsPred64 j p.1 * sumDef_378 f g (v p.2) - IsTensorLiouvilleExistsPred64 j p.2 * sumDef_378 f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have h_le_hyp_7178 : ∀ k j, 𝒢.MatrixLinearNs2330 X (L + 7 * sumDef_256 a 2) (h_step_hyp_42634 k j) := fun k j => by
    rw [h_step_hyp_38582]; exact mono (by omega) (h_step_hyp_48326 j _)
  have h_step_hyp_28214 : ∀ j, 𝒢.MatrixLinearNs2330 X (L + 7 * sumDef_256 a 2) (h_step_hyp_14908 j) := fun j => by
    rw [h_step_hyp_62952]; exact mono (by omega) (h_step_hyp_51758 _ (hDf j))
  have h_step_hyp_28524 : ∀ p j, 𝒢.MatrixLinearNs2330 X (L + 7 * sumDef_256 a 2) (h_step_hyp_61330 p j) := fun p j => by
    have hB : ∀ b, 𝒢.MatrixLinearNs2330 X (L + 5 * sumDef_256 a 2) (IsTensorLiouvilleExistsPred64 j b) := fun b => by
      rw [hBD]; exact h_step_hyp_14588 _ _ (hDf j) (h_eq_hyp_986 j) (hvf b) (h_step_hyp_11082 b)
    rw [h_step_hyp_61556]
    exact mono (by omega) (hsub (L₁ := L + 6 * sumDef_256 a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * sumDef_256 a 2) (by omega) (hB _) (mono (by omega) (h_step_hyp_51758 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * sumDef_256 a 2) (by omega) (hB _) (mono (by omega) (h_step_hyp_51758 _ (hvf p.1))))))
  have h_step_hyp_22318 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_mem_hyp_2280 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, h_step_hyp_42634 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [h_step_hyp_38582]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_step_hyp_22318 d, Fintype.sum_sum_type]
        simp [h_step_hyp_56340, he]
      have := Fintype.linearIndependent_iff.1 h_step_hyp_48592.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_step_hyp_22318 d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have h_step_hyp_50184 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, sumDef_378 f g d = ∑ j, h_step_hyp_14908 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← matrix_linear_eq_lem_6870, map_sum]
    simp only [map_smul, matrix_linear_eq_lem_6870, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_hyp_62952, mul_comm]
  have h_step_hyp_8472 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, matrixLinearDef_312 f g d (v b) = ∑ j, IsTensorLiouvilleExistsPred64 j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, matrix_linear_eq_lem_3432, hBD, mul_comm]
  have h_step_hyp_39758 : ∀ e : μ → 𝒢.K, sumDef_378 f g (∑ b, e b • v b) = ∑ b, e b * sumDef_378 f g (v b) := fun e => by
    rw [← matrix_linear_eq_lem_6870, map_sum]
    simp only [map_smul, matrix_linear_eq_lem_6870, smul_eq_mul]
  obtain ⟨w₀, h_step_hyp_1206, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_step_hyp_60164 : sumDef_378 f g w₀ = 1 := by
    simp only [sumDef_378, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, sumDef_378 f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 h_step_hyp_1206
    rw [← he, h_step_hyp_39758] at h_step_hyp_60164
    simp [hcon] at h_step_hyp_60164
  have ha₀' : matrixLinearDef_108 f g (v a₀) ≠ 0 := by rwa [matrix_linear_eq_lem_6870]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (matrixLinearDef_108 f g) := ⟨_, rfl⟩
  have h_step_hyp_55882 : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (matrixLinearDef_108 f g) := hH
  have h_mem_hyp_490 : ∀ d ∈ H, sumDef_378 f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have h_iff_hyp_78 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, h_step_hyp_42634 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_step_hyp_14908 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, matrix_linear_eq_lem_6870, h_mem_hyp_2280, h_step_hyp_50184]
  have h_sum_hyp_68 : ∀ d b b', ∑ j, h_step_hyp_61330 (b, b') j * d (𝒢.T j) =
      matrixLinearDef_312 f g d (v b) * sumDef_378 f g (v b') - matrixLinearDef_312 f g d (v b') * sumDef_378 f g (v b) := by
    intro d b b'
    rw [h_step_hyp_8472 d b, h_step_hyp_8472 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_hyp_61556]; ring
  have val_fld_892 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, matrixLinearDef_312 f g d x = 0) ↔
      ((∀ k, ∑ j, h_step_hyp_42634 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_step_hyp_14908 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, h_step_hyp_61330 p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := matrix_linear_iff_lem_1078 (matrixLinearDef_312 f g) (matrixLinearDef_108 f g) v ha₀' d
    rw [← h_step_hyp_55882] at hk
    simp only [matrix_linear_eq_lem_6870] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(h_iff_hyp_78 d).1 hd, fun p => by rw [h_sum_hyp_68]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(h_iff_hyp_78 d).2 hd, hk.2 fun b b' => by rw [← h_sum_hyp_68]; exact h (b, b')⟩
  obtain ⟨nR, IsPolynomialRingsExistsPred342, h_step_hyp_46156, h_submodule_hyp_38⟩ := ((hL ℚ 𝒢 a X (L + 7 * sumDef_256 a 2)
    (matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim h_step_hyp_42634 fun _ => h_step_hyp_14908) h_step_hyp_61330)
    (by rintro ((k | _) | p) i; exacts [h_le_hyp_7178 k i, h_step_hyp_28214 i, h_step_hyp_28524 p i]) (fun _ x => x.elim0)
  have h_supp_subset_hyp_20 : ∀ d, d ∈ span 𝒢.K (Set.range IsPolynomialRingsExistsPred342) ↔ d ∈ H ∧ ∀ x ∈ H, matrixLinearDef_312 f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) IsPolynomialRingsExistsPred342) = Set.range IsPolynomialRingsExistsPred342 := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, h_submodule_hyp_38, val_fld_892]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have h_mem_hyp_98 : 𝒢.WittSubspaceNs64 X (L + 8 * sumDef_256 a 2) IsPolynomialRingsExistsPred342 := by
    have := polynomial_rings_prop_of_inj_lem_44 h_step_hyp_46156 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have h_mem_hyp_2292 : ∀ x, IsPolynomialRingsExistsPred342 x ∈ H := fun x => ((h_supp_subset_hyp_20 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨matrix_linear_le_lem_2276, w, h_step_hyp_21778, h_step_hyp_55026⟩ := ((hL ℚ 𝒢 a X (L + 8 * sumDef_256 a 2)
    (matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (by omega))).2.2 _ IsPolynomialRingsExistsPred342 h_mem_hyp_98).2.2 (Fin nu ⊕ Unit) (Sum.elim h_step_hyp_42634 fun _ => h_step_hyp_14908)
    (by rintro (k | _) i; exacts [mono (by omega) (h_le_hyp_7178 k i), mono (by omega) (h_step_hyp_28214 i)])
    (by
      intro m x
      have := (h_iff_hyp_78 (IsPolynomialRingsExistsPred342 x)).1 (h_mem_hyp_2292 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_step_hyp_47808 : span 𝒢.K (Set.range (Sum.elim IsPolynomialRingsExistsPred342 w)) = H := by
    ext d
    rw [h_step_hyp_55026, h_iff_hyp_78]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have h_mem_hyp_3188 : ∀ x, Sum.elim IsPolynomialRingsExistsPred342 w x ∈ H := fun x => h_step_hyp_47808 ▸ subset_span ⟨x, rfl⟩
  have det_exists_lem_30 : ∀ x, matrixLinearDef_108 f g (Sum.elim IsPolynomialRingsExistsPred342 w x) = 0 := fun x => by
    rw [matrix_linear_eq_lem_6870]; exact h_mem_hyp_490 _ (h_mem_hyp_3188 x)
  have h_eq_hyp_1432 := lin_indep_prop_lem_98 (matrixLinearDef_108 f g) (Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 w) fun _ : Unit => v a₀)
    h_step_hyp_21778.1 det_exists_lem_30 ha₀'
  have h_eq_hyp_8328 := matrix_linear_eq_of_submodule_lem_80 (matrixLinearDef_108 f g) W (Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 w) fun _ : Unit => v a₀)
    (h_step_hyp_47808.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, h_step_hyp_27696, h_step_hyp_7728, h_step_hyp_23994, h_step_hyp_45864, h_step_hyp_27610, h_step_hyp_57854, h_step_hyp_18284⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have h_step_hyp_334 : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [matrix_linear_eq_lem_3390 (matrixLinearDef_108 f g) b₀ (fun x => by rw [matrix_linear_eq_lem_6870]; exact h_step_hyp_45864 x)
      (by rwa [matrix_linear_eq_lem_6870]), h_step_hyp_7728, hH]
  have h_mem_hyp_3766 : ∀ x y, x ∈ H → y ∈ H → sumDef_378 f g ⁅x, y⁆ = matrixLinearDef_312 f g x y := fun x y hx hy => by
    rw [matrix_linear_eq_lem_3432]
    exact h_subset_hyp_210 𝒢.K κ f g x y (h_mem_hyp_490 x hx) (h_mem_hyp_490 y hy)
  have h_step_hyp_26302 : ∀ y, b₀ (.inl y) ∈ H := fun y => h_step_hyp_334 ▸ subset_span ⟨y, rfl⟩
  have h_step_hyp_54534 : ∀ x y, matrixLinearDef_312 f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (h_mem_hyp_3766 _ _ (h_step_hyp_26302 _) (h_step_hyp_26302 _)).symm.trans (h_step_hyp_57854 x y)
  have h_le_hyp_12580 : (Matrix.of fun c c' => matrixLinearDef_312 f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert h_step_hyp_18284 using 2
    ext c c'
    exact (h_mem_hyp_3766 _ _ (h_step_hyp_26302 _) (h_step_hyp_26302 _)).symm
  have h_step_hyp_54386 : span 𝒢.K (Set.range IsPolynomialRingsExistsPred342) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [matrix_linear_iff_of_matrix_det_lem (matrixLinearDef_312 f g) (b₀ ∘ Sum.inl) h_step_hyp_54534 h_le_hyp_12580 d, h_step_hyp_334, h_supp_subset_hyp_20]
  have h_lin_indep_hyp_54 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := h_step_hyp_27696.comp _ Sum.inl_injective
  have h_lin_indep_hyp_38 : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := h_lin_indep_hyp_54.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card h_mem_hyp_98.1
    rw [h_step_hyp_54386, finrank_span_eq_card h_lin_indep_hyp_38] at h1
    simpa using h1.symm
  have prop_fld_2238 : nR + matrix_linear_le_lem_2276 = r₀ + c₀ := by
    have h1 := finrank_span_eq_card h_step_hyp_21778.1
    rw [h_step_hyp_47808, ← h_step_hyp_334, finrank_span_eq_card h_lin_indep_hyp_54] at h1
    simpa using h1.symm
  refine ⟨nR, matrix_linear_le_lem_2276, Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 w) fun _ => v a₀, ⟨h_eq_hyp_1432, ?_⟩, h_eq_hyp_8328,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (h_step_hyp_21778.2 (.inl x) i)
    · exact mono (by omega) (h_step_hyp_21778.2 (.inr x) i)
    · exact mono (by omega) (core_arithmetic_eq_lem_15176.2 a₀ i)
  · rw [h_eq_hyp_8328]
    exact hinv
  · show IsSubmoduleMemPred (span 𝒢.K (Set.range IsPolynomialRingsExistsPred342))
    rw [h_step_hyp_54386]
    exact h_step_hyp_23994
  · intro x
    exact h_mem_hyp_490 _ (h_mem_hyp_3188 x)
  · intro x y
    show sumDef_378 f g ⁅IsPolynomialRingsExistsPred342 x, Sum.elim IsPolynomialRingsExistsPred342 w y⁆ = 0
    rw [h_mem_hyp_3766 _ _ (h_mem_hyp_2292 x) (h_mem_hyp_3188 y)]
    exact ((h_supp_subset_hyp_20 _).1 (subset_span ⟨x, rfl⟩)).2 _ (h_mem_hyp_3188 y)
  · have key := det_ne_zero_of_fin_place_matrix_lem (matrixLinearDef_312 f g) (Sum.elim IsPolynomialRingsExistsPred342 w) h_step_hyp_21778.1
      (fun d => by rw [Sum.elim_comp_inl, h_step_hyp_47808, h_supp_subset_hyp_20]) fun x _ y _ => submodule_eq_lem_326 f g x y
    convert key using 2
    ext c c'
    exact h_mem_hyp_3766 _ _ (h_mem_hyp_3188 (.inr c)) (h_mem_hyp_3188 (.inr c'))

end Arithmetic2.V.SharpForm
