module
public import Proofs.CoreArithmetic.MatrixLinearNs798CoreArithmeticLe
public import Proofs.MatrixLinear.MatrixLinearNs798MatrixLinearMatrix
public import Proofs.AbelianHeights.MatrixLinearNs798AbelianHeightsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 MatrixLinearNs798 PolynomialRingsSizedNs
open Fintype (card)

theorem matrix_linear_eq_lem_8916 : MatrixLinearNs798 := by
  intro hPL h_step_hyp_30772 core_arithmetic_eq_lem_21894 h_eq_hyp_9156 h_mem_hyp_440 hFH h_step_hyp_52242 h_step_hyp_21180 h_finrank_le_hyp_46 h_finrank_le_hyp_168 h_step_hyp_47036 h_step_hyp_53688 hDF h_scheme_hyp_54 hCB h_step_hyp_55322 h_mem_hyp_3310 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka mvpoly_poly_ideal_exists_lem_42 hA h_eq_hyp_3882 h_step_hyp_51808 hG h_le_hyp_2732 hΛ h_step_hyp_47336
  obtain ⟨primeDef_116, h_step_hyp_39782, h_step_hyp_15914, hInv⟩ := h_step_hyp_51808
  obtain ⟨θ, h_ne_zero_hyp_2022, hθ⟩ := h_step_hyp_47336
  have hX : 2 ≤ X := h_eq_hyp_3882.2.2.2.1
  have h_le_hyp_13482 : 𝒢.s ≤ a' := h_eq_hyp_3882.1
  have h_le_hyp_6866 : a' ≤ L := h_eq_hyp_3882.2.1
  have h_le_hyp_4022 : 0 < L := h_eq_hyp_3882.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) h_ne_zero_hyp_2022
    · exact h
  have h_le_hyp_9748 : 𝒢.s ≤ card ι := by simpa using h_step_hyp_39782.fintype_card_le_finrank
  have h_le_hyp_6602 : card ι ≤ a := primeDef_116.1.1
  have hrs : r + card β = 𝒢.s := by simpa using h_step_hyp_15914.2
  have hra : r ≤ a := by omega
  have h_eq_hyp_8056 := (core_arithmetic_le_lem_4508 hra hka).trans mvpoly_poly_ideal_exists_lem_42
  obtain ⟨h4, h_step_hyp_34306, h_eq_hyp_6070⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at h_eq_hyp_8056 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at h_eq_hyp_8056 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (polynomial_rings_le_lem_1688 a' 10).trans hA
  have h_step_hyp_46682 : sumDef_256 a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have h_le_hyp_7092 : ∀ N, N ≤ sumDef_256 a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans h_step_hyp_46682).trans (Nat.le_mul_of_pos_right _ h_le_hyp_4022)
  have h_le_hyp_11814 : ∀ N, N ≤ sumDef_256 a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans h_step_hyp_46682)
  have h_le_hyp_9092 : 1 + sumDef_256 a' 9 ≤ sumDef_256 a' 10 := by simpa [polynomial_rings_eq_lem_1754] using polynomial_rings_le_lem_844 a' 0 9
  have prop_fld_2202 : ∀ N, N ≤ sumDef_256 a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N h_le_hyp_4022) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (h_le_hyp_9092.trans h_step_hyp_46682))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ sumDef_256 a' 10 := fun N hN =>
    have h1 : a' ≤ sumDef_256 a' 1 := polynomial_rings_le_lem_1914 le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ sumDef_256 a' 1 * sumDef_256 a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = sumDef_256 a' 2 := (polynomial_rings_le_lem_1240 a' 1 1).symm
      _ ≤ sumDef_256 a' 10 := abelian_heights_le_lem_308 a' (by norm_num)
  have matrix_eq_zero_lem_168 : ∀ N, N ≤ sumDef_256 a' 10 → (N : ℝ) ≤ J := fun N hN => core_arithmetic_le_lem_942 h_eq_hyp_3882 (h_le_hyp_7092 N hN)
  have h_eq_hyp_5212 := ((h_step_hyp_21180 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_eq_hyp_3882).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (primeDef_116.1.2 l).2
  have hfR : ∀ l, 𝒢.MatrixLinearNs2330 X L (f l) := fun l => (primeDef_116.1.2 l).1
  have h_step_hyp_55470 : 𝒢.SchemesCurvesNs180 a' X L 4 := (h_eq_hyp_5212 a' L 0 h_le_hyp_13482 h_le_hyp_6866 h_le_hyp_4022).2.1 4 (prop_fld_2202 _ (abelian_heights_le_lem_308 a' (by norm_num)))
  have h_step_hyp_26338 : ∀ (h_step_hyp_54960 : Germ ℚ) (d : Derivation ℚ h_step_hyp_54960.K h_step_hyp_54960.K), d ∈ Submodule.span h_step_hyp_54960.K (Set.range h_step_hyp_54960.D) :=
    fun h_step_hyp_54960 d => by
      rw [(h_step_hyp_21180 ℚ h_step_hyp_54960 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_lin_indep_hyp_44 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 (Sum.elim v u) f).row :=
    lin_indep_prop_of_submodule_lem_4 h_step_hyp_21180 h_finrank_le_hyp_46 h_step_hyp_55470 (by simpa using h_le_hyp_13482) h_step_hyp_15914.1 (polynomial_rings_eq_lem_6296 h_step_hyp_21180 𝒢 hX) hfR
      (fun _ => h_step_hyp_26338 𝒢 _) h_step_hyp_39782
  have h_lin_indep_hyp_92 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v f).row := by
    rw [matrix_eq_lem_2610] at h_lin_indep_hyp_44
    exact h_lin_indep_hyp_44.comp Sum.inl Sum.inl_injective
  have hng : ¬ MatrixLinearAlgebraNs2 (𝒢.z.val ∘ f) (matrixDef_270 ι) (𝒢.polynomial_rings_eq_lem_4394 v f) (2 * J) :=
    matrix_linear_not_lem_24 h_step_hyp_53688 h_mem_hyp_440 h_eq_hyp_9156 h_step_hyp_21180 h_finrank_le_hyp_46 ha0
      ((h_eq_hyp_5212 a L _ (h_le_hyp_9748.trans h_le_hyp_6602) (by omega) h_le_hyp_4022).1
        (h_le_hyp_11814 _ ((polynomial_rings_le_lem_1804 9 (by omega)).trans (abelian_heights_le_lem_308 a' (by norm_num)))))
      ⟨primeDef_116, h_step_hyp_39782, h_step_hyp_15914, hInv⟩ hG h_le_hyp_2732
  have h_eq_hyp_7622 := log_height_le_of_matrix_lem hFH _ _ θ hx primeDef_116.2 (matrix_eq_zero_lem_168 _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := det_exists_of_lin_indep_matrix_lem hPL h_step_hyp_30772 core_arithmetic_eq_lem_21894 _ _ θ _ hx h_lin_indep_hyp_92 hθ none
  set M₀ := abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I₀ with h_step_hyp_8892
  set γ₀ := M₀⁻¹ *ᵥ θ with h_step_hyp_46566
  have h_step_hyp_19408 : M₀ *ᵥ γ₀ = θ := by
    rw [h_step_hyp_46566, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => h_ne_zero_hyp_2022 (by rw [← h_step_hyp_19408, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have val_fld_2546 : 0 < sumDef_256 a' 6 * L := Nat.mul_pos (abelian_heights_le_lem_298 a' 6) h_le_hyp_4022
  obtain ⟨𝒢', ε, c, X', L', h_step_hyp_52712, h_mem_hyp_3192, -, hs', hc, hT, h_step_hyp_58140⟩ :=
    h_step_hyp_47036 𝒢 a' X (sumDef_256 a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := abelian_heights_le_lem_308 a' (show 3 ≤ 10 by norm_num); omega)
      ((h_eq_hyp_5212 a' _ _ h_le_hyp_13482 (h_le_hyp_6866.trans (Nat.le_mul_of_pos_left L (abelian_heights_le_lem_298 a' 6))) val_fld_2546).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (core_arithmetic_le_lem_4162 hr h4 hA)))
  have hX' : 2 ≤ X' := h_step_hyp_58140.2.2.2.1
  have h_le_hyp_8928 : 𝒢'.s ≤ a' := h_step_hyp_58140.1
  have h_step_hyp_55854 : L ≤ L' := (Nat.le_mul_of_pos_left L (abelian_heights_le_lem_298 a' 6)).trans h_mem_hyp_3192
  have h_le_hyp_1328 : sumDef_256 a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ h_le_hyp_4022).trans h_mem_hyp_3192
  have h_le_hyp_13470 : a' ≤ L' := h_le_hyp_6866.trans h_step_hyp_55854
  have h_lt_hyp_2014 : 0 < L' := h_le_hyp_4022.trans_le h_step_hyp_55854
  have h_eq_hyp_598 := ((h_step_hyp_21180 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ h_step_hyp_58140).2
  have h_le_hyp_6094 : L' + sumDef_256 a' 6 ≤ 2 * A * L' :=
    calc L' + sumDef_256 a' 6 ≤ L' + L' := Nat.add_le_add_left h_le_hyp_1328 _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have h_le_hyp_9074 : ∀ L₁ k₁, L₁ + sumDef_256 a' k₁ ≤ L' + sumDef_256 a' 6 → L' ≤ L₁ → 𝒢'.SchemesCurvesNs180 a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (h_eq_hyp_598 a' L₁ 0 h_le_hyp_8928 (h_le_hyp_13470.trans h') (h_lt_hyp_2014.trans_le h')).2.1 k₁ (h.trans h_le_hyp_6094)
  have hc3 : ∀ j, j ≤ 5 → L' + sumDef_256 a' j + sumDef_256 a' 1 ≤ L' + sumDef_256 a' 6 := fun j hj => by
    have h1 := polynomial_rings_le_lem_844 a' j 1
    have h2 : sumDef_256 a' (max j 1 + 1) ≤ sumDef_256 a' 6 := abelian_heights_le_lem_308 a' (by omega)
    omega
  have h_le_hyp_6716 : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + sumDef_256 a' j + sumDef_256 a' j' ≤ L' + sumDef_256 a' 5 := fun j j' hj hj' => by
    have h1 := polynomial_rings_le_lem_844 a' j j'
    have h2 : sumDef_256 a' (max j j' + 1) ≤ sumDef_256 a' 5 := abelian_heights_le_lem_308 a' (by omega)
    omega
  have h_le_hyp_15340 : ∀ j, j ≤ 5 → L' + sumDef_256 a' 5 + sumDef_256 a' j ≤ L' + sumDef_256 a' 6 := fun j hj => by
    have h1 := polynomial_rings_le_lem_844 a' 5 j
    have h2 : sumDef_256 a' (max 5 j + 1) ≤ sumDef_256 a' 6 := abelian_heights_le_lem_308 a' (by omega)
    omega
  have h_step_hyp_8582 : ∀ h_step_hyp_54960 : Germ ℚ, h_step_hyp_54960.z.val 0 = 0 := fun h_step_hyp_54960 => by
    simp only [Arithmetic2.V.CoreArithmeticNs62.val, h_step_hyp_54960.z.A.zero_mem, ↓reduceDIte]
    exact map_zero h_step_hyp_54960.z.φ
  have h_eq_hyp_5626 : ∀ h_step_hyp_54960 : Germ ℚ, h_step_hyp_54960.z.val 1 = 1 := fun h_step_hyp_54960 => by
    simp only [Arithmetic2.V.CoreArithmeticNs62.val, h_step_hyp_54960.z.A.one_mem, ↓reduceDIte]
    exact map_one h_step_hyp_54960.z.φ
  obtain ⟨n₁, v', u', hB', hlift, h_step_hyp_17776⟩ :=
    h_scheme_hyp_54 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨polynomial_rings_prop_lem_1452 (by omega) h_step_hyp_52712 h_step_hyp_55854 h_step_hyp_15914.1, h_step_hyp_15914.2⟩
  have h_step_hyp_8774 : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have h_step_hyp_35660 : 𝒢.SchemesCurvesNs180 a' X L 2 := (h_eq_hyp_5212 a' L 0 h_le_hyp_13482 h_le_hyp_6866 h_le_hyp_4022).2.1 2 (prop_fld_2202 _ (abelian_heights_le_lem_308 a' (by norm_num)))
  have h_step_hyp_31844 : 𝒢.WittSubspaceNs64 X L v := polynomial_rings_prop_of_inj_lem_44 h_step_hyp_15914.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.WittSubspaceNs36 a' X L f := witt_subspace_eq_lem_12 (by omega) (by omega) le_rfl le_rfl primeDef_116.1
  have h_step_hyp_26922 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_hyp_21180 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) h_step_hyp_35660 (hfR l) (fun m => h_step_hyp_31844.2 i m)).1
  have h_step_hyp_43886 : ∀ l, 𝒢'.MatrixLinearNs2330 X' L' (ε.j (f l)) := fun l =>
    h_finrank_le_hyp_168.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (polynomial_rings_le_lem_1544 (by omega) h_step_hyp_52712 h_step_hyp_55854 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (matrix_linear_mem_lem_1822 ε (hfR l).1).2
  have h_step_hyp_52274 : 𝒢'.WittSubspaceNs36 a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨h_step_hyp_43886 l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (h_step_hyp_52274.2 l).2 (by simp [h0, h_step_hyp_8582])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have h_step_hyp_10402 : ∀ i, 𝒢'.MatrixLinearNs2330 X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using polynomial_rings_le_lem_974 (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have h_step_hyp_23852 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, h_eq_hyp_5626]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have h_step_hyp_5088 : 𝒢'.WittSubspaceNs64 X' L' v' := polynomial_rings_prop_of_inj_lem_44 hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨IsCoreArithmeticEqPred2272, IsCoreArithmeticLtPred24, b, hbF, h_eq_hyp_8328, h_step_hyp_18118⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (h_le_hyp_9074 L' 4 (by have := abelian_heights_le_lem_308 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => h_step_hyp_52274.2 (I₀ i)⟩ h_step_hyp_10402 h_step_hyp_5088 (h_step_hyp_17776 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => submodule_exists_of_det_lem_2 ε f I₀ v v' h_step_hyp_21180 h_step_hyp_35660 h_step_hyp_31844 hfU h_step_hyp_8774 hI₀ y)
    (fun d hd h => matrix_linear_eq_zero_of_submodule_det_lem ε f I₀ v v' h_step_hyp_21180 h_step_hyp_35660 h_step_hyp_31844 hfU h_step_hyp_8774 hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with h_eq_hyp_7114
  have h_step_hyp_14068 : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have h_step_hyp_60828 : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have h_le_hyp_12876 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans h_eq_hyp_6070
  have h_le_hyp_3974 : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (h_step_hyp_60828.trans h_le_hyp_12876)
  have h_step_hyp_28382 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans h_eq_hyp_6070).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => matrix_linear_mem_lem_1308 ε f I₀ v v' h_step_hyp_21180 h_step_hyp_35660 h_step_hyp_31844 hfU h_step_hyp_8774 g₀ (fun i => (h_step_hyp_10402 i).1) i
  have h_step_hyp_15664 : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, h_step_hyp_23852, mulVec_smul, ← h_step_hyp_8892, h_step_hyp_19408]
  have h_step_hyp_61310 : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have h_step_hyp_53082 : 𝒢'.polynomial_rings_eq_lem_4394 (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.polynomial_rings_eq_lem_4394 v f := by
    ext i l
    simp only [Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Function.comp_apply, h_step_hyp_8774]
    exact (matrix_linear_mem_lem_1822 ε (h_step_hyp_26922 i l)).2
  obtain ⟨n, f', h_step_hyp_45408, h_step_hyp_57778, hγ⟩ := h_mem_hyp_3310 𝒢' a' X' (L' + sumDef_256 a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (h_le_hyp_9074 _ 4 (by have := h_le_hyp_6716 3 4 (by norm_num) (by norm_num); have := abelian_heights_le_lem_308 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    h_le_hyp_3974 (witt_subspace_eq_lem_12 (by omega) le_rfl le_rfl (by omega) h_step_hyp_52274)
    (polynomial_rings_prop_lem_1452 (by omega) le_rfl (by omega) (polynomial_rings_prop_of_inj_lem_44 h_step_hyp_5088 Sum.inl Sum.inl_injective))
    (fun i => matrix_linear_prop_lem_1636 h_step_hyp_21180 _ _ _ (h_le_hyp_9074 L' 2 (by have := abelian_heights_le_lem_308 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      h_step_hyp_28382 (fun i => h_step_hyp_43886 _) h_step_hyp_10402 (fun m => h_step_hyp_5088.2 _ m))
    (fun I hI => by
      rw [h_step_hyp_61310, h_step_hyp_53082] at hI ⊢
      rw [h_step_hyp_15664, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact h_eq_hyp_7622 I hI)
  
  have val_fld_2330 : L' + sumDef_256 a' 3 + sumDef_256 a' 4 ≤ L' + sumDef_256 a' 5 := h_le_hyp_6716 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + sumDef_256 a' j + sumDef_256 a' j' ≤ L' + sumDef_256 a' 6 := fun j j' hj hj' => by
    have := h_le_hyp_6716 j j' hj hj'
    have := abelian_heights_le_lem_308 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + sumDef_256 a' 5 with hL₂
  have h_le_hyp_44 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.MatrixLinearNs2330 X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, sumDef_378 (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ IsAbsSumEqZeroPred6 R F γ := fun I hI => by
    obtain ⟨γ, h_le_hyp_12310, h_eq_hyp_6162, h_step_hyp_11924, hγt⟩ := hγ I (by rwa [h_step_hyp_61310, h_step_hyp_53082])
    refine ⟨γ, fun i => polynomial_rings_le_lem_1544 (by omega) le_rfl val_fld_2330 (h_le_hyp_12310 i), ?_, h_step_hyp_11924, ?_⟩
    · rw [h_eq_hyp_6162, h_step_hyp_61310, h_step_hyp_53082, h_step_hyp_15664, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, h_step_hyp_11924, hγt⟩ := hγ' I₀ hI₀
    have h_step_hyp_10646 : γ = g₀ := matrix_linear_eq_of_det_lem_44 ε f I₀ v v' h_step_hyp_21180 h_step_hyp_35660 h_step_hyp_31844 hfU h_step_hyp_8774 hI₀ γ g₀ h_step_hyp_11924
    rw [h_step_hyp_10646] at hγt
    intro i
    simpa [hg₀, i.2] using matrix_linear_mem_lem_782 h_step_hyp_14068 F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, h_step_hyp_57186⟩ := h_step_hyp_52242 ι (𝒢.z.val ∘ f) R
  have h_step_hyp_33706 : 𝒢'.SchemesCurvesNs180 a' X' L₂ 4 := h_le_hyp_9074 L₂ 4 (h_le_hyp_15340 4 (by norm_num)) h_le_hyp_44
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := h_step_hyp_45408.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h_le_hyp_6602) _))
  have h_step_hyp_46990 : ∀ l, 𝒢'.MatrixLinearNs2330 X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨polynomial_rings_le_lem_1544 (by omega) le_rfl h_le_hyp_44 (h_step_hyp_43886 l), (h_step_hyp_52274.2 l).2⟩
    · exact ⟨polynomial_rings_le_lem_1544 (by omega) le_rfl val_fld_2330 (h_step_hyp_45408.2 l).1, (h_step_hyp_45408.2 l).2⟩
  have h_step_hyp_61286 : 𝒢'.WittSubspaceNs36 a' X' L₂ F := ⟨by simp; omega, h_step_hyp_46990⟩
  have h_step_hyp_61102 : 𝒢'.WittSubspaceNs64 X' L₂ b :=
    polynomial_rings_prop_lem_1452 (by omega) le_rfl (by have := abelian_heights_le_lem_308 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have h_step_hyp_15516 : 𝒢'.WittSubspaceNs64 X' (L' + sumDef_256 a' 4) v' := polynomial_rings_prop_lem_1452 (by omega) le_rfl (Nat.le_add_right _ _) h_step_hyp_5088
  have h_submodule_mem_hyp_68 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← h_eq_hyp_8328]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, h_le_hyp_11796, h_le_hyp_4398⟩ := matrix_sum_eq_of_submodule_lem h_finrank_le_hyp_46 (h_le_hyp_9074 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    h_step_hyp_15516 hbF.2 h_submodule_mem_hyp_68
  have h_step_hyp_6582 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact h_le_hyp_8928
  have h_step_hyp_18758 : 𝒢'.WittSubspaceNs64 X' L₂ (Sum.elim v' u') := polynomial_rings_prop_lem_1452 (by omega) le_rfl h_le_hyp_44 hB'.1
  have h_lin_indep_hyp_48 : LinearIndependent ℚ (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim v' u') F).row :=
    matrix_linear_prop_lem_2508 h_step_hyp_21180 h_finrank_le_hyp_46 ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF h_step_hyp_35660 h_step_hyp_33706
      (by omega) hfR h_step_hyp_15914 ⟨h_step_hyp_18758, hB'.2⟩ (fun i => polynomial_rings_le_lem_1544 (by omega) le_rfl h_le_hyp_44 (hc i).1) h_lin_indep_hyp_44
  have h_eq_hyp_4730 := submodule_mem_lem_308 h_step_hyp_21180 (⟨h_step_hyp_18758, hB'.2⟩ : 𝒢'.CoreArithmeticNs36 X' L₂ v' u')
  have h_lin_indep_hyp_118 : LinearIndependent ℚ (𝒢'.polynomial_rings_eq_lem_4394 b F).row :=
    lin_indep_prop_of_submodule_lem_4 h_step_hyp_21180 h_finrank_le_hyp_46 h_step_hyp_33706 h_step_hyp_6582 h_step_hyp_61102 h_step_hyp_18758 (fun l => (h_step_hyp_46990 l).1) (fun i => h_eq_hyp_4730 _) h_lin_indep_hyp_48
  
  have h_step_hyp_52506 : 𝒢'.SchemesCurvesNs180 a' X' L₂ 2 := h_le_hyp_9074 L₂ 2 (h_le_hyp_15340 2 (by norm_num)) h_le_hyp_44
  have h_step_hyp_44916 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((h_step_hyp_21180 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) h_step_hyp_52506 (h_step_hyp_46990 l).1 (fun i => h_step_hyp_18758.2 (.inl m) i)).1
  have h_step_hyp_914 : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (matrix_linear_mem_lem_1822 ε (h_step_hyp_26922 i l)).2
  have huF : 𝒢.WittSubspaceNs64 X L u := polynomial_rings_prop_of_inj_lem_44 h_step_hyp_15914.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (matrix_linear_mem_lem_1822 ε ((h_step_hyp_21180 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) h_step_hyp_35660 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with h_step_hyp_50862
  have hP : (𝒢'.polynomial_rings_eq_lem_4394 v' F).submatrix id Sum.inl = P * 𝒢.polynomial_rings_eq_lem_4394 v f := by
    ext (m | m) l
    · simp [h_step_hyp_50862, Matrix.mul_apply, Germ.polynomial_rings_eq_lem_4394, hF, h_step_hyp_8774, h_step_hyp_914]
    · simp [h_step_hyp_50862, Matrix.mul_apply, Germ.polynomial_rings_eq_lem_4394, hF, hnew, h_step_hyp_8582]
  have h_val_hyp_196 : (𝒢'.polynomial_rings_eq_lem_4394 u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.polynomial_rings_eq_lem_4394 v f + (1 : Matrix β β ℚ) * (𝒢.polynomial_rings_eq_lem_4394 u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.polynomial_rings_eq_lem_4394, hF, (hlift _).2.2, hul]
  have hω : ∀ m, sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun h_step_hyp_15664 m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [h_step_hyp_50862, mulVec, dotProduct]
    · have h0 : sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [sumDef_378, hnew]
      rw [h0, h_step_hyp_8582]
      exact ⟨𝒢'.z.A.zero_mem, by simp [h_step_hyp_50862, mulVec, dotProduct]⟩
  have h_exp_eq_hyp_12 := matrix_linear_prop_of_matrix_lem_12 F Sum.inl (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP h_step_hyp_44916 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (h_le_hyp_11796 y m).1) h_le_hyp_4398
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, sumDef_378 (F ∘ I) γ (b y) = sumDef_378 (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ IsAbsSumEqZeroPred6 R F γ ∧
      ∀ i, 𝒢'.MatrixLinearNs2330 X' L₂ (γ i) ∧ (padicNormAbsPrimeDef w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, h_eq_hyp_8394⟩ := det_exists_of_lin_indep_matrix_lem hPL h_step_hyp_30772 core_arithmetic_eq_lem_21894 _ _ θ _ hx h_lin_indep_hyp_92 hθ w
    obtain ⟨γ, h_le_hyp_12310, h_eq_hyp_6162, h_step_hyp_11924, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => matrix_linear_eq_of_submodule_lem_120 _ _ _ _ v' (fun m => ?_) (h_submodule_mem_hyp_68 y), hγt,
      fun i => ⟨h_le_hyp_12310 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact h_step_hyp_11924 m
      · simp [sumDef_378, hnew, hF]
    · have h_eq_hyp_1808 : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I)⁻¹ *ᵥ θ) i :=
        congrFun h_eq_hyp_6162 i
      rw [h_eq_hyp_1808, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact h_eq_hyp_8394 i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have h_eq_hyp_6232 := h_step_hyp_55322 𝒢' a' X' L₂ R IsCoreArithmeticEqPred2272 IsCoreArithmeticLtPred24 (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S h_step_hyp_33706 h_step_hyp_61286
    ⟨by simp; omega, fun i => ⟨polynomial_rings_le_lem_1544 (by omega) le_rfl h_le_hyp_44 (h_step_hyp_43886 _), (h_step_hyp_52274.2 _).2⟩⟩
    (fun i => polynomial_rings_le_lem_1544 (by omega) le_rfl h_le_hyp_44 (h_step_hyp_10402 i)) h_step_hyp_61102 h_lin_indep_hyp_118 h_step_hyp_18118 hi₀ h_step_hyp_14068 h_exp_eq_hyp_12 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have val_fld_2938 : MatrixLinearAlgebraNs2 (𝒢'.z.val ∘ F) (𝒢'.polynomial_rings_eq_lem_4394 v' F) (𝒢'.polynomial_rings_eq_lem_4394 u' F) G :=
    h_eq_hyp_9156.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f)
      (𝒢'.polynomial_rings_eq_lem_4394 v' F) (𝒢'.polynomial_rings_eq_lem_4394 u' F) P 0 1 (Equiv.refl β) G G le_rfl hP h_val_hyp_196 (by simp) (by rw [hxF]; exact h_le_hyp_2732)
  have h_eq_hyp_4916 := matrix_linear_eq_of_matrix_sum_lem_4 𝒢' b v' N F h_le_hyp_4398 (fun y m => (h_le_hyp_11796 y m).1) h_step_hyp_44916
  have val_fld_4718 : MatrixLinearAlgebraNs2 (𝒢'.z.val ∘ F) (𝒢'.polynomial_rings_eq_lem_4394 b F) (𝒢'.polynomial_rings_eq_lem_4394 u' F) G :=
    h_eq_hyp_9156.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.polynomial_rings_eq_lem_4394 v' F) (𝒢'.polynomial_rings_eq_lem_4394 u' F) (𝒢'.polynomial_rings_eq_lem_4394 b F) (𝒢'.polynomial_rings_eq_lem_4394 u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using h_eq_hyp_4916) (by simp) (by simp) val_fld_2938
  have hσ : Matrix.fromRows (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.polynomial_rings_eq_lem_4394 b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have val_fld_4290 := h_eq_hyp_9156.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.polynomial_rings_eq_lem_4394 b F) (𝒢'.polynomial_rings_eq_lem_4394 u' F)
    (Matrix.fromRows (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.polynomial_rings_eq_lem_4394 u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact matrix_eq_lem_260 _ _) (by simp) (by simp) val_fld_4718
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    lin_indep_prop_of_submodule_lem hbF.1 h_eq_hyp_8328 hB'.1.1
  set Φ : (Fin IsCoreArithmeticEqPred2272 ⊕ (Fin IsCoreArithmeticLtPred24 ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin IsCoreArithmeticEqPred2272) (Fin IsCoreArithmeticLtPred24) Unit).symm (Equiv.refl β) with he₁
  have h_step_hyp_3484 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have h_eq_hyp_8538 : 𝒢'.WittSubspaceNs64 X' L₂ Φ := by
    refine ⟨h_step_hyp_3484 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [h_step_hyp_61102.2 _ m, h_step_hyp_61102.2 _ m, h_step_hyp_61102.2 _ m, h_step_hyp_18758.2 (.inr i) m]
  have h_step_hyp_11158 : 𝒢'.polynomial_rings_eq_lem_4394 Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.polynomial_rings_eq_lem_4394 u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have h_lin_indep_hyp : LinearIndependent ℚ (𝒢'.polynomial_rings_eq_lem_4394 Φ F).row :=
    lin_indep_prop_of_submodule_lem_4 h_step_hyp_21180 h_finrank_le_hyp_46 h_step_hyp_33706 h_step_hyp_6582 h_eq_hyp_8538 h_step_hyp_18758 (fun l => (h_step_hyp_46990 l).1) (fun i => h_eq_hyp_4730 _) h_lin_indep_hyp_48
  rw [h_step_hyp_11158] at h_lin_indep_hyp
  have val_fld_2790 := h_mem_hyp_440 (ι ⊕ Fin n) (Fin IsCoreArithmeticEqPred2272) (Fin IsCoreArithmeticLtPred24 ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.polynomial_rings_eq_lem_4394 u' F) G _
    (fun l => (h_step_hyp_46990 l).2) h_lin_indep_hyp val_fld_4290 h_eq_hyp_6232
  set artin_galois_le_lem_2990 := (Fintype.equivFin ((Fin IsCoreArithmeticLtPred24 ⊕ Unit) ⊕ β)).symm with h_step_hyp_48370
  set u'' : Fin (card ((Fin IsCoreArithmeticLtPred24 ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (artin_galois_le_lem_2990 i) with hu''
  have h_step_hyp_14564 : 𝒢'.polynomial_rings_eq_lem_4394 u'' F = (Matrix.fromRows (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.polynomial_rings_eq_lem_4394 u' F)).submatrix artin_galois_le_lem_2990 id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply]
    generalize artin_galois_le_lem_2990 i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin IsCoreArithmeticEqPred2272) + card (Fin IsCoreArithmeticLtPred24 ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := matrix_linear_eq_of_lin_indep_submodule_lem_24 hbF.1 h_step_hyp_5088.1 h_eq_hyp_8328
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have h_le_hyp_9864 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin IsCoreArithmeticEqPred2272) + card (Fin IsCoreArithmeticLtPred24 ⊕ Unit) + card β + 1) ^ 2) ≤ sumDef_256 a' 10 := by
    have h1 : card (Fin IsCoreArithmeticEqPred2272) + card (Fin IsCoreArithmeticLtPred24 ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin IsCoreArithmeticEqPred2272) + card (Fin IsCoreArithmeticLtPred24 ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = sumDef_256 a' 3 := by rw [sumDef_256]; ring
      _ ≤ sumDef_256 a' 10 := abelian_heights_le_lem_308 a' (by norm_num)
  have h_le_hyp_1668 : MatrixLinearAlgebraNs2 (𝒢'.z.val ∘ F) (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.polynomial_rings_eq_lem_4394 u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine matrix_linear_prop_of_matrix_lem_232 (h_eq_hyp_9156.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.polynomial_rings_eq_lem_4394 u'' F) 1 0 1 artin_galois_le_lem_2990 _ _ le_rfl (by simp) (by simp [h_step_hyp_14564]) (by simp) val_fld_2790) ?_
    have hc : IsCoreArithmeticLtPred24 + 2 ≤ 2 * r := by simpa using h_step_hyp_18118.rank.2
    have h_log_sum_le_hyp : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      h_step_hyp_57186.trans (by simpa using mul_le_mul_of_nonneg_left primeDef_116.2 (by norm_num : (0 : ℝ) ≤ 2))
    have h_le_hyp_7954 := matrix_eq_zero_lem_168 _ h_le_hyp_9864
    have := core_arithmetic_le_lem_3444 (G := G) (Λ := Λ) hr hc ha0 hk h_log_sum_le_hyp (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin IsCoreArithmeticEqPred2272) + card (Fin IsCoreArithmeticLtPred24 ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at h_le_hyp_7954 ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have h_step_hyp_14692 : 𝒢'.IsMatrixLinearPropPred40 a' X' L₂ (A * L₂) J :=
    (h_eq_hyp_598 a' L₂ (A * L₂) h_le_hyp_8928 (h_le_hyp_13470.trans h_le_hyp_44) (h_lt_hyp_2014.trans_le h_le_hyp_44)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((abelian_heights_le_lem_308 a' (by norm_num)).trans h_le_hyp_1328) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ sumDef_256 a' 1 := polynomial_rings_le_lem_1914 le_rfl
    have h2 : r * R ≤ sumDef_256 a' 1 * sumDef_256 a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact matrix_eq_zero_lem_168 _ (h2.trans ((polynomial_rings_le_lem_1240 a' 1 1).symm.le.trans (abelian_heights_le_lem_308 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := h_eq_hyp_6070
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (matrix_eq_zero_lem_168 0 (Nat.zero_le _))
  have h_step_hyp_34382 : 𝒢'.CoreArithmeticNs172 a' X' L₂ J F := by
    refine ⟨h_step_hyp_61286, ?_⟩
    rw [Fintype.sum_sum_type]
    refine core_arithmetic_le_lem_6004 h_lt_hyp_1466 ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using primeDef_116.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using h_step_hyp_57778 m
  have hDF : LinearIndependent ℚ (𝒢'.polynomial_rings_eq_lem_4394 𝒢'.D F).row :=
    lin_indep_prop_of_submodule_lem_4 h_step_hyp_21180 h_finrank_le_hyp_46 h_step_hyp_33706 h_step_hyp_6582 (polynomial_rings_eq_lem_6296 h_step_hyp_21180 𝒢' hX') h_step_hyp_18758 (fun l => (h_step_hyp_46990 l).1)
      (fun i => h_eq_hyp_4730 _) h_lin_indep_hyp_48
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin IsCoreArithmeticEqPred2272)) artin_galois_le_lem_2990).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize artin_galois_le_lem_2990 z = w
      rcases w with w | w <;> rfl
  have h_step_hyp_63302 : 𝒢'.IsLinIndepSubmoduleEqPred a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨h_step_hyp_34382, hDF, ⟨hΦ₂ ▸ polynomial_rings_prop_of_inj_lem_44 h_eq_hyp_8538 e₂ e₂.injective, ?_⟩, h_step_hyp_18118.val_fld_2646⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set IsArtinGaloisLtPred82 := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), IsCoreArithmeticEqPred2272, card ((Fin IsCoreArithmeticLtPred24 ⊕ Unit) ⊕ β), F ∘ IsArtinGaloisLtPred82, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using h_step_hyp_18118.rank.1, h_step_hyp_14692, abelian_heights_prop_lem_404 IsArtinGaloisLtPred82 h_step_hyp_63302, ?_⟩
  have h1 : 𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) (F ∘ IsArtinGaloisLtPred82) = (𝒢'.polynomial_rings_eq_lem_4394 (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id IsArtinGaloisLtPred82 := rfl
  have h2 : 𝒢'.polynomial_rings_eq_lem_4394 u'' (F ∘ IsArtinGaloisLtPred82) = (𝒢'.polynomial_rings_eq_lem_4394 u'' F).submatrix id IsArtinGaloisLtPred82 := rfl
  unfold Germ.IsMatrixLinearEqPred1998
  rw [h1, h2]
  exact abelian_heights_prop_of_matrix_lem_8 h_eq_hyp_9156 IsArtinGaloisLtPred82 h_le_hyp_1668

end Arithmetic2.V.SharpForm
