module
public import Proofs.Matrix.MatrixLogCardLe
public import Proofs.Derivation.DerivationMatrixDet7
public import Proofs.Derivation.DerivationMvpolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 AuxNs2026 DerivationMvpolyNs44
open Fintype (card)

theorem aux_sym_6997 : AuxNs2026 := by
  intro hPL h_step_27164 aux_sym_9408 h_step_52494 h_step_5078 hFH h_step_46242 h_step_18731 h_step_14446 h_step_54773 h_step_41562 h_step_47514 hDF h_step_51543 hCB h_step_48981 h_step_43054 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka aux_sym_10764 hA h_step_21980 h_step_45874 hG h_step_10104 hΛ h_step_41842
  obtain ⟨aux_sym_4697, h_step_35131, h_step_14032, hInv⟩ := h_step_45874
  obtain ⟨θ, h_step_54337, hθ⟩ := h_step_41842
  have hX : 2 ≤ X := h_step_21980.2.2.2.1
  have h_step_48612 : 𝒢.s ≤ a' := h_step_21980.1
  have h_step_24691 : a' ≤ L := h_step_21980.2.1
  have h_step_14704 : 0 < L := h_step_21980.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) h_step_54337
    · exact h
  have h_step_34743 : 𝒢.s ≤ card ι := by simpa using h_step_35131.fintype_card_le_finrank
  have h_step_23635 : card ι ≤ a := aux_sym_4697.1.1
  have hrs : r + card β = 𝒢.s := by simpa using h_step_14032.2
  have hra : r ≤ a := by omega
  have h_step_46294 := (aux_le_lem_6958 hra hka).trans aux_sym_10764
  obtain ⟨h4, h_step_30231, h_step_34892⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at h_step_46294 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at h_step_46294 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (aux_le_lem_9288 a' 10).trans hA
  have h_step_41257 : aux_sym_4185 a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have h_step_25428 : ∀ N, N ≤ aux_sym_4185 a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans h_step_41257).trans (Nat.le_mul_of_pos_right _ h_step_14704)
  have h_step_42440 : ∀ N, N ≤ aux_sym_4185 a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans h_step_41257)
  have h_step_32434 : 1 + aux_sym_4185 a' 9 ≤ aux_sym_4185 a' 10 := by simpa [aux_eq_lem_4160] using aux_le_lem_4532 a' 0 9
  have aux_sym_10160 : ∀ N, N ≤ aux_sym_4185 a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N h_step_14704) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (h_step_32434.trans h_step_41257))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ aux_sym_4185 a' 10 := fun N hN =>
    have h1 : a' ≤ aux_sym_4185 a' 1 := aux_le_lem_10469 le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ aux_sym_4185 a' 1 * aux_sym_4185 a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = aux_sym_4185 a' 2 := (aux_eq_lem_10379 a' 1 1).symm
      _ ≤ aux_sym_4185 a' 10 := aux_le_lem_2441 a' (by norm_num)
  have aux_sym_5952 : ∀ N, N ≤ aux_sym_4185 a' 10 → (N : ℝ) ≤ J := fun N hN => aux_le_lem_1318 h_step_21980 (h_step_25428 N hN)
  have h_step_30186 := ((h_step_18731 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_step_21980).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (aux_sym_4697.1.2 l).2
  have hfR : ∀ l, 𝒢.aux_sym_8954 X L (f l) := fun l => (aux_sym_4697.1.2 l).1
  have h_step_49115 : 𝒢.AuxNs1374 a' X L 4 := (h_step_30186 a' L 0 h_step_48612 h_step_24691 h_step_14704).2.1 4 (aux_sym_10160 _ (aux_le_lem_2441 a' (by norm_num)))
  have h_step_23283 : ∀ (h_step_48657 : Germ ℚ) (d : Derivation ℚ h_step_48657.K h_step_48657.K), d ∈ Submodule.span h_step_48657.K (Set.range h_step_48657.D) :=
    fun h_step_48657 d => by
      rw [(h_step_18731 ℚ h_step_48657 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_13791 : LinearIndependent ℚ (𝒢.aux_sym_6674 (Sum.elim v u) f).row :=
    lin_indep_lem_43 h_step_18731 h_step_14446 h_step_49115 (by simpa using h_step_48612) h_step_14032.1 (aux_lem_28120 h_step_18731 𝒢 hX) hfR
      (fun _ => h_step_23283 𝒢 _) h_step_35131
  have h_step_32887 : LinearIndependent ℚ (𝒢.aux_sym_6674 v f).row := by
    rw [matrix_eq_of_derivation_lem_2] at h_step_13791
    exact h_step_13791.comp Sum.inl Sum.inl_injective
  have hng : ¬ AuxNs6593 (𝒢.z.val ∘ f) (matrixDef_95 ι) (𝒢.aux_sym_6674 v f) (2 * J) :=
    of_derivation_lem_226 h_step_47514 h_step_5078 h_step_52494 h_step_18731 h_step_14446 ha0
      ((h_step_30186 a L _ (h_step_34743.trans h_step_23635) (by omega) h_step_14704).1
        (h_step_42440 _ ((aux_le_lem_9842 9 (by omega)).trans (aux_le_lem_2441 a' (by norm_num)))))
      ⟨aux_sym_4697, h_step_35131, h_step_14032, hInv⟩ hG h_step_10104
  have h_step_43670 := le_of_matrix_det_lem_7 hFH _ _ θ hx aux_sym_4697.2 (aux_sym_5952 _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := aux_lem_25445 hPL h_step_27164 aux_sym_9408 _ _ θ _ hx h_step_32887 hθ none
  set M₀ := matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) I₀ with h_step_7816
  set γ₀ := M₀⁻¹ *ᵥ θ with h_step_41139
  have h_step_17175 : M₀ *ᵥ γ₀ = θ := by
    rw [h_step_41139, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => h_step_54337 (by rw [← h_step_17175, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have aux_sym_4302 : 0 < aux_sym_4185 a' 6 * L := Nat.mul_pos (aux_lt_lem_312 a' 6) h_step_14704
  obtain ⟨𝒢', ε, c, X', L', h_step_46668, h_step_41376, -, hs', hc, hT, h_step_51448⟩ :=
    h_step_41562 𝒢 a' X (aux_sym_4185 a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := aux_le_lem_2441 a' (show 3 ≤ 10 by norm_num); omega)
      ((h_step_30186 a' _ _ h_step_48612 (h_step_24691.trans (Nat.le_mul_of_pos_left L (aux_lt_lem_312 a' 6))) aux_sym_4302).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (aux_le_lem_6406 hr h4 hA)))
  have hX' : 2 ≤ X' := h_step_51448.2.2.2.1
  have h_step_31970 : 𝒢'.s ≤ a' := h_step_51448.1
  have h_step_49476 : L ≤ L' := (Nat.le_mul_of_pos_left L (aux_lt_lem_312 a' 6)).trans h_step_41376
  have h_step_4859 : aux_sym_4185 a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ h_step_14704).trans h_step_41376
  have h_step_48566 : a' ≤ L' := h_step_24691.trans h_step_49476
  have h_step_48712 : 0 < L' := h_step_14704.trans_le h_step_49476
  have h_step_3673 := ((h_step_18731 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ h_step_51448).2
  have h_step_21944 : L' + aux_sym_4185 a' 6 ≤ 2 * A * L' :=
    calc L' + aux_sym_4185 a' 6 ≤ L' + L' := Nat.add_le_add_left h_step_4859 _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have h_step_32372 : ∀ L₁ k₁, L₁ + aux_sym_4185 a' k₁ ≤ L' + aux_sym_4185 a' 6 → L' ≤ L₁ → 𝒢'.AuxNs1374 a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (h_step_3673 a' L₁ 0 h_step_31970 (h_step_48566.trans h') (h_step_48712.trans_le h')).2.1 k₁ (h.trans h_step_21944)
  have hc3 : ∀ j, j ≤ 5 → L' + aux_sym_4185 a' j + aux_sym_4185 a' 1 ≤ L' + aux_sym_4185 a' 6 := fun j hj => by
    have h1 := aux_le_lem_4532 a' j 1
    have h2 : aux_sym_4185 a' (max j 1 + 1) ≤ aux_sym_4185 a' 6 := aux_le_lem_2441 a' (by omega)
    omega
  have h_step_24101 : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + aux_sym_4185 a' j + aux_sym_4185 a' j' ≤ L' + aux_sym_4185 a' 5 := fun j j' hj hj' => by
    have h1 := aux_le_lem_4532 a' j j'
    have h2 : aux_sym_4185 a' (max j j' + 1) ≤ aux_sym_4185 a' 5 := aux_le_lem_2441 a' (by omega)
    omega
  have h_step_55731 : ∀ j, j ≤ 5 → L' + aux_sym_4185 a' 5 + aux_sym_4185 a' j ≤ L' + aux_sym_4185 a' 6 := fun j hj => by
    have h1 := aux_le_lem_4532 a' 5 j
    have h2 : aux_sym_4185 a' (max 5 j + 1) ≤ aux_sym_4185 a' 6 := aux_le_lem_2441 a' (by omega)
    omega
  have h_step_7558 : ∀ h_step_48657 : Germ ℚ, h_step_48657.z.val 0 = 0 := fun h_step_48657 => by
    simp only [aux_sym_5167.V.AuxStruct13.val, h_step_48657.z.A.zero_mem, ↓reduceDIte]
    exact map_zero h_step_48657.z.φ
  have h_step_32359 : ∀ h_step_48657 : Germ ℚ, h_step_48657.z.val 1 = 1 := fun h_step_48657 => by
    simp only [aux_sym_5167.V.AuxStruct13.val, h_step_48657.z.A.one_mem, ↓reduceDIte]
    exact map_one h_step_48657.z.φ
  obtain ⟨n₁, v', u', hB', hlift, h_step_15678⟩ :=
    h_step_51543 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨of_derivation_lem_215 (by omega) h_step_46668 h_step_49476 h_step_14032.1, h_step_14032.2⟩
  have h_step_7715 : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have h_step_31465 : 𝒢.AuxNs1374 a' X L 2 := (h_step_30186 a' L 0 h_step_48612 h_step_24691 h_step_14704).2.1 2 (aux_sym_10160 _ (aux_le_lem_2441 a' (by norm_num)))
  have h_step_28090 : 𝒢.aux_sym_311 X L v := aux_lem_24913 h_step_14032.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.AuxNs220 a' X L f := aux_lem_209 (by omega) (by omega) le_rfl le_rfl aux_sym_4697.1
  have h_step_23804 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_18731 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) h_step_31465 (hfR l) (fun m => h_step_28090.2 i m)).1
  have h_step_38773 : ∀ l, 𝒢'.aux_sym_8954 X' L' (ε.j (f l)) := fun l =>
    h_step_54773.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (aux_sym_8761 (by omega) h_step_46668 h_step_49476 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (aux_eq_lem_10722 ε (hfR l).1).2
  have h_step_46269 : 𝒢'.AuxNs220 a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨h_step_38773 l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (h_step_46269.2 l).2 (by simp [h0, h_step_7558])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have h_step_9148 : ∀ i, 𝒢'.aux_sym_8954 X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using aux_lem_16731 (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have h_step_21139 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, h_step_32359]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have h_step_4482 : 𝒢'.aux_sym_311 X' L' v' := aux_lem_24913 hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨aux_sym_8370, aux_sym_3044, b, hbF, h_step_47815, h_step_16018⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (h_step_32372 L' 4 (by have := aux_le_lem_2441 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => h_step_46269.2 (I₀ i)⟩ h_step_9148 h_step_4482 (h_step_15678 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => submodule_eq_of_det_lem_2 ε f I₀ v v' h_step_18731 h_step_31465 h_step_28090 hfU h_step_7715 hI₀ y)
    (fun d hd h => eq_zero_of_derivation_det_lem ε f I₀ v v' h_step_18731 h_step_31465 h_step_28090 hfU h_step_7715 hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with h_step_40938
  have h_step_12408 : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have h_step_53827 : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have h_step_46279 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans h_step_34892
  have h_step_14512 : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (h_step_53827.trans h_step_46279)
  have h_step_25094 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans h_step_34892).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => aux_mem_lem_1323 ε f I₀ v v' h_step_18731 h_step_31465 h_step_28090 hfU h_step_7715 g₀ (fun i => (h_step_9148 i).1) i
  have h_step_13826 : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, h_step_21139, mulVec_smul, ← h_step_7816, h_step_17175]
  have h_step_54247 : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have h_step_46993 : 𝒢'.aux_sym_6674 (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.aux_sym_6674 v f := by
    ext i l
    simp only [Germ.aux_sym_6674, Matrix.of_apply, Function.comp_apply, h_step_7715]
    exact (aux_eq_lem_10722 ε (h_step_23804 i l)).2
  obtain ⟨n, f', h_step_40081, h_step_51138, hγ⟩ := h_step_43054 𝒢' a' X' (L' + aux_sym_4185 a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (h_step_32372 _ 4 (by have := h_step_24101 3 4 (by norm_num) (by norm_num); have := aux_le_lem_2441 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    h_step_14512 (aux_lem_209 (by omega) le_rfl le_rfl (by omega) h_step_46269)
    (of_derivation_lem_215 (by omega) le_rfl (by omega) (aux_lem_24913 h_step_4482 Sum.inl Sum.inl_injective))
    (fun i => of_derivation_card_lem_4 h_step_18731 _ _ _ (h_step_32372 L' 2 (by have := aux_le_lem_2441 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      h_step_25094 (fun i => h_step_38773 _) h_step_9148 (fun m => h_step_4482.2 _ m))
    (fun I hI => by
      rw [h_step_54247, h_step_46993] at hI ⊢
      rw [h_step_13826, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact h_step_43670 I hI)
  
  have aux_sym_3885 : L' + aux_sym_4185 a' 3 + aux_sym_4185 a' 4 ≤ L' + aux_sym_4185 a' 5 := h_step_24101 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + aux_sym_4185 a' j + aux_sym_4185 a' j' ≤ L' + aux_sym_4185 a' 6 := fun j j' hj hj' => by
    have := h_step_24101 j j' hj hj'
    have := aux_le_lem_2441 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + aux_sym_4185 a' 5 with hL₂
  have h_step_217 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.aux_sym_8954 X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, aux_sym_6468 (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ sumDef_173 R F γ := fun I hI => by
    obtain ⟨γ, h_step_44239, h_step_35519, h_step_10513, hγt⟩ := hγ I (by rwa [h_step_54247, h_step_46993])
    refine ⟨γ, fun i => aux_sym_8761 (by omega) le_rfl aux_sym_3885 (h_step_44239 i), ?_, h_step_10513, ?_⟩
    · rw [h_step_35519, h_step_54247, h_step_46993, h_step_13826, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, h_step_10513, hγt⟩ := hγ' I₀ hI₀
    have h_step_9361 : γ = g₀ := eq_of_det_lem_29 ε f I₀ v v' h_step_18731 h_step_31465 h_step_28090 hfU h_step_7715 hI₀ γ g₀ h_step_10513
    rw [h_step_9361] at hγt
    intro i
    simpa [hg₀, i.2] using aux_mem_lem_781 h_step_12408 F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, h_step_50624⟩ := h_step_46242 ι (𝒢.z.val ∘ f) R
  have h_step_29684 : 𝒢'.AuxNs1374 a' X' L₂ 4 := h_step_32372 L₂ 4 (h_step_55731 4 (by norm_num)) h_step_217
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := h_step_40081.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h_step_23635) _))
  have h_step_41516 : ∀ l, 𝒢'.aux_sym_8954 X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨aux_sym_8761 (by omega) le_rfl h_step_217 (h_step_38773 l), (h_step_46269.2 l).2⟩
    · exact ⟨aux_sym_8761 (by omega) le_rfl aux_sym_3885 (h_step_40081.2 l).1, (h_step_40081.2 l).2⟩
  have h_step_54226 : 𝒢'.AuxNs220 a' X' L₂ F := ⟨by simp; omega, h_step_41516⟩
  have h_step_54062 : 𝒢'.aux_sym_311 X' L₂ b :=
    of_derivation_lem_215 (by omega) le_rfl (by have := aux_le_lem_2441 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have h_step_13701 : 𝒢'.aux_sym_311 X' (L' + aux_sym_4185 a' 4) v' := of_derivation_lem_215 (by omega) le_rfl (Nat.le_add_right _ _) h_step_4482
  have h_step_42149 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← h_step_47815]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, h_step_42370, h_step_16038⟩ := sum_lem_97 h_step_14446 (h_step_32372 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    h_step_13701 hbF.2 h_step_42149
  have h_step_5743 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact h_step_31970
  have h_step_16566 : 𝒢'.aux_sym_311 X' L₂ (Sum.elim v' u') := of_derivation_lem_215 (by omega) le_rfl h_step_217 hB'.1
  have h_step_17472 : LinearIndependent ℚ (𝒢'.aux_sym_6674 (Sum.elim v' u') F).row :=
    lin_indep_of_derivation_card_lem h_step_18731 h_step_14446 ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF h_step_31465 h_step_29684
      (by omega) hfR h_step_14032 ⟨h_step_16566, hB'.2⟩ (fun i => aux_sym_8761 (by omega) le_rfl h_step_217 (hc i).1) h_step_13791
  have h_step_27437 := submodule_mem_of_derivation_lem_3 h_step_18731 (⟨h_step_16566, hB'.2⟩ : 𝒢'.AuxNs74 X' L₂ v' u')
  have h_step_44476 : LinearIndependent ℚ (𝒢'.aux_sym_6674 b F).row :=
    lin_indep_lem_43 h_step_18731 h_step_14446 h_step_29684 h_step_5743 h_step_54062 h_step_16566 (fun l => (h_step_41516 l).1) (fun i => h_step_27437 _) h_step_17472
  
  have h_step_46479 : 𝒢'.AuxNs1374 a' X' L₂ 2 := h_step_32372 L₂ 2 (h_step_55731 2 (by norm_num)) h_step_217
  have h_step_39651 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((h_step_18731 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) h_step_46479 (h_step_41516 l).1 (fun i => h_step_16566.2 (.inl m) i)).1
  have h_step_756 : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (aux_eq_lem_10722 ε (h_step_23804 i l)).2
  have huF : 𝒢.aux_sym_311 X L u := aux_lem_24913 h_step_14032.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (aux_eq_lem_10722 ε ((h_step_18731 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) h_step_31465 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with h_step_45036
  have hP : (𝒢'.aux_sym_6674 v' F).submatrix id Sum.inl = P * 𝒢.aux_sym_6674 v f := by
    ext (m | m) l
    · simp [h_step_45036, Matrix.mul_apply, Germ.aux_sym_6674, hF, h_step_7715, h_step_756]
    · simp [h_step_45036, Matrix.mul_apply, Germ.aux_sym_6674, hF, hnew, h_step_7558]
  have h_step_32599 : (𝒢'.aux_sym_6674 u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.aux_sym_6674 v f + (1 : Matrix β β ℚ) * (𝒢.aux_sym_6674 u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.aux_sym_6674, hF, (hlift _).2.2, hul]
  have hω : ∀ m, aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun h_step_13826 m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [h_step_45036, mulVec, dotProduct]
    · have h0 : aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [aux_sym_6468, hnew]
      rw [h0, h_step_7558]
      exact ⟨𝒢'.z.A.zero_mem, by simp [h_step_45036, mulVec, dotProduct]⟩
  have h_step_28562 := of_derivation_matrix_lem F Sum.inl (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP h_step_39651 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (h_step_42370 y m).1) h_step_16038
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, aux_sym_6468 (F ∘ I) γ (b y) = aux_sym_6468 (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ sumDef_173 R F γ ∧
      ∀ i, 𝒢'.aux_sym_8954 X' L₂ (γ i) ∧ (aux_sym_5179 w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, h_step_48086⟩ := aux_lem_25445 hPL h_step_27164 aux_sym_9408 _ _ θ _ hx h_step_32887 hθ w
    obtain ⟨γ, h_step_44239, h_step_35519, h_step_10513, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => eq_of_derivation_submodule_lem_3 _ _ _ _ v' (fun m => ?_) (h_step_42149 y), hγt,
      fun i => ⟨h_step_44239 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact h_step_10513 m
      · simp [aux_sym_6468, hnew, hF]
    · have h_step_10321 : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) I)⁻¹ *ᵥ θ) i :=
        congrFun h_step_35519 i
      rw [h_step_10321, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact h_step_48086 i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have h_step_35855 := h_step_48981 𝒢' a' X' L₂ R aux_sym_8370 aux_sym_3044 (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S h_step_29684 h_step_54226
    ⟨by simp; omega, fun i => ⟨aux_sym_8761 (by omega) le_rfl h_step_217 (h_step_38773 _), (h_step_46269.2 _).2⟩⟩
    (fun i => aux_sym_8761 (by omega) le_rfl h_step_217 (h_step_9148 i)) h_step_54062 h_step_44476 h_step_16018 hi₀ h_step_12408 h_step_28562 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have aux_sym_4939 : AuxNs6593 (𝒢'.z.val ∘ F) (𝒢'.aux_sym_6674 v' F) (𝒢'.aux_sym_6674 u' F) G :=
    h_step_52494.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f)
      (𝒢'.aux_sym_6674 v' F) (𝒢'.aux_sym_6674 u' F) P 0 1 (Equiv.refl β) G G le_rfl hP h_step_32599 (by simp) (by rw [hxF]; exact h_step_10104)
  have h_step_28418 := eq_of_derivation_matrix_lem_5 𝒢' b v' N F h_step_16038 (fun y m => (h_step_42370 y m).1) h_step_39651
  have aux_sym_7803 : AuxNs6593 (𝒢'.z.val ∘ F) (𝒢'.aux_sym_6674 b F) (𝒢'.aux_sym_6674 u' F) G :=
    h_step_52494.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.aux_sym_6674 v' F) (𝒢'.aux_sym_6674 u' F) (𝒢'.aux_sym_6674 b F) (𝒢'.aux_sym_6674 u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using h_step_28418) (by simp) (by simp) aux_sym_4939
  have hσ : Matrix.fromRows (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.aux_sym_6674 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.aux_sym_6674 b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have aux_sym_7114 := h_step_52494.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.aux_sym_6674 b F) (𝒢'.aux_sym_6674 u' F)
    (Matrix.fromRows (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.aux_sym_6674 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.aux_sym_6674 u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact matrix_eq_lem_34 _ _) (by simp) (by simp) aux_sym_7803
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    lin_indep_of_submodule_lem_3 hbF.1 h_step_47815 hB'.1.1
  set Φ : (Fin aux_sym_8370 ⊕ (Fin aux_sym_3044 ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin aux_sym_8370) (Fin aux_sym_3044) Unit).symm (Equiv.refl β) with he₁
  have h_step_3048 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have h_step_48871 : 𝒢'.aux_sym_311 X' L₂ Φ := by
    refine ⟨h_step_3048 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [h_step_54062.2 _ m, h_step_54062.2 _ m, h_step_54062.2 _ m, h_step_16566.2 (.inr i) m]
  have h_step_9799 : 𝒢'.aux_sym_6674 Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.aux_sym_6674 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.aux_sym_6674 u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have h_step_908 : LinearIndependent ℚ (𝒢'.aux_sym_6674 Φ F).row :=
    lin_indep_lem_43 h_step_18731 h_step_14446 h_step_29684 h_step_5743 h_step_48871 h_step_16566 (fun l => (h_step_41516 l).1) (fun i => h_step_27437 _) h_step_17472
  rw [h_step_9799] at h_step_908
  have aux_sym_4670 := h_step_5078 (ι ⊕ Fin n) (Fin aux_sym_8370) (Fin aux_sym_3044 ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.aux_sym_6674 u' F) G _
    (fun l => (h_step_41516 l).2) h_step_908 aux_sym_7114 h_step_35855
  set aux_sym_8738 := (Fintype.equivFin ((Fin aux_sym_3044 ⊕ Unit) ⊕ β)).symm with h_step_42796
  set u'' : Fin (card ((Fin aux_sym_3044 ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (aux_sym_8738 i) with hu''
  have h_step_12841 : 𝒢'.aux_sym_6674 u'' F = (Matrix.fromRows (𝒢'.aux_sym_6674 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.aux_sym_6674 u' F)).submatrix aux_sym_8738 id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.aux_sym_6674, Matrix.of_apply]
    generalize aux_sym_8738 i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin aux_sym_8370) + card (Fin aux_sym_3044 ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := card_eq_of_submodule_lin_indep_lem hbF.1 h_step_4482.1 h_step_47815
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have h_step_35146 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin aux_sym_8370) + card (Fin aux_sym_3044 ⊕ Unit) + card β + 1) ^ 2) ≤ aux_sym_4185 a' 10 := by
    have h1 : card (Fin aux_sym_8370) + card (Fin aux_sym_3044 ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin aux_sym_8370) + card (Fin aux_sym_3044 ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = aux_sym_4185 a' 3 := by rw [aux_sym_4185]; ring
      _ ≤ aux_sym_4185 a' 10 := aux_le_lem_2441 a' (by norm_num)
  have h_step_6257 : AuxNs6593 (𝒢'.z.val ∘ F) (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.aux_sym_6674 u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine aux_lem_25807 (h_step_52494.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.aux_sym_6674 u'' F) 1 0 1 aux_sym_8738 _ _ le_rfl (by simp) (by simp [h_step_12841]) (by simp) aux_sym_4670) ?_
    have hc : aux_sym_3044 + 2 ≤ 2 * r := by simpa using h_step_16018.rank.2
    have h_step_38 : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      h_step_50624.trans (by simpa using mul_le_mul_of_nonneg_left aux_sym_4697.2 (by norm_num : (0 : ℝ) ≤ 2))
    have h_step_28526 := aux_sym_5952 _ h_step_35146
    have := aux_le_lem_5274 (G := G) (Λ := Λ) hr hc ha0 hk h_step_38 (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin aux_sym_8370) + card (Fin aux_sym_3044 ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at h_step_28526 ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have h_step_12945 : 𝒢'.aux_decl_607 a' X' L₂ (A * L₂) J :=
    (h_step_3673 a' L₂ (A * L₂) h_step_31970 (h_step_48566.trans h_step_217) (h_step_48712.trans_le h_step_217)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((aux_le_lem_2441 a' (by norm_num)).trans h_step_4859) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ aux_sym_4185 a' 1 := aux_le_lem_10469 le_rfl
    have h2 : r * R ≤ aux_sym_4185 a' 1 * aux_sym_4185 a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact aux_sym_5952 _ (h2.trans ((aux_eq_lem_10379 a' 1 1).symm.le.trans (aux_le_lem_2441 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := h_step_34892
  have h_step_35628 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (aux_sym_5952 0 (Nat.zero_le _))
  have h_step_30302 : 𝒢'.AuxNs345 a' X' L₂ J F := by
    refine ⟨h_step_54226, ?_⟩
    rw [Fintype.sum_sum_type]
    refine aux_le_lem_9473 h_step_35628 ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using aux_sym_4697.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using h_step_51138 m
  have hDF : LinearIndependent ℚ (𝒢'.aux_sym_6674 𝒢'.D F).row :=
    lin_indep_lem_43 h_step_18731 h_step_14446 h_step_29684 h_step_5743 (aux_lem_28120 h_step_18731 𝒢' hX') h_step_16566 (fun l => (h_step_41516 l).1)
      (fun i => h_step_27437 _) h_step_17472
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin aux_sym_8370)) aux_sym_8738).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize aux_sym_8738 z = w
      rcases w with w | w <;> rfl
  have h_step_56064 : 𝒢'.submoduleLinIndepDef_5 a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨h_step_30302, hDF, ⟨hΦ₂ ▸ aux_lem_24913 h_step_48871 e₂ e₂.injective, ?_⟩, h_step_16018.submodule_fld_2⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set aux_sym_8653 := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), aux_sym_8370, card ((Fin aux_sym_3044 ⊕ Unit) ⊕ β), F ∘ aux_sym_8653, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using h_step_16018.rank.1, h_step_12945, of_derivation_lem_162 aux_sym_8653 h_step_56064, ?_⟩
  have h1 : 𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) (F ∘ aux_sym_8653) = (𝒢'.aux_sym_6674 (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id aux_sym_8653 := rfl
  have h2 : 𝒢'.aux_sym_6674 u'' (F ∘ aux_sym_8653) = (𝒢'.aux_sym_6674 u'' F).submatrix id aux_sym_8653 := rfl
  unfold Germ.auxDef_13995
  rw [h1, h2]
  exact of_matrix_lem_154 h_step_52494 aux_sym_8653 h_step_6257

end aux_sym_5167.V.AuxNs1303
