module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height Module AbcStatement MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold CoreArithmeticNs62.val; simp [h]

private lemma artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]; exact map_one z.φ

private lemma polynomial_rings_ne_zero_lem_4 (z : CoreArithmeticNs62 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [polynomial_rings_eq_lem_4206 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma matrix_det_eq_lem_16 (P : Pair) (u : Fin P.n → P.K) : abelianHeightsDef_608 P.deriv_sum_eq_of_coeff_lem u = P.matrixDetDef_90 u := by
  rw [abelianHeightsDef_608, Pair.matrixDetDef_90, ← Matrix.det_transpose]; rfl

private lemma inf_place_fin_place_eq_zero_lem (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.adjoin_x]⟩

private lemma witt_subspace_eq_zero_of_inf_place_fin_place_lem {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : infPlaceFinPlaceDef_4 (fun _ => (1 : F)) u a b = 0 := by
  simp [infPlaceFinPlaceDef_4]

private lemma discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma witt_subspace_le_lem_342 (coordinate : WittSubspaceNs512) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : CoreArithmeticNs62 P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ tensorLiouvilleDef_6 P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, tensor_liouville_eq_zero_lem_2]
  unfold ht tensorLiouvilleDef_6
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev FinrankStruct144 (P : Pair) (𝒰 : Frames2 P) (X : PolynomialRingsNs44) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // abelianHeightsDef_608 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma discr_finrank_log_exists_lem_2 (𝒟 : Set ℕ) (gate : PolynomialRingsNs52 𝒟) (P : Pair) (𝒰 : Frames2 P) (X : PolynomialRingsNs44)
    (ι : P.K →+* X.K) [Fintype (FinrankStruct144 P 𝒰 X ι)] :
    ∃ MatrixLinearNs1282 Gg : Finset X.K, (∀ y ∈ MatrixLinearNs1282, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ MatrixLinearNs1282, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ infPlaceFinPlaceDef_4 (fun β : FinrankStruct144 P 𝒰 X ι => z.val (abelianHeightsDef_608 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J matrix_eq_zero_lem_168 _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : FinrankStruct144 P 𝒰 X ι => z.val (abelianHeightsDef_608 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [abelianHeightsDef_608, Matrix.det_isEmpty, tensor_liouville_eq_zero_lem_2]
    rw [h1, witt_subspace_eq_zero_of_inf_place_fin_place_lem] at hle
    have h_lt_hyp_842 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ h_lt_hyp_842) matrix_eq_zero_lem_168))
  · obtain ⟨MatrixLinearNs1282, Gg, h_mem_hyp_4102, -, -, hg⟩ := gate X hs (FinrankStruct144 P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨MatrixLinearNs1282, Gg, h_mem_hyp_4102, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem witt_subspace_eq_lem_2226 : IsWittSubspaceEqPred982 := by
  intro nat_deg_ne_zero_of_coeff_lem coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨MatrixLinearNs1222, C0, val_fld_5594, h_step_hyp_14068⟩ := nat_deg_ne_zero_of_coeff_lem P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.adjoin_x]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, h_step_hyp_41026, -, -, hcon⟩ := contraction X P.K (inf_place_fin_place_eq_zero_lem P) ι P.n P.deriv_sum_eq_of_coeff_lem T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [matrix_det_eq_lem_16]; exact 𝒰.matrix_linear_ne_zero_lem_274 a)
  obtain ⟨MatrixLinearNs1282, Gg, h_mem_hyp_4102, hg⟩ := discr_finrank_log_exists_lem_2 𝒟 gate P 𝒰 X ι
  obtain ⟨CoreArithmeticNs3954, C1, val_fld_5610, hR1⟩ := nat_deg_ne_zero_of_coeff_lem X.K γ c (Sc ∪ MatrixLinearNs1282) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [h_step_hyp_41026 f h, h_mem_hyp_4102 f h])
  obtain ⟨G2, ArtinGaloisNs674, val_fld_1540, h_le_hyp_668⟩ := nat_deg_ne_zero_of_coeff_lem X.K (γ ⊕ 𝒰.WittSubspaceNs16) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨IsSubmoduleAbsExistsPred80, h_det_hyp_70, h_sum_le_hyp_66⟩ : ∃ IsSubmoduleAbsExistsPred80 : Finset P.K, (∀ β i, 𝒰.u β i ∈ IsSubmoduleAbsExistsPred80) ∧ ∀ β, P.matrixDetDef_90 (𝒰.u β) ∈ IsSubmoduleAbsExistsPred80 :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.matrixDetDef_90 (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.matrixDetDef_90 (𝒰.u β))
        (Finset.mem_univ β))⟩
  set h_step_hyp_27466 : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + h_step_hyp_27466)
  have hA : 0 ≤ A := mul_nonneg val_fld_5610 (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (ArtinGaloisNs674 * (1 + h_step_hyp_27466 + Fintype.card 𝒰.WittSubspaceNs16 * (C0 * (P.M + 2))))
  refine ⟨MatrixLinearNs1222 ∪ IsSubmoduleAbsExistsPred80 ∪ IsSubmoduleAbsExistsPred80.image (·⁻¹), Gc ∪ Gg ∪ CoreArithmeticNs3954 ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨h_step_hyp_21220, h_step_hyp_36242, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, h_le_hyp_5268, h_le_hyp_9498⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ h_step_hyp_21220 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (h_step_hyp_21220 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos h_step_hyp_36242 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, h_lt_hyp_894, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG h_eq_hyp_1154 hcst h_step_hyp_43232
  obtain ⟨hdisc, a, b, hab⟩ := h_step_hyp_43232
  have h_cont_hyp_150 : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_le_hyp_724 : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have val_fld_2938 : ∀ g ∈ CoreArithmeticNs3954, g ∈ z.A := fun g h => hG g (by simp [h])
  have val_fld_4718 : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_ne_zero_hyp_1506 : ∀ g ∈ MatrixLinearNs1222, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have zmodDef_48 : ∀ y ∈ IsSubmoduleAbsExistsPred80, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => polynomial_rings_ne_zero_lem_4 z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := tensorLiouvilleDef_6 P z₀ with h_step_hyp_37852
  have h_lt_hyp_842 : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_hyp_10892 : 1 ≤ ρ * s0 := le_trans (by linarith [discr_log_abs_le_lem_36 F]) hdisc
  have h_lt_hyp_1392 : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_894.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right h_le_hyp_10326 h_lt_hyp_1392.le; linarith
  have h_sum_hyp_240 : ∑ j, ht (z.val (c j)) ≤ h_step_hyp_27466 * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = h_step_hyp_27466 * (ρ * s0) := by simp [h_step_hyp_27466]
  have hS1 : ∀ f ∈ Sc ∪ MatrixLinearNs1282, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z val_fld_2938 f hf
      _ ≤ C1 * ((1 + h_step_hyp_27466) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) val_fld_5610
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (FinrankStruct144 P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.matrixDetDef_90 (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (abelianHeightsDef_608 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z h_cont_hyp_150).1 (fun β => zmodDef_48 _ (h_sum_le_hyp_66 β) (𝒰.matrix_linear_ne_zero_lem_274 β))
    (fun β i => zmodDef_48 _ (h_det_hyp_70 β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', coeff_ne_zero_of_val_lem, h1, h3⟩ := (hcon F z h_cont_hyp_150).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (abelianHeightsDef_608 P.deriv_sum_eq_of_coeff_lem (𝒰.u β))) = z₀.val (P.matrixDetDef_90 (𝒰.u β)) := by
        rw [matrix_det_eq_lem_16]; exact h_eq_hyp_1154 (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, artin_galois_eq_zero_lem_6])⟩,
        fun i' => ⟨e' i', h_eq_hyp_1154 (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [h_step_hyp_37852, tensorLiouvilleDef_6, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_10892
    have matrix_linear_eq_lem_9940 : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have matrix_linear_eq_lem_662 : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 h_lt_hyp_1392.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ infPlaceFinPlaceDef_4 (fun β : FinrankStruct144 P 𝒰 X ι => z.val (abelianHeightsDef_608 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK h_lt_hyp_842.le
    linarith
  have h_le_hyp_9082 : 0 ≤ ρ * A := mul_nonneg h_lt_hyp_894.le hA
  have h_le_hyp_12228 : ρ ≤ h_step_hyp_21220 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ h_step_hyp_21220 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right h_le_hyp_12228 h_lt_hyp_1392.le)
  have h_mem_hyp_1768 : ∀ y ∈ MatrixLinearNs1282, ht (z.val y) ≤ h_step_hyp_21220 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ h_step_hyp_21220 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h_lt_hyp_1392.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => witt_subspace_le_lem_342 coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have h_step_hyp_46490 : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          h_step_hyp_14068 F z₀ h_ne_zero_hyp_1506 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) val_fld_5594
      _ = C0 * (P.M + 2) * s0 := by ring
  have h_mem_hyp_1704 : ∀ g ∈ Gg, ht (z.val g) ≤ ArtinGaloisNs674 * (1 + h_step_hyp_27466 + Fintype.card 𝒰.WittSubspaceNs16 * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := h_le_hyp_668 F z val_fld_4718 g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.WittSubspaceNs16, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.WittSubspaceNs16 * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.WittSubspaceNs16, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [h_eq_hyp_1154 i]; exact h_step_hyp_46490 i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ h_step_hyp_27466 * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right h_le_hyp_10326 h_lt_hyp_1392.le
        have h_le_hyp_3662 : 0 ≤ h_step_hyp_27466 := by positivity
        exact h_sum_hyp_240.trans (mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_3662)
      calc ht (z.val g) ≤ ArtinGaloisNs674 * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.WittSubspaceNs16, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ ArtinGaloisNs674 * ((1 + h_step_hyp_27466 + Fintype.card 𝒰.WittSubspaceNs16 * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) val_fld_1540
        _ = _ := by ring
  exact hgd F hF z s0 h_lt_hyp_1392 h_le_hyp_724 hD h_mem_hyp_1768 h_mem_hyp_1704 a' b' hfin

end Arithmetic2.V.ArtinGaloisNs60
