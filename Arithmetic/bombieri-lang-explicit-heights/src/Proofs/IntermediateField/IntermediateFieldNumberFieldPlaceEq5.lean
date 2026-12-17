module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma aux_sym_6400 (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold AuxStruct13.val; simp [h]

private lemma aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

private lemma aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]; exact map_one z.φ

private lemma aux_lem_253 (z : AuxStruct13 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [aux_sym_6400 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma aux_eq_lem_843 (P : Pair) (u : Fin P.n → P.K) : aux_sym_7846 P.aux_sym_1508 u = P.aux_sym_10671 u := by
  rw [aux_sym_7846, Pair.aux_sym_10671, ← Matrix.det_transpose]; rfl

private lemma intermediate_field_lem (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.intermediate_field_fld_3]⟩

private lemma eq_zero_of_number_field_place_lem {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : aux_sym_5267 (fun _ => (1 : F)) u a b = 0 := by
  simp [aux_sym_5267]

private lemma log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma le_of_number_field_lem_35 (coordinate : AuxNs3106) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : AuxStruct13 P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ aux_sym_226 P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, aux_lem_319]
  unfold ht aux_sym_226
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev ringHomDef_176 (P : Pair) (𝒰 : AuxNs100 P) (X : AuxStruct16) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // aux_sym_7846 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma number_field_finrank_lem (𝒟 : Set ℕ) (gate : AuxNs207 𝒟) (P : Pair) (𝒰 : AuxNs100 P) (X : AuxStruct16)
    (ι : P.K →+* X.K) [Fintype (ringHomDef_176 P 𝒰 X ι)] :
    ∃ aux_sym_4990 Gg : Finset X.K, (∀ y ∈ aux_sym_4990, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : AuxStruct13 X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ aux_sym_4990, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ aux_sym_5267 (fun β : ringHomDef_176 P 𝒰 X ι => z.val (aux_sym_7846 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J aux_sym_5952 _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : ringHomDef_176 P 𝒰 X ι => z.val (aux_sym_7846 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [aux_sym_7846, Matrix.det_isEmpty, aux_lem_319]
    rw [h1, eq_zero_of_number_field_place_lem] at hle
    have h_step_21006 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ h_step_21006) aux_sym_5952))
  · obtain ⟨aux_sym_4990, Gg, h_step_52683, -, -, hg⟩ := gate X hs (ringHomDef_176 P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨aux_sym_4990, Gg, h_step_52683, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem aux_lem_20731 : auxDef_8693 := by
  intro aux_sym_1762 coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨aux_sym_4746, C0, aux_sym_9176, h_step_12408⟩ := aux_sym_1762 P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, h_step_36228, -, -, hcon⟩ := contraction X P.K (intermediate_field_lem P) ι P.n P.aux_sym_1508 T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [aux_eq_lem_843]; exact 𝒰.aux_sym_3190 a)
  obtain ⟨aux_sym_4990, Gg, h_step_52683, hg⟩ := number_field_finrank_lem 𝒟 gate P 𝒰 X ι
  obtain ⟨aux_sym_10825, C1, aux_sym_9197, hR1⟩ := aux_sym_1762 X.K γ c (Sc ∪ aux_sym_4990) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [h_step_36228 f h, h_step_52683 f h])
  obtain ⟨G2, aux_sym_2246, aux_sym_2752, h_step_2433⟩ := aux_sym_1762 X.K (γ ⊕ 𝒰.AuxNs73) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨aux_sym_9965, h_step_38913, h_step_26091⟩ : ∃ aux_sym_9965 : Finset P.K, (∀ β i, 𝒰.u β i ∈ aux_sym_9965) ∧ ∀ β, P.aux_sym_10671 (𝒰.u β) ∈ aux_sym_9965 :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.aux_sym_10671 (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.aux_sym_10671 (𝒰.u β))
        (Finset.mem_univ β))⟩
  set h_step_24289 : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + h_step_24289)
  have hA : 0 ≤ A := mul_nonneg aux_sym_9197 (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (aux_sym_2246 * (1 + h_step_24289 + Fintype.card 𝒰.AuxNs73 * (C0 * (P.M + 2))))
  refine ⟨aux_sym_4746 ∪ aux_sym_9965 ∪ aux_sym_9965.image (·⁻¹), Gc ∪ Gg ∪ aux_sym_10825 ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨h_step_18767, h_step_31962, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, h_step_22640, h_step_36804, h_step_18911, h_step_33815⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ h_step_18767 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (h_step_18767 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos h_step_31962 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, h_step_22640, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG h_step_6623 hcst h_step_38176
  obtain ⟨hdisc, a, b, hab⟩ := h_step_38176
  have h_step_32086 : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_step_2695 : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have aux_sym_4939 : ∀ g ∈ aux_sym_10825, g ∈ z.A := fun g h => hG g (by simp [h])
  have aux_sym_7803 : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_step_41509 : ∀ g ∈ aux_sym_4746, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have aux_sym_1515 : ∀ y ∈ aux_sym_9965, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => aux_lem_253 z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := aux_sym_226 P z₀ with h_step_33431
  have h_step_21006 : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_38953 : 1 ≤ ρ * s0 := le_trans (by linarith [log_le_lem_509 F]) hdisc
  have h_step_34019 : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos h_step_22640.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right h_step_36804 h_step_34019.le; linarith
  have h_step_38792 : ∑ j, ht (z.val (c j)) ≤ h_step_24289 * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = h_step_24289 * (ρ * s0) := by simp [h_step_24289]
  have hS1 : ∀ f ∈ Sc ∪ aux_sym_4990, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z aux_sym_4939 f hf
      _ ≤ C1 * ((1 + h_step_24289) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_9197
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (ringHomDef_176 P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.aux_sym_10671 (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (aux_sym_7846 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z h_step_32086).1 (fun β => aux_sym_1515 _ (h_step_26091 β) (𝒰.aux_sym_3190 β))
    (fun β i => aux_sym_1515 _ (h_step_38913 β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', aux_sym_8036, h1, h3⟩ := (hcon F z h_step_32086).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (aux_sym_7846 P.aux_sym_1508 (𝒰.u β))) = z₀.val (P.aux_sym_10671 (𝒰.u β)) := by
        rw [aux_eq_lem_843]; exact h_step_6623 (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => aux_sym_8036 (by rw [h0, aux_sym_290])⟩,
        fun i' => ⟨e' i', h_step_6623 (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [h_step_33431, aux_sym_226, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_38953
    have aux_sym_7858 : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have aux_sym_755 : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right aux_sym_7858 h_step_34019.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ aux_sym_5267 (fun β : ringHomDef_176 P 𝒰 X ι => z.val (aux_sym_7846 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK h_step_21006.le
    linarith
  have h_step_32397 : 0 ≤ ρ * A := mul_nonneg h_step_22640.le hA
  have h_step_43951 : ρ ≤ h_step_18767 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ h_step_18767 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right h_step_43951 h_step_34019.le)
  have h_step_22055 : ∀ y ∈ aux_sym_4990, ht (z.val y) ≤ h_step_18767 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ h_step_18767 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h_step_34019.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => le_of_number_field_lem_35 coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have h_step_41060 : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          h_step_12408 F z₀ h_step_41509 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_9176
      _ = C0 * (P.M + 2) * s0 := by ring
  have h_step_21196 : ∀ g ∈ Gg, ht (z.val g) ≤ aux_sym_2246 * (1 + h_step_24289 + Fintype.card 𝒰.AuxNs73 * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := h_step_2433 F z aux_sym_7803 g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.AuxNs73, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.AuxNs73 * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.AuxNs73, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [h_step_6623 i]; exact h_step_41060 i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ h_step_24289 * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right h_step_36804 h_step_34019.le
        have h_step_13275 : 0 ≤ h_step_24289 := by positivity
        exact h_step_38792.trans (mul_le_mul_of_nonneg_left (by linarith) h_step_13275)
      calc ht (z.val g) ≤ aux_sym_2246 * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.AuxNs73, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ aux_sym_2246 * ((1 + h_step_24289 + Fintype.card 𝒰.AuxNs73 * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) aux_sym_2752
        _ = _ := by ring
  exact hgd F hF z s0 h_step_34019 h_step_2695 hD h_step_22055 h_step_21196 a' b' hfin

end aux_sym_5167.V.AuxNs296
