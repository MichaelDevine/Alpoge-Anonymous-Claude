module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

private theorem mvpoly_ideal_lem_20 {σ : Type} [Fintype σ] :
    intermediateFieldMvpolyIdealDef_5 (γ := Empty) (⊥ : Ideal (MvPolynomial (Empty ⊕ σ) ℤ)) 1 (Fintype.card σ + 1) := by
  intro L _ _ c v _ T hT
  have h := Fintype.card_le_of_injective T hT.injective.of_comp
  rw [Fintype.card_fin] at h
  omega

private theorem mvpoly_ideal_lem_22 {γ σ L : Type} [Field L] (c : γ → L) (v : σ → L) :
    mvpolyIdealAevalDef_14 (⊥ : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) 1 c v := by
  refine ⟨fun f hf => ?_, by simp⟩
  rw [Ideal.mem_bot.mp hf, map_zero]

private theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  simp only [AuxStruct13.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem aux_lem_14377 : auxDef_6667 := by
  classical
  unfold auxDef_6667 numberFieldFinrankFinsetDef_17
  intro aux_sym_1762 coordinate le 𝒟 all P B _ u hu hj ε hε
  let 𝒰 : AuxNs100 P := { B := B, u := u, ne_zero := hu, aux_sym_3190 := hj }
  obtain ⟨G, hG⟩ := all P 𝒰 ε hε (Fintype.card 𝒰.AuxNs73 + 1) Empty ⊥ 1 mvpoly_ideal_lem_20
  obtain ⟨G₁, C₁, hC₁, hR⟩ := aux_sym_1762 P.K (Fin (P.M + 1)) P.x
    (Finset.univ.image fun β => P.aux_sym_10671 (u β)) (fun f _ => by rw [P.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  refine ⟨G ∪ G₁, fun d hd => ?_⟩
  obtain ⟨ρ, hρ, hex⟩ := hG d hd
  refine ⟨(Fintype.card B : ℝ) * d * C₁ * (1 + (P.M + 1) / ρ), ?_⟩
  intro F _ _ hF z hz _ a b
  subst hF
  show aux_sym_5267 _ _ a b ≤ ε * _ + _ * (1 + Real.log |(discr F : ℝ)|)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx0 : z.val (P.x 0) = 1 := by rw [P.x_zero, aux_lem_319]
  have h_step_40667 : ∀ i, logHeight₁ (z.val (P.x i)) ≤ logHeight fun i => z.val (P.x i) :=
    coordinate F P.M (fun i => z.val (P.x i)) hx0
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := by
    have h := h_step_40667 0
    rwa [hx0, logHeight₁_one] at h
  have hC : 0 ≤ (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC₁) (by positivity)
  have h_step_48919 := hex F rfl z Empty.elim (fun g hg => hz g (Finset.mem_union_left _ hg)) (fun j => j.elim)
    (mvpoly_ideal_lem_22 _ _)
  simp only [AuxNs100.numberFieldDef_210, not_and, not_exists, not_lt] at h_step_48919
  by_cases h_step_49023 : 1 + Real.log |(discr F : ℝ)| ≤ ρ * aux_sym_226 P z
  · have h := h_step_48919 h_step_49023 a b
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]
  · have hlt := not_le.mp h_step_49023
    have hS : aux_sym_226 P z ≤ (1 + Real.log |(discr F : ℝ)|) / ρ :=
      (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact hlt.le)
    have hsum : ∑ i, ht (z.val (P.x i)) ≤ (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by
      calc ∑ i, ht (z.val (P.x i)) ≤ ∑ _i : Fin (P.M + 1), (1 + Real.log |(discr F : ℝ)|) / ρ := by
            refine Finset.sum_le_sum fun i _ => le_trans ?_ hS
            show logHeight₁ (z.val (P.x i)) / finrank ℚ F ≤ logHeight (fun i => z.val (P.x i)) / finrank ℚ F
            gcongr
            exact h_step_40667 i
        _ = (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by simp
    have key : 1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) ≤
        (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      have e : (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) =
          (1 + Real.log |(discr F : ℝ)|) + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ) := by ring
      rw [e]
      linarith
    have h_step_12338 : ∀ β, logHeight₁ (z.val (P.aux_sym_10671 (u β))) ≤
        (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by
      intro β
      have h1 := hR F z (fun g hg => hz g (Finset.mem_union_right _ hg)) (P.aux_sym_10671 (u β))
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      have h2 : logHeight₁ (z.val (P.aux_sym_10671 (u β))) =
          (finrank ℚ F : ℝ) * ht (z.val (P.aux_sym_10671 (u β))) := by
        rw [aux_sym_4157.ht]
        field_simp
      calc logHeight₁ (z.val (P.aux_sym_10671 (u β)))
          = (finrank ℚ F : ℝ) * ht (z.val (P.aux_sym_10671 (u β))) := h2
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * (1 + (P.M + 1) * ((1 + Real.log |(discr F : ℝ)|) / ρ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁)) aux_sym_6653.le
        _ ≤ (finrank ℚ F : ℝ) * (C₁ * ((1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hC₁) aux_sym_6653.le
        _ = (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) := by ring
    have hle := le F B (Fin P.n) (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b
    have h_step_37358 : ∑ β, logHeight₁ (z.val (P.aux_sym_10671 (u β))) ≤
        ∑ _β : B, (finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) * (1 + Real.log |(discr F : ℝ)|) :=
      Finset.sum_le_sum fun β _ => h_step_12338 β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_37358
    have h_step_5167 : 0 ≤ ε * logHeight (fun i => z.val (P.x i)) := mul_nonneg hε.le hH
    have e : (Fintype.card B : ℝ) * (finrank ℚ F : ℕ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|) = (Fintype.card B : ℝ) * ((finrank ℚ F : ℝ) * C₁ * (1 + (P.M + 1) / ρ) *
        (1 + Real.log |(discr F : ℝ)|)) := by ring
    rw [e]
    linarith

end aux_sym_5167.V.AuxNs296
