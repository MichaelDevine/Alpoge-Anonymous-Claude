module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3594
open aux_sym_4157 MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

private def auxDef_10484 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : aux_sym_388 e Q) (he : e ≤ e') :
    aux_sym_388 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem aux_lem_7501 {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, hz⟩

private theorem aux_sym_413 {σ : Type} (e : ℕ) : aux_sym_388 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem aux_sym_9639 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : auxDef_4018 g P T)
    (hg : g ≤ g') : auxDef_4018 g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => aux_lem_7501 (h.2.2.1 b) hg, fun j => aux_sym_6714 (h.2.2.2 j) hg⟩

private theorem aux_le_lem_9572 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : auxDef_4018 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  simp only [AuxStruct13.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem aux_sym_8289 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G)
    (hH : AuxNs5666.numberFieldMvpolyFinrankDef_101 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : auxDef_4018 g P T) (hσ : ∀ l, aux_sym_9536 g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G^[8] g) (P.x ∘ T) z) :
    aux_sym_6190 (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := aux_le_lem_9572 hP
  have h_step_26815 : aux_sym_9536 (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (auxDef_10484 P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have h_step_28292 : ∀ l, aux_sym_9536 (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (auxDef_10484 P T hP.2.1) (G g) _ _ (aux_lem_7501 (hσ l) (hG.aux_sym_582 1 g)) h_step_26815).2.1
  have aux_sym_9871 : (auxDef_10484 P T hP.2.1).AuxStruct302 (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => aux_lem_7501 (hP.2.2.1 b) (hG.aux_sym_582 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.aux_sym_582 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.aux_sym_582 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.intermediate_field_fld_3]
    exact IntermediateField.mem_top
  have hquot : ∀ l, AuxNs6360 (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (auxDef_10484 P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) aux_sym_9871 (h_step_28292 l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.aux_sym_582 3 g
  obtain ⟨p, q, hpq, h_step_7688⟩ := hH (G (G (G g))) P T σ (aux_sym_9639 hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.aux_le_lem_6 (hG.aux_le_lem_6 (hG.aux_le_lem_6 (hG.aux_le_lem_6
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (aux_lem_7501 (hP.2.2.1 b) (hG.aux_sym_582 8 g))
  have h_step_27709 : ∀ l, σ l ∈ z.A := fun l => hz _ (aux_lem_7501 (hσ l) (hG.aux_sym_582 8 g))
  rcases h_step_7688 F (z.val ∘ P.x) (aux_sym_11015 z hxA) with hE | hle
  · exact Or.inl (aux_lem_7501 hE h4)
  right
  have h_step_22632 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have aux_sym_6647 : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← aux_sym_10227 z hxA, ← (hpq l).2, hq, zero_mul, aux_sym_290]
        rfl
      rw [aux_sym_6647, logHeight_zero]
      exact h_step_22632
    · have h_step_29398 : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : aux_sym_9536 (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (auxDef_10484 P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => aux_lem_7501 (hP.2.2.1 b) (hG.aux_sym_582      4 g))
          ⟨p 0, 1, (hpq 0).1, aux_sym_413 _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have h_step_25608 : aux_sym_9536 (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        aux_lem_7501 h_step_26815 (hG.aux_sym_3857 (i := 1)              (j := 5) (by norm_num) le_rfl)
      have h_step_1656 : aux_sym_9536 (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [h_step_29398]
        exact (hS.1 (auxDef_10484 P T hP.2.1) _ _ _ hp0 h_step_25608).2.1
      have h_step_8426 : aux_sym_9536 (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (auxDef_10484 P T hP.2.1) _ _ _ h_step_1656 h_step_1656).2.2.2.1
      have h_step_290 : q ∈ z.A := hz _ (aux_lem_7501 h_step_1656     (hG.aux_sym_3857 (i := 6) (j := 8) (by norm_num) le_rfl))
      have h_step_26342 : q⁻¹ ∈ z.A := hz _ (aux_lem_7501 h_step_8426   (hG.aux_sym_3857 (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (aux_sym_63 z h_step_290 h_step_26342 hq).2
      have aux_sym_2955 : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← aux_sym_10227 z hxA, ← (hpq l).2, aux_lem_585 z h_step_290 (h_step_27709 l)]
        rfl
      rw [aux_sym_2955, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end aux_sym_5167.AuxNs416.AuxNs3594
