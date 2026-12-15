module
public import Proofs.PolynomialRings.PolynomialRingsNs1220EqPrimeSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
open AbcStatement MvPolynomial NumberField Module Height Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

private def artinGaloisDef_1202 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 e Q) (he : e ≤ e') :
    Bounded2 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem abelian_heights_prop_lem_178 {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (e : ℕ) : Bounded2 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem abelian_heights_prop_lem_648 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : IsWittSubspaceLePred70 g P T)
    (hg : g ≤ g') : IsWittSubspaceLePred70 g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => abelian_heights_prop_lem_178 (h.2.2.1 b) hg, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2 j) hg⟩

private theorem artin_galois_le_lem_3358 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : IsWittSubspaceLePred70 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem log_height_prop_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hH : Lang.IsMvpolyPolyLogHeightExistsPred46 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : IsWittSubspaceLePred70 g P T) (hσ : ∀ l, AlgOfSize g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G^[8] g) (P.x ∘ T) z) :
    Exceptional (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := artin_galois_le_lem_3358 hP
  have h_step_hyp_30376 : AlgOfSize (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (artinGaloisDef_1202 P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have h_eq_hyp_4880 : ∀ l, AlgOfSize (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (artinGaloisDef_1202 P T hP.2.1) (G g) _ _ (abelian_heights_prop_lem_178 (hσ l) (hG.core_arithmetic_le_lem_262 1 g)) h_step_hyp_30376).2.1
  have sumDef_588 : (artinGaloisDef_1202 P T hP.2.1).ConvexMeasureNs1988 (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => abelian_heights_prop_lem_178 (hP.2.2.1 b) (hG.core_arithmetic_le_lem_262 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.core_arithmetic_le_lem_262 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.core_arithmetic_le_lem_262 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.adjoin_x]
    exact IntermediateField.mem_top
  have hquot : ∀ l, QuotOfSize (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (artinGaloisDef_1202 P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) sumDef_588 (h_eq_hyp_4880 l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.core_arithmetic_le_lem_262 3 g
  obtain ⟨p, q, hpq, h_eq_hyp_1326⟩ := hH (G (G (G g))) P T σ (abelian_heights_prop_lem_648 hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (abelian_heights_prop_lem_178 (hP.2.2.1 b) (hG.core_arithmetic_le_lem_262 8 g))
  have h_step_hyp_31414 : ∀ l, σ l ∈ z.A := fun l => hz _ (abelian_heights_prop_lem_178 (hσ l) (hG.core_arithmetic_le_lem_262 8 g))
  rcases h_eq_hyp_1326 F (z.val ∘ P.x) (mvpoly_poly_ne_zero_lem_324 z hxA) with hE | hle
  · exact Or.inl (abelian_heights_prop_lem_178 hE h4)
  right
  have h_step_hyp_25610 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have witt_subspace_eq_zero_lem_174 : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← mvpoly_poly_mem_lem_304 z hxA, ← (hpq l).2, hq, zero_mul, artin_galois_eq_zero_lem_6]
        rfl
      rw [witt_subspace_eq_zero_lem_174, logHeight_zero]
      exact h_step_hyp_25610
    · have h_step_hyp_33384 : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : AlgOfSize (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (artinGaloisDef_1202 P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => abelian_heights_prop_lem_178 (hP.2.2.1 b) (hG.core_arithmetic_le_lem_262      4 g))
          ⟨p 0, 1, (hpq 0).1, mvpoly_poly_eq_lem_34 _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have h_step_hyp_28984 : AlgOfSize (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        abelian_heights_prop_lem_178 h_step_hyp_30376 (hG.core_arithmetic_le_lem_2330 (i := 1)              (j := 5) (by norm_num) le_rfl)
      have h_lt_hyp_44 : AlgOfSize (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [h_step_hyp_33384]
        exact (hS.1 (artinGaloisDef_1202 P T hP.2.1) _ _ _ hp0 h_step_hyp_28984).2.1
      have h_step_hyp_9584 : AlgOfSize (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (artinGaloisDef_1202 P T hP.2.1) _ _ _ h_lt_hyp_44 h_lt_hyp_44).2.2.2.1
      have h_mem_hyp_18 : q ∈ z.A := hz _ (abelian_heights_prop_lem_178 h_lt_hyp_44     (hG.core_arithmetic_le_lem_2330 (i := 6) (j := 8) (by norm_num) le_rfl))
      have h_mem_hyp_2038 : q⁻¹ ∈ z.A := hz _ (abelian_heights_prop_lem_178 h_step_hyp_9584   (hG.core_arithmetic_le_lem_2330 (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (abs_ne_zero_lem z h_mem_hyp_18 h_mem_hyp_2038 hq).2
      have supp_deg_mem_lem : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← mvpoly_poly_mem_lem_304 z hxA, ← (hpq l).2, artin_galois_mem_lem_24 z h_mem_hyp_18 (h_step_hyp_31414 l)]
        rfl
      rw [supp_deg_mem_lem, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
