import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Arithmetic2.V.WittSubspaceNs66
open AbcStatement (ht)
open Fintype (card)

namespace PolynomialRingsNs750

theorem polynomial_rings_eq_lem_2692 {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.IsMvpolyPolySumExistsPred c t ϑ z) : 𝒮.IsMvpolyPolySumExistsPred c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', core_arithmetic_eq_lem_15176⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact core_arithmetic_eq_lem_15176 i

theorem mvpoly_poly_exp_le_lem_2 {E : Type} [Field E] (b : ℝ) : IsExpNormLePred b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_118 {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : IsMvpolyPolyPropPred148 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    IsMvpolyPolyPropPred148 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI core_arithmetic_eq_lem_15176 l => ⟨(h.2 I v hI core_arithmetic_eq_lem_15176 l).1,
    fun w hw => ((h.2 I v hI core_arithmetic_eq_lem_15176 l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem abelian_heights_le_lem_1000 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem polynomial_rings_le_lem_462 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem polynomial_rings_le_lem_1932 (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end PolynomialRingsNs750

open PolynomialRingsNs750 in
theorem polynomial_rings_eq_lem_7416 : PolynomialRingsNs750 := by
  intro h_eq_hyp_1110 h_step_hyp_4524 h_step_hyp_17296 γ σ _ _ _ s r N 𝒮 ρ c h hh h_step_hyp_60730
  obtain ⟨E, _, _, n, y, z, q, t₀, h_step_hyp_47282, hW, hE, hy, hn, hyh, hzy, hq⟩ := h_step_hyp_60730
  obtain ⟨D, hD, h_log_abs_le_hyp_14, h_step_hyp_13630⟩ := h_eq_hyp_1110 E N h y hE hy hh hyh
  have hb := polynomial_rings_le_lem_1932 N hh
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', h_mem_hyp_2074⟩ := h_step_hyp_4524 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ h_step_hyp_47282
    _ hb hE (fun i k => h_step_hyp_13630 _ (hzy i k)) (polynomial_rings_eq_lem_2692 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (abelian_heights_le_lem_1000 N infPlaceFinPlaceDiscrDef), ⟨E, inferInstance, inferInstance, t₀, h_step_hyp_47282,
    hW.2.1, h_mem_hyp_2074⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, IsExpNormLePred (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact mvpoly_poly_exp_le_lem_2 _
    · exact h_step_hyp_13630 _ hmem
  exact polynomial_rings_prop_of_mvpoly_poly_lem_118 (h_step_hyp_17296 F γ σ E s r n N D 𝒮 ρ c z q t₀ h_step_hyp_47282 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD h_log_abs_le_hyp_14
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (polynomial_rings_le_lem_462 N infPlaceFinPlaceDiscrDef)

end Arithmetic2.V.SharpForm
