import Proofs.NumberField.NumberFieldPlaceMvpoly5

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module aux_sym_5167.V.AuxNs391
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs2365

theorem aux_lem_12166 {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.aux_decl_392 c t ϑ z) : 𝒮.aux_decl_392 c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', aux_sym_6589⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact aux_sym_6589 i

theorem aux_lem_4919 {E : Type} [Field E] (b : ℝ) : ringHomComplexNormDef_3 b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem of_number_field_mvpoly_lem_6 {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : numberFieldPlaceMvpolyDef_27 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    numberFieldPlaceMvpolyDef_27 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI aux_sym_6589 l => ⟨(h.2 I v hI aux_sym_6589 l).1,
    fun w hw => ((h.2 I v hI aux_sym_6589 l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem aux_le_lem_8986 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem aux_le_lem_2557 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem aux_le_lem_10575 (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end AuxNs2365

open AuxNs2365 in
theorem aux_lem_33387 : AuxNs2365 := by
  intro h_step_6393 h_step_3975 h_step_15261 γ σ _ _ _ s r N 𝒮 ρ c h hh h_step_53746
  obtain ⟨E, _, _, n, y, z, q, t₀, h_step_41793, hW, hE, hy, hn, hyh, hzy, hq⟩ := h_step_53746
  obtain ⟨D, hD, h_step_41001, h_step_12033⟩ := h_step_6393 E N h y hE hy hh hyh
  have hb := aux_le_lem_10575 N hh
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', h_step_26873⟩ := h_step_3975 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ h_step_41793
    _ hb hE (fun i k => h_step_12033 _ (hzy i k)) (aux_lem_12166 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (aux_le_lem_8986 N aux_sym_8602), ⟨E, inferInstance, inferInstance, t₀, h_step_41793,
    hW.2.1, h_step_26873⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, ringHomComplexNormDef_3 (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact aux_lem_4919 _
    · exact h_step_12033 _ hmem
  exact of_number_field_mvpoly_lem_6 (h_step_15261 F γ σ E s r n N D 𝒮 ρ c z q t₀ h_step_41793 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD h_step_41001
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (aux_le_lem_2557 N aux_sym_8602)

end aux_sym_5167.V.AuxNs1303
