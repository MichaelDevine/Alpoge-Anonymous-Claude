import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyRingHomEq8

set_option autoImplicit false
open MvPolynomial aux_sym_4033
namespace aux_sym_7646.B

theorem aux_sym_2246.aux_sym_5955 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → aux_sym_123 N A) (φ) :
    aux_sym_2921 (aux_sym_10091 f G) φ = f (aux_sym_2921 G φ) :=
  RingHom.congr_fun (f := aux_sym_2921 (aux_sym_10091 f G)) (g := f.comp (aux_sym_2921 G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [aux_sym_2921, aux_sym_10091, coeff_map]) φ

theorem aux_lem_10346 : AlgHomStruct → algHomComplexNormDef_4 := by
  intro o N n d u u' J _ e
  have aux_sym_3644 := o.fld_2842
  have sl := o.aux_sym_4492
  have co := o.aux_sym_811
  obtain ⟨B₂, e₂, aux_sym_3389, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, aux_sym_10729, hs⟩ := aux_sym_3644 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ aux_sym_6736 aux_sym_9724 hc => ?_⟩
  have aux_sym_7579 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ aux_sym_7579 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear aux_sym_7579
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have aux_sym_1508 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have aux_sym_2616 := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have aux_sym_1143 : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), aux_sym_333 ϑ (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G') (fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)) w v =
      complex_aux_5 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => aux_sym_2616 p δ (v i) w (v i) fun x => aux_sym_1508 x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (aux_decl_308 δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [aux_decl_308, aux_sym_10091, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_step_19978 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 aux_sym_9724).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (aux_sym_2921 G (e.φ t))‖ / (B₂ * R ^ e₂)) aux_sym_6736 (by positivity) (fun b α => ⟨by
      rw [aux_sym_10091, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → aux_sym_7951 N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aux_sym_1508 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_step_19978]
      exact (inv_mul_le_one₀ aux_sym_9724).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (aux_sym_10091 (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) aux_sym_6736
        (fun j α => by rw [aux_sym_10091, coeff_map]; exact (hc j α).1) x hx x1
      rw [aux_sym_2246.aux_sym_5955] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [aux_sym_1143, aux_sym_1143, DerivationMvpolyNs6.aux_sym_226, h_step_19978] at h
  refine (NumberFieldFinrankNs12.aux_sym_307 p0 aux_sym_9724 h).trans (le_of_eq ?_)
  congr 2
  ring

end aux_sym_7646.B
