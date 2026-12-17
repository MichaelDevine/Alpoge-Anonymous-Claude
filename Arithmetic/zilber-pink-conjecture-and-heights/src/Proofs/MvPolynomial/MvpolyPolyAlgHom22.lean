import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.General.AuxLemmas559

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_956
open aux_sym_5167.aux_sym_6953 MvPolynomial

theorem continuous_of_mvpoly_lem_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2 := by
  simp only [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem aux_lem_33471 : auxDef_1447 := by
  intro aux_sym_5811 κ _ P h n A hP hA aux_sym_6778 aux_sym_446 h_step_31414 x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := aux_lem_10541 κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, -, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := id hG
  have h_step_7981 : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := aux_sym_6778 fun i => 𝒢.coord (Fin.castLE hle i)
    refine aux_sym_10718 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0}) := by
    have h1 := (aux_lem_9150 aux_lem_4678 aux_lem_2690
      d 𝒢.eqn 𝒢.aux_sym_8326 g1 g2 aux_sym_8244 aux_sym_712).isPreconnected.image
      (fun p i => auxDef_8561 (𝒢.aux_sym_1845 i) p.1 p.2 / eval p.1 𝒢.aux_sym_8326)
      (continuousOn_pi.2 fun i => (continuous_of_mvpoly_lem_2 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0 →
        (fun i => auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 y) (eval y 𝒢.sep) / eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326) = y :=
      fun y hy h0 => funext fun i => by rw [← (aux_sym_421 y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.aux_sym_313 y, eval y 𝒢.sep), ⟨h0, aux_sym_4651 y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := aux_sym_9160 s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := h_step_31414 y hy (aux_sym_421 y (h_step_7981 hy) h0).1
    obtain ⟨O, hO, hsub⟩ := aux_lem_6041 κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (aux_sym_5811 n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => h_step_7981 (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.aux_sym_313 a) 𝒢.aux_sym_8326 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine aux_sym_10718 𝒢.aux_sym_8326 aux_sym_8244 ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, aux_sym_7014, aux_sym_619⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (aux_sym_446 z hz' (aux_sym_421 z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨h_step_7981 ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact aux_sym_619 (subset_closure ((interior_subset aux_sym_7014).resolve_right fun hn => hn hz.1))
  exact aux_sym_446 x (closure_minimal hsub isClosed_closure (aux_lem_25853 κ P h d 𝒢 hP hG hx)) hxh

end aux_sym_9078.aux_sym_956
