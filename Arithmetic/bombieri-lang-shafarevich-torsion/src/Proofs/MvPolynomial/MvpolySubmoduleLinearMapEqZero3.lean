import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology aux_sym_4033 Filter
namespace aux_sym_7646
namespace aux_sym_8878
variable {N c : ℕ} {J : Type} {G : J → aux_sym_7951 N} {z : Fin N → ℂ}

theorem aux_sym_7754 (h : ∀ j, eval z (G j) = 0) {f : aux_sym_7951 N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem aux_sym_3679 {f : aux_sym_7951 N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem aux_lem_7105 (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem aux_decl_448 (aux_sym_3308 : auxDef_3593) (aux_sym_10448 : ringHomEvalDef_3 c G) (hz : z ∈ aux_decl_194 G) (f g : aux_sym_7951 N) {y : (Fin N → ℂ) → ℂ} (aux_sym_5420 : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[aux_decl_194 G] z, eval w f = eval w g * y w) : ∃ u f' : aux_sym_7951 N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := aux_sym_10448 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => aux_sym_7754 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := aux_sym_3308 N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 aux_sym_5420 (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, aux_sym_3679 n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (aux_sym_7754 k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, aux_lem_7105 ι b⟩

theorem aux_decl_50 (lp : idealEvalDef) (aux_sym_10448 : ringHomEvalDef_3 c G) (hz : z ∈ aux_decl_194 G) :
    ∃ (P : Ideal (aux_sym_7951 N)) (h : aux_sym_7951 N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := aux_sym_10448 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => aux_sym_7754 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (aux_sym_7951 N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (aux_lem_7105 ι (ht g (s g hg)))
end aux_sym_8878
open aux_sym_8878

theorem aux_lem_18979 : mvpolyRingHomEvalDef_6 → idealEvalDef → auxDef_3593 → idealComplexNormDef → complexNormEvalDef := by
  intro _ lp aux_sym_3308 aux_sym_5495 N c k J _ G y B aux_sym_10448 ho aux_sym_2926 x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := aux_decl_50 lp aux_sym_10448 hx
  have vp : ∀ w ∈ aux_decl_194 G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (aux_sym_7754 hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : aux_sym_7951 N) ≠ 0 → w ∈ aux_decl_194 G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, aux_sym_6713, fg⟩ := aux_sym_5495 N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v aux_sym_6589 => sub v aux_sym_6589.1 aux_sym_6589.2)⟩)
    fun w a b => aux_sym_2926 w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := aux_decl_448 aux_sym_3308 aux_sym_10448 hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (aux_sym_3679 h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have aux_sym_1771 : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', h_step_26982, m'⟩ := aux_decl_448 aux_sym_3308 aux_sym_10448 hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (aux_sym_3679 n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (aux_sym_1771.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := aux_sym_7754 d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact h_step_26982 (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right aux_sym_6713))

end aux_sym_7646
