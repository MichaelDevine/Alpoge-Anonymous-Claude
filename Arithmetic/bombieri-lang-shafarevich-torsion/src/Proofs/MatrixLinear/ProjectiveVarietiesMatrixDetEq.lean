import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces Filter
namespace ProjectiveVarieties
namespace ArtinGaloisNs2546
variable {N c : ℕ} {J : Type} {G : J → MatrixLinearNs2040 N} {z : Fin N → ℂ}

theorem matrix_det_eq_lem_252 (h : ∀ j, eval z (G j) = 0) {f : MatrixLinearNs2040 N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem sum_ne_zero_of_abs_lem {f : MatrixLinearNs2040 N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem ideal_eventually_lem (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem core_arithmetic_eq_lem_300 (val_iff_lem_160 : IsMvpolyPolyExistsPred82) (matrix_linear_le_lem_2338 : IdealStruct78 c G) (hz : z ∈ cone_2 G) (f g : MatrixLinearNs2040 N) {y : (Fin N → ℂ) → ℂ} (matrix_linear_eq_lem_6810 : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[cone_2 G] z, eval w f = eval w g * y w) : ∃ u f' : MatrixLinearNs2040 N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := matrix_linear_le_lem_2338 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => matrix_det_eq_lem_252 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := val_iff_lem_160 N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 matrix_linear_eq_lem_6810 (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, sum_ne_zero_of_abs_lem n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (matrix_det_eq_lem_252 k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, ideal_eventually_lem ι b⟩

theorem prime_eventually_lem (lp : IsIdealPrimeIffPred2) (matrix_linear_le_lem_2338 : IdealStruct78 c G) (hz : z ∈ cone_2 G) :
    ∃ (P : Ideal (MatrixLinearNs2040 N)) (h : MatrixLinearNs2040 N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := matrix_linear_le_lem_2338 ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => matrix_det_eq_lem_252 hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (MatrixLinearNs2040 N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (ideal_eventually_lem ι (ht g (s g hg)))
end ArtinGaloisNs2546
open ArtinGaloisNs2546

theorem matrix_linear_eq_lem_8030 : IsDerivSumIffPred → IsIdealPrimeIffPred2 → IsMvpolyPolyExistsPred82 → IsIdealPrimeNormExistsPred → IsNormExistsPred20 := by
  intro _ lp val_iff_lem_160 polynomial_rings_mem_lem_312 N c k J _ G y B matrix_linear_le_lem_2338 ho IsMvpolyPolyCardExistsPred10 x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := prime_eventually_lem lp matrix_linear_le_lem_2338 hx
  have vp : ∀ w ∈ cone_2 G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (matrix_det_eq_lem_252 hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : MatrixLinearNs2040 N) ≠ 0 → w ∈ cone_2 G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, matrixLinearDef_936, fg⟩ := polynomial_rings_mem_lem_312 N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v core_arithmetic_eq_lem_15176 => sub v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2)⟩)
    fun w a b => IsMvpolyPolyCardExistsPred10 w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := core_arithmetic_eq_lem_300 val_iff_lem_160 matrix_linear_le_lem_2338 hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (sum_ne_zero_of_abs_lem h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have matrix_linear_le_lem_368 : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', h_eq_hyp_4660, m'⟩ := core_arithmetic_eq_lem_300 val_iff_lem_160 matrix_linear_le_lem_2338 hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (sum_ne_zero_of_abs_lem n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (matrix_linear_le_lem_368.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := matrix_det_eq_lem_252 d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact h_eq_hyp_4660 (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right matrixLinearDef_936))

end ProjectiveVarieties
