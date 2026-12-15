import Proofs.ComplexAnalytic.ConvexMeasureNs386ContMem20
import Proofs.ComplexAnalytic.ScCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex MvPolynomial PureShimura MixedShimura MixedShimura.ConvexMeasureNs386 CoreArithmeticNs3622
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)

theorem core_arithmetic_le_lem_5514 {σ τ : Type} {h : MvPolynomial σ ℂ} {ψ : (σ → ℂ) → τ → ℂ}
    (H : ∀ o, ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * ψ z o) (P : MvPolynomial τ ℂ) :
    ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * eval (ψ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ => by simp⟩
  | add p q a b =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a b
    exact ⟨N + N', R * h ^ N' + R' * h ^ N, fun z n => by simp only [map_add, map_mul, map_pow, a z n, b z n]; ring⟩
  | mul_X p o a =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a (H o)
    exact ⟨N + N', R * R', fun z n => by simp only [map_mul, eval_X, a z n, b z n]; ring⟩
theorem matrixLinearDef_440 (convexMeasureDef_320 : IsMatrixExistsPred116) {g r M k : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {Θ : B.P r → κ → ℂ} {W G Φ π c₀ 𝒰 p} {U : ComplexAnalyticNs6.MatrixLinearNs1134 G (Option κ)}
    (artinGaloisDef_1108 : MatrixLinearNs556 M W G Φ π) (c0 : c₀ ∈ 𝒰) (m : p ∈ W) (core_arithmetic_eq_lem_16174 : p ∈ absProdDef (B.X r) Θ 𝒰) (matrix_linear_le_lem_2040 : U.Ω = G.X ∩ Φ ⁻¹' absProdDef (B.X r) Θ 𝒰)
    (polynomial_rings_le_lem_1078 : U.x = fun v => cardProdDef Θ c₀ 𝒰 (Φ v)) (core_arithmetic_le_lem_1400 : U.Ω.Nonempty → ∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P) (core_arithmetic_le_lem_2942 : IsPreconnected U.Ω)
    (h_analytic_hyp_36 : ∀ c, AnalyticOnNhd ℂ (fun v => Θ (Φ v) c) G.X) {u : B.P r → ℂ} (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X)
    (h1 : ∀ x ∈ W, ∀ x' ∈ W, ∀ s : ℂ, Θ x' = s • Θ x → u x' = s ^ k * u x) (h2 : ∃ C : ℝ, ∀ x ∈ W, ‖u x‖ ≤ C * ‖Θ x‖ ^ k)
    {𝒢 : Set (κ ⊕ Unit → ℂ)} (hG : ∀ {z}, z ∈ 𝒢 ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ W, z = Sum.elim (s • Θ x) fun _ => s ^ k * u x) :
    (vanishingIdeal ℂ 𝒢).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ 𝒢), eval (z ∘ Sum.inl) (∏ c ∈ 𝒰, X c) ≠ 0 → z ∈ 𝒢 := by
  classical
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => artinGaloisDef_1108.im.1.le ⟨v, m, rfl⟩
  refine ⟨⟨(Ideal.ne_top_iff_one _).2 fun z => one_ne_zero ((map_one _).symm.trans (z _ (hG.2 ⟨1, one_ne_zero, p, m, rfl⟩))),
    fun {P Q} z => by_contra fun n => ?_⟩, fun z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
  · let j := fun w : ℂ × ComplexAnalyticNs6.complexAnalyticDef_90 G => Sum.elim (exp w.1 • Θ (Φ w.2)) fun _ : Unit => exp w.1 ^ k * u (Φ w.2)
    have mvpolyPolyDef_950 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (j w) P) (Set.univ ×ˢ G.X) := fun P w m => OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 (analyticAt_pi_iff.2 (Sum.rec
      (fun c => analyticAt_fst.cexp.mul ((h_analytic_hyp_36 c _ m.2).comp analyticAt_snd)) fun _ =>
        (analyticAt_fst.cexp.pow k).mul ((matrix_linear_eq_lem_6810 _ m.2).comp analyticAt_snd))) P
    have core_arithmetic_eq_lem_9840 : ∀ P ∉ vanishingIdeal ℂ 𝒢, ∃ w ∈ Set.univ ×ˢ G.X, eval (j w) P ≠ 0 := fun P n => by_contra fun c => n fun z i₀ => by
      obtain ⟨s, s0, x, i₁, rfl⟩ := hG.1 i₀
      obtain ⟨v, i, rfl⟩ := artinGaloisDef_1108.im.1.ge i₁
      exact not_not.1 fun e => c ⟨(log s, v), ⟨trivial, i⟩, by simp only [j, exp_log s0]; exact e⟩
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := Sc.IsCoreArithmeticEqPred2 (isOpen_univ.prod G.op) (convex_univ.prod artinGaloisDef_1108.convex_eq_lem_2).isPreconnected (mvpolyPolyDef_950 P) (mvpolyPolyDef_950 Q)
      (core_arithmetic_eq_lem_9840 P (not_or.1 n).1) (core_arithmetic_eq_lem_9840 Q (not_or.1 n).2)
    exact complexAnalyticDef_38 ((map_mul _ _ _).symm.trans (z _ (hG.2 ⟨_, exp_ne_zero _, _, i _ abelianHeightsDef_260.2, rfl⟩)))
  have n := fun v (m : v ∈ U.Ω) => Finset.prod_ne_zero_iff.1 (matrix_linear_le_lem_2040.le m).2.2 _ c0
  let ψ := fun (z : _ ⊕ Unit → ℂ) (o : Option (Option _)) => o.elim (z (.inr ()) / z (.inl c₀) ^ k) (cardProdDef (· ∘ Sum.inl) c₀ 𝒰 z)
  have p1 : ∀ v ∈ U.Ω, ∀ s : ℂ, s ≠ 0 → ψ (Sum.elim (s • Θ (Φ v)) fun _ => s ^ k * u (Φ v)) =
      fun o => o.elim (u (Φ v) / Θ (Φ v) c₀ ^ k) (U.x v) := fun v m s s0 => funext fun o => by
    rcases o with _ | _ | c <;> simp [ψ, polynomial_rings_le_lem_1078, cardProdDef, MatrixLinearNs2372.F.linear_recurrence_le_lem, mul_pow, Finset.prod_mul_distrib, mul_div_mul_left, s0]
  have p2 : ∀ v ∈ U.Ω, ∀ w : _ → ℂ, w c₀ ≠ 0 → (∀ c, U.x v (some c) = w c / w c₀) → w = (w c₀ / Θ (Φ v) c₀) • Θ (Φ v) :=
    fun v m w polynomial_rings_lt_lem_158 e => funext fun c => by
      have := e c
      simp only [polynomial_rings_le_lem_1078, cardProdDef, Option.elim, MatrixLinearNs2372.F.linear_recurrence_le_lem, eq_div_iff polynomial_rings_lt_lem_158] at this
      rw [← this, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨P, zc⟩ := core_arithmetic_le_lem_1400 (let ⟨v, i, e⟩ := artinGaloisDef_1108.im.1.ge m; ⟨v, matrix_linear_le_lem_2040.ge ⟨i, e.symm.subst (motive := (· ∈ _)) core_arithmetic_eq_lem_16174⟩⟩)
  obtain ⟨U', -, u1, core_arithmetic_eq_lem_20322, P', -, wittMvpolyPolyDef_84⟩ := convexMeasureDef_320 G _ U P U.Γ (fun v => u (Φ v) / Θ (Φ v) c₀ ^ k) zc core_arithmetic_le_lem_2942 le_rfl
    (by rw [Subgroup.subgroupOf_self]; infer_instance) (fun v m => (matrix_linear_eq_lem_6810 v (matrix_linear_le_lem_2040.le m).1).div ((h_analytic_hyp_36 _ v (matrix_linear_le_lem_2040.le m).1).pow k) (pow_ne_zero _ (n v m)))
    (fun γ j v m => by
      obtain ⟨m', e⟩ := U.schemes_curves_eq_lem_248 γ j v m
      simp only [h1 _ (i _ (matrix_linear_le_lem_2040.le m).1) _ (i _ (matrix_linear_le_lem_2040.le m').1) _ (p2 v m _ (n _ m') fun c => by rw [← e, polynomial_rings_le_lem_1078]; rfl), div_pow]
      field_simp [n v m, n _ m']) fun β ⟨_, mvpoly_poly_eq_lem_1986, C, polynomial_rings_eq_lem_4406⟩ => by
      obtain ⟨K, hK⟩ := h2
      refine norm_iff_lem_88.1 (combinatorics_graph_le_lem_722 ((ex matrix_linear_le_lem_32).smul_mem (pow_mem (norm_abs_le_of_exp_lem (F := fun s => (‖U.x (β s)‖ : ℂ)) fun s _ j => by
        simpa using polynomial_rings_eq_lem_4406 s j) k) (K : ℂ)) fun s _ j => ?_)
      have m := mvpoly_poly_eq_lem_1986 j
      have n1 := norm_pos_iff.2 (n _ m)
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity), Pi.smul_apply, norm_smul, Pi.pow_apply, norm_pow, norm_real, norm_real, norm_norm,
        mul_assoc, ← mul_pow]
      refine (hK _ (i _ (matrix_linear_le_lem_2040.le m).1)).trans (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _)
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_) k) (by positivity) (norm_nonneg _))
      rw [← div_le_iff₀ n1, ← norm_div]
      exact polynomial_rings_le_lem_1078 ▸ norm_le_pi_norm (cardProdDef Θ c₀ 𝒰 (Φ (β s))) (some c)
  rw [u1, core_arithmetic_eq_lem_20322] at wittMvpolyPolyDef_84
  have ev : ∀ z : _ ⊕ Unit → ℂ, eval z (rename Sum.inl (∏ c ∈ 𝒰, X c)) = ∏ c ∈ 𝒰, z (.inl c) := fun z => by simp
  replace matrix_linear_ne_zero_lem_38 : ∏ c ∈ 𝒰, z (.inl c) ≠ 0 := by simpa only [map_prod, eval_X, Function.comp] using matrix_linear_ne_zero_lem_38
  have z0 := Finset.prod_ne_zero_iff.1 matrix_linear_ne_zero_lem_38 _ c0
  obtain ⟨v, m, e⟩ := (Set.ext_iff.1 wittMvpolyPolyDef_84 (ψ z)).1 fun R j => by
    obtain ⟨N, R', e⟩ := core_arithmetic_le_lem_5514 (h := rename Sum.inl (∏ c ∈ 𝒰, X c)) (ψ := ψ) (fun o => by
      simp only [ev]
      have n0 := fun (z : κ ⊕ Unit → ℂ) (n : ∏ c ∈ 𝒰, z (.inl c) ≠ 0) => Finset.prod_ne_zero_iff.1 n _ c0
      rcases o with _ | _ | c
      · exact ⟨k, X (.inr ()) * (∏ c ∈ 𝒰.erase c₀, X (.inl c)) ^ k, fun z n => by
          simp only [map_mul, map_pow, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0, ψ, Option.elim, mul_pow]
          field_simp [n0 z n]⟩
      · exact ⟨1, X (.inl c₀) ^ 𝒰.card, fun z n => by rw [pow_one, map_pow, eval_X]; exact (mul_div_cancel₀ _ n).symm⟩
      · exact ⟨1, X (.inl c) * ∏ c ∈ 𝒰.erase c₀, X (.inl c), fun z n => by
          change _ = _ * (z (.inl c) / z (.inl c₀))
          simp only [map_mul, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0]
          field_simp [n0 z n]⟩) R
    have : eval z (rename Sum.inl (∏ c ∈ 𝒰, X c) * R') = 0 := matrix_linear_mem_lem_1776 _ fun w i₀ => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      obtain ⟨s, s0, x, i, rfl⟩ := hG.1 i₀
      obtain ⟨v, i', rfl⟩ := artinGaloisDef_1108.im.1.ge i
      have m := matrix_linear_le_lem_2040.ge ⟨i', artinGaloisDef_1108.im.2 i, fun z => n ((ev _).trans (by simp [Finset.prod_mul_distrib, z]))⟩
      exact (e _ n).trans (mul_eq_zero_of_right _ ((Set.ext_iff.1 wittMvpolyPolyDef_84 _).2 ⟨v, m, (p1 v m s s0).symm⟩ R j))))
    rw [map_mul, e z ((ev z).trans_ne matrix_linear_ne_zero_lem_38), ev] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left matrix_linear_ne_zero_lem_38)).resolve_left (pow_ne_zero _ matrix_linear_ne_zero_lem_38)
  refine hG.2 ⟨_, div_ne_zero z0 (n v m), _, i v (matrix_linear_le_lem_2040.le m).1, funext (Sum.rec
    (congrFun (p2 v m (z ∘ Sum.inl) z0 fun c => congrFun e (some (some c)))) fun _ => ?_)⟩
  have := (eq_div_iff (pow_ne_zero k z0)).1 (congrFun e none)
  exact this.symm.trans (by simp only [Option.elim, Sum.elim_inr]; ring)
end MixedShimuraBounds.ArtinGaloisNs78
