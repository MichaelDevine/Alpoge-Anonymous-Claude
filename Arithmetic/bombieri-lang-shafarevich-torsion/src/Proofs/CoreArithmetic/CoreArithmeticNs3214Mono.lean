import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace CoreArithmeticNs370

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : MatrixStruct64 n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : MatrixStruct64 n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.matrixLinearDef_1292, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω h_step_hyp_61992 => core_arithmetic_eq_lem_23628 Ω (hs s hO h_step_hyp_61992)⟩

theorem core_arithmetic_eq_lem_1146 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : norm_sum_le_lem Z = a • norm_sum_le_lem X + norm_sum_le_lem Y) : G.sumDef_80 Z = a • G.sumDef_80 X + G.sumDef_80 Y := by
  unfold ConvexMeasureNs1070.sumDef_80
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Z = a • (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) + mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem core_arithmetic_mem_lem_746 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : MatrixLinearNs696 S) : P.T ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := fun y hy => Algebra.subset_adjoin hy
  exact P.mvpoly_poly_exists_of_ideal_prime_lem.add_mem (h _ (by simp)) (P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem (P.mvpoly_poly_exists_of_ideal_prime_lem.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem diff_deriv_eq_lem_8 {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem diff_eq_lem_66 {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem core_arithmetic_eq_lem_21162 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end CoreArithmeticNs370

theorem core_arithmetic_eq_lem_10890 : CoreArithmeticNs2628 → IsContEqPred2 → IsConvexMeasureMemPred6 → IsDiffOnDiffMemPred2 → IsMatrixAbsExistsPred2 := by
  intro h v2 v3 matrix_linear_le_lem_1238 n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
  have hV := h.PolynomialRingsNs1990 n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, IsConvexMeasureMemPred8 K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomial n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have matrix_linear_eq_zero_lem_1192 : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, IsConvexMeasureMemPred8 (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomial n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.PolynomialRingsNs244 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' matrix_linear_eq_zero_lem_1192 using matrix_linear_eq_zero_lem_1192
  have hp : ∀ t : O, IsConvexMeasureMemPred8 K₀ (K t) (Φ t) (e t) ∧ IsConvexMeasureMemPred8 (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, matrix_linear_eq_zero_lem_1192 t t.2⟩
  have core_arithmetic_ne_zero_lem_632 : ∀ t, (K t).P.IsMatrixLinearExistsPred410 := fun t => ((h.IsMvpolyPolyIdealExistsPred44 n V G (Z t)).2 (K t)).1
  obtain ⟨h_step_hyp_44872, b₀, h_step_hyp_40608⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.MatrixLinearStruct14 K₀.P (e t) (e' t) := fun t ht =>
    (h.MatrixLinearNs1854 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (matrix_linear_eq_zero_lem_1192 t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.IsFrame b) =>
    h.MatrixLinearNs1352 (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.artinGaloisDef_56 b b₀ (core_arithmetic_ne_zero_lem_632 t) h_step_hyp_44872 (iso t ht) fr h_step_hyp_40608
  have sumDef_80 := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).sumDef_80 (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := CoreArithmeticNs370.diff_deriv_eq_lem_8 (fun v => (K t).sumDef_80 (μ t v)) fun a v w => by
        refine (h.CoreArithmeticNs2762 n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (sumDef_80 t ht v).1 s x
        have h2 := (sumDef_80 t ht w).1 s x
        have h3 := CoreArithmeticNs370.core_arithmetic_eq_lem_1146 G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (matrixLinearDef_1188 (b t) ∘ₗ l t) v = matrixLinearDef_1188 (b t) ((K t).sumDef_80 (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  refine ⟨fun t => matrixLinearDef_1188 (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.artinGaloisDef_56 := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
  have lin_indep_exists_lem : MatrixLinearStruct86 O (fun t => (K t).P) (fun t v => (K t).sumDef_80 (μ t v)) (fun t v => (K t).sumDef_116 (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, h_step_hyp_44872, fun t _ => core_arithmetic_ne_zero_lem_632 t, iso,
      fun t ht => h.CoreArithmeticNs1156 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (matrix_linear_eq_zero_lem_1192 t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (sumDef_80 t ht v).2.2.2.1, fun t ht v => (sumDef_80 t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have convex_measure_exists_lem_240 := h.PolynomialRingsNs2256 B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).sumDef_80 (μ t v))
    (fun t v => (K t).sumDef_116 (μ t v)) e e' K₀.artinGaloisDef_56 b b₀ lin_indep_exists_lem fr h_step_hyp_40608 (fun t => matrixLinearDef_1188 (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  refine CoreArithmeticNs370.mono (h.PolynomialRingsNs2220 B n K₀.artinGaloisDef_56 O _ _ _ _ convex_measure_exists_lem_240) ?_
  rintro s hs x ⟨Ω, h_step_hyp_61992, rfl⟩
  have top := fun t (ht : t ∈ O) => h.ConvexMeasureNs1752 n V G (Z t) (K t) (Ω t) (hm.top Ω h_step_hyp_61992 t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.MatrixLinearNs1214 (K t).S (K t).P (core_arithmetic_ne_zero_lem_632 t) _ (b t) (fr t ht)).2.2.1 _ (CoreArithmeticNs370.core_arithmetic_mem_lem_746 (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, CoreArithmeticNs370.core_arithmetic_eq_lem_21162] at h1
    exact h1.symm
  · have h_eq_hyp_4800 : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := CoreArithmeticNs370.diff_eq_lem_66 b₀ _ t ((matrix_linear_le_lem_1238 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω h_step_hyp_61992).differentiableAt h_eq_hyp_4800)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem h_eq_hyp_4800 fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end ProjectiveVarieties.CoreArithmeticNs3214
