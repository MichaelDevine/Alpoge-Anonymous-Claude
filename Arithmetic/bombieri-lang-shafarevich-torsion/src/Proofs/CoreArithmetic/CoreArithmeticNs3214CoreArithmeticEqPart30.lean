import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs3214Mono

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_10652 : CoreArithmeticNs2628 → IsContEqPred2 → IsConvexMeasureMemPred6 → IsMatrixAbsExistsPred2 → IsMatrixLinearMemPred52 := by
  intro h v2 v3 h_step_hyp_15438 n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ h_step_hyp_43484 v₀
  classical
  obtain ⟨K₀⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, ArtinGaloisNs80 G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.IsMvpolyPolyIdealExistsPred44 n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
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
  obtain rfl : r = K₀.artinGaloisDef_56 := (tr t₀ ht₀ r b₁ h_step_hyp_43484).1
  have hb : ∀ t, ∃ b : Fin K₀.artinGaloisDef_56 → Completion (K t).S, t ∈ O → (K t).P.IsFrame b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).artinGaloisDef_56 = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.artinGaloisDef_56 → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.IsFrame (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact h_step_hyp_43484
    · rw [Function.update_of_ne q]
      exact fr' t ht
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
  have w := convex_measure_exists_lem_240.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end ProjectiveVarieties.CoreArithmeticNs3214
