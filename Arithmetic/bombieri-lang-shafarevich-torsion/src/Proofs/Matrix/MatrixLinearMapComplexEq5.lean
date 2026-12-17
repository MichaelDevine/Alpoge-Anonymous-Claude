import Proofs.Measure.MeasurableMeasureIntegral20

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace aux_sym_7646.aux_sym_8701

namespace AuxNs713

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : MatrixLinearMapComplexStruct n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : MatrixLinearMapComplexStruct n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.aux_sym_8744, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, aux_sym_10106⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω h_step_54887 => aux_sym_10106 Ω (hs s hO h_step_54887)⟩

theorem eq_of_complex_norm_lem_5 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : aux_sym_19 Z = a • aux_sym_19 X + aux_sym_19 Y) : G.aux_sym_1211 Z = a • G.aux_sym_1211 X + G.aux_sym_1211 Y := by
  unfold AuxNs3443.aux_sym_1211
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : aux_sym_9322 j ∘L aux_sym_19 Z = a • (aux_sym_9322 j ∘L aux_sym_19 X) + aux_sym_9322 j ∘L aux_sym_19 Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem aux_sym_6431 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : AuxNs1780 S) : P.T ∈ P.aux_sym_299 := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.aux_sym_299 := fun y hy => Algebra.subset_adjoin hy
  exact P.aux_sym_299.add_mem (h _ (by simp)) (P.aux_sym_299.smul_mem (P.aux_sym_299.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem aux_lem_3363 {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem complex_deriv_of_inner_prod_lem {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem aux_eq_lem_13620 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end AuxNs713

theorem aux_lem_14112 : AuxStruct228 → continuousDef_5 → complexDef_235 → complexDerivDef_25 → matrixLinearMapComplexDef_2 := by
  intro h v2 v3 aux_sym_5719 n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
  have hV := h.aux_sym_9435 n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, auxDef_10329 K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.aux_sym_3199 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have aux_sym_7719 : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, auxDef_10329 (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.aux_sym_3199 n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.aux_sym_918 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' aux_sym_7719 using aux_sym_7719
  have hp : ∀ t : O, auxDef_10329 K₀ (K t) (Φ t) (e t) ∧ auxDef_10329 (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, aux_sym_7719 t t.2⟩
  have aux_sym_8905 : ∀ t, (K t).P.auxDef_9438 := fun t => ((h.aux_sym_3143 n V G (Z t)).2 (K t)).1
  obtain ⟨h_step_39611, b₀, h_step_35887⟩ := (h.aux_sym_3143 n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.ComplexStruct K₀.P (e t) (e' t) := fun t ht =>
    (h.aux_sym_7320 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (aux_sym_7719 t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.AuxNs564 b) =>
    h.aux_sym_5200 (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.aux_sym_332 b b₀ (aux_sym_8905 t) h_step_39611 (iso t ht) fr h_step_35887
  have aux_sym_1211 := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.aux_sym_3143 n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).aux_sym_1211 (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := AuxNs713.aux_lem_3363 (fun v => (K t).aux_sym_1211 (μ t v)) fun a v w => by
        refine (h.AuxNs4719 n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (aux_sym_1211 t ht v).1 s x
        have h2 := (aux_sym_1211 t ht w).1 s x
        have h3 := AuxNs713.eq_of_complex_norm_lem_5 G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (auxDef_10385 (b t) ∘ₗ l t) v = auxDef_10385 (b t) ((K t).aux_sym_1211 (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  refine ⟨fun t => auxDef_10385 (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.aux_sym_332 := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
  have aux_sym_425 : ComplexInnerProdDerivStruct O (fun t => (K t).P) (fun t v => (K t).aux_sym_1211 (μ t v)) (fun t v => (K t).complexDef_100 (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, h_step_39611, fun t _ => aux_sym_8905 t, iso,
      fun t ht => h.aux_sym_2948 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (aux_sym_7719 t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (aux_sym_1211 t ht v).2.2.2.1, fun t ht v => (aux_sym_1211 t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have aux_sym_5201 := h.AuxNs6644 B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).aux_sym_1211 (μ t v))
    (fun t v => (K t).complexDef_100 (μ t v)) e e' K₀.aux_sym_332 b b₀ aux_sym_425 fr h_step_35887 (fun t => auxDef_10385 (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  refine AuxNs713.mono (h.aux_sym_10471 B n K₀.aux_sym_332 O _ _ _ _ aux_sym_5201) ?_
  rintro s hs x ⟨Ω, h_step_54887, rfl⟩
  have top := fun t (ht : t ∈ O) => h.AuxNs5476 n V G (Z t) (K t) (Ω t) (hm.top Ω h_step_54887 t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.AuxNs3085 (K t).S (K t).P (aux_sym_8905 t) _ (b t) (fr t ht)).2.2.1 _ (AuxNs713.aux_sym_6431 (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, AuxNs713.aux_eq_lem_13620] at h1
    exact h1.symm
  · have h_step_27837 : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := AuxNs713.complex_deriv_of_inner_prod_lem b₀ _ t ((aux_sym_5719 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω h_step_54887).differentiableAt h_step_27837)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem h_step_27837 fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end aux_sym_7646.aux_sym_8701
