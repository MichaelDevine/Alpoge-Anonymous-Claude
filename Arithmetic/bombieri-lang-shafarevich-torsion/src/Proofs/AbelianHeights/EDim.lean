import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.AbelianHeights.EffectiveFormAbelianHeightsLe
import Proofs.PolynomialRings.EffectiveFormCardLeMatrix
import Proofs.AbelianHeights.AbelianHeightsNs516TensorLiouville2

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

theorem AbelianHeightsNs474.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : IsModel n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem mono_eq_lem_102 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsPrimeSpectrumIdealNormIdealExistsPred36 → ∀ ok, (∀ b r, Monotone (ok b r)) → IsDiscrFinrankCoeffExistsPred2 ok → IsPrimeSpectrumLogHeightIdealIffPred ok := by
  intro o polynomial_rings_exists_lem_684 ⟨cg, convex_measure_eq_lem_6468, h₁⟩ ok mvpolyPolyDef_182 ⟨cm, km, h₂⟩
  have B := o.toCoreArithmeticStruct302
  have convexMeasureDef_662 := o.val_fld_1050
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((polynomial_rings_exists_lem_684.val_fld_2690 f g).2 h h').1
  obtain ⟨τ, h_step_hyp_13470, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((polynomial_rings_exists_lem_684.val_fld_2690 _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp h_step_hyp_13470) (km.comp h_step_hyp_13470)) (ad (convex_measure_eq_lem_6468.comp h_step_hyp_13470) (convex_measure_eq_lem_6468.comp h_step_hyp_13470))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln matrixLinearDef_1292 => ?_⟩
  obtain ⟨P0, D1, matrixLinearDef_900⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  have h_eq_hyp_7516 := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [SmoothHypersurfaces.EffectiveCase.cond_2, ← matrixLinearDef_900]
  rcases o.val_fld_4302 N n d a b K I a0 h ln with z | ⟨s, hs, F, matrixLinearDef_936, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) h_eq_hyp_7516)
  have s1 : _ ≤ (σ + 1) ^ σ := (PolynomialRingsNs1746.card_le_of_matrix_lem_2 N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := AbelianHeightsNs474.dim h
  have witt_subspace_eq_lem_2272 := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 matrixLinearDef_936 S h matrixLinearDef_1292
  obtain ⟨g1, e1⟩ := ((convexMeasureDef_662 s N n d a b K F).1 matrixLinearDef_936).1 g
  obtain ⟨g2, e2⟩ := ((convexMeasureDef_662 s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (mvpolyPolyDef_182 _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨coreArithmeticDef_2204, matrix_linear_eq_lem_9940⟩ := ((convexMeasureDef_662 s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at matrix_linear_eq_lem_9940
  obtain ⟨e, -, he⟩ := (B.mvpoly_poly_log_height_le_lem_8 s N d).1
  refine ⟨g * g', Set.range (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 g'.val (C (u : K) * matrixSumMatrixDef_20 g.val F))), fun f => by rw [← matrix_linear_eq_lem_9940]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨coreArithmeticDef_2204.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := AbelianHeightsNs376.abelian_heights_le_lem_14 polynomial_rings_exists_lem_684.val_fld_5762 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (polynomial_rings_exists_lem_684.val_fld_5762 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.val_fld_6696 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end ProjectiveVarieties.E
