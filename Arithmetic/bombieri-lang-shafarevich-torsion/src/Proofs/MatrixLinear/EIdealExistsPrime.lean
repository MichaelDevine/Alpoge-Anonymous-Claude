import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs2768MatrixLinearEq
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Filter hiding map
namespace ProjectiveVarieties.E
open MatrixLinearNs2768

theorem MatrixLinearNs2768.ideal_exists_of_prime_lem (o : CoreArithmeticNs14) (wd : MvpolyPolyCardStruct76) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : IsArtinGaloisEventuallyPred8) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → CombinatoricsGraphNs8 N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : ComplexAnalyticNs74 n d a b (idealMatrixDetDef G)) : ∃ k, IsAbsExistsPred192 n a b k (complexAnalyticDef_134 (algebraMap _ ℂ) G) y := by
  have deriv_norm_integral_le_lem_2 := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g deriv_norm_integral_le_lem_2
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := o.idealMatrixDetDef s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (matrix_linear_le_lem_512 α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (core_arithmetic_ne_zero_lem_70 β)))
  obtain ⟨⟨-, matrix_linear_le_lem_2338, matrix_deriv_coeff_eq_lem⟩, sp, -⟩ := g.nice
  rw [← ge] at matrix_deriv_coeff_eq_lem sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 matrix_linear_le_lem_2338, matrix_deriv_coeff_eq_lem⟩
  obtain ⟨P, P', pp, on⟩ := matrix_linear_eq_of_mvpoly_poly_lem (S := {x | ArtinGaloisNs2186 (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S IsCoreArithmeticEqPred1338 hS using fun t : AlgebraicClosure K => prod_eq_lem_2 ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (IsCoreArithmeticEqPred1338 _).union (IsCoreArithmeticEqPred1338 _))
  obtain ⟨U, u0, hU⟩ := deriv_norm_integral_le_lem_2 _ fin
  obtain ⟨k, ⟨⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩, linear_recurrence_eq_lem_372⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : EffectiveForm.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, linear_recurrence_eq_lem_320, rfl⟩, ⟨e', linear_recurrence_eq_lem_500, _, linear_recurrence_eq_lem_486 ℂ _ _ (Set.image_subset_iff.2 fun t m => linear_recurrence_eq_lem_844 t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (linear_recurrence_eq_lem_372 (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ linear_recurrence_eq_lem_844 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (linear_recurrence_eq_lem_372 (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ linear_recurrence_eq_lem_844 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem MatrixLinearNs2768.ideal_prime_eq_zero_lem {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → CombinatoricsGraphNs8 N ℂ) (im : ∀ j, ArtinGaloisNs846 (artinGaloisDef_934 y) d (G j)) :
    ∃ G₀ : J → CombinatoricsGraphNs8 N (Subfield.closure (Set.range y)), complexAnalyticDef_134 (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem MatrixLinearNs2768.polynomial_rings_eq_lem_2166 (o : CoreArithmeticNs14) (wd : MvpolyPolyCardStruct76) (gi : IsArtinGaloisIffPred82) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : IsArtinGaloisEventuallyPred8) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → CombinatoricsGraphNs8 N ℂ)
    (ap : ∀ e, ConvexMeasureNs14 n d a b e G) (im : ∀ j, ArtinGaloisNs846 (artinGaloisDef_934 y) d (G j)) : ∃ k, IsAbsExistsPred192 n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := ideal_prime_eq_zero_lem y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.idealMatrixDetDef s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact ideal_exists_of_prime_lem o wd linear_recurrence_eq_zero_of_submodule_matrix_lem_4 y G₀ hG hn (((o.val_fld_1050 s N n d a b _ (idealMatrixDetDef G₀)).2 ℂ _).1 g)

theorem abs_eq_lem_176 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisEventuallyPred8 → CompleteVarieties IsAbelianHeightsEqPred1026 := by
  intro o e gi linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D
  unfold IsAbelianHeightsEqPred1026
  rcases Classical.em (∀ e, ConvexMeasureNs14 D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, ArtinGaloisNs846 (artinGaloisDef_934 D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := polynomial_rings_eq_lem_2166 o e.val_fld_1402 gi linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end ProjectiveVarieties.E
