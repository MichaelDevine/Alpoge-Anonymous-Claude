import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.CoreArithmeticNs1156ConvexMeasure464
import Proofs.ArtinGalois.ArtinGaloisNs2512IdealPrimeExists

set_option autoImplicit false
open MvPolynomial ProjectiveVarieties.D.CoreArithmeticNs1156

namespace ProjectiveVarieties.D

theorem polynomial_rings_eq_lem_6246 : CoreArithmeticStruct316 → IsMvpolyPolyAbsExistsPred6 → IsMvpolyPolyExistsPred130 := by
  classical
  intro _ h_step_hyp_2702 μ ι K _ _ _ s a ψ Γ T ac fg Y CoreArithmeticInjNs2 R h
  obtain ⟨U, s1, s2, witt_subspace_eq_lem_2272⟩ := SmoothHypersurfaces.ArtinGaloisNs2512.SchemesCurvesNs32 (Φ := fun P u => ∃ c : Finset Y, ∀ S, IsMvpolyPolyPropPred162 a ψ Γ T S → (∀ y ∈ S, CoreArithmeticInjNs2 y) → (∀ y ∈ S, ∀ Q ∈ P, aeval y Q = 0) →
    ∀ y ∈ S, aeval y u ≠ 0 → ∃ z ∈ c, R y z) fun E _ _ x t => by
      rcases h E x t with ⟨u, u0, k⟩ | ⟨p, τ, mvpoly_poly_le_of_submodule_lem, k⟩
      · exact ⟨u, u0, ∅, fun S _ pr sl y m n => (k y (sl y m) n (pr y m)).elim⟩
      obtain ⟨u₁, u₀, w, a0, a1, artin_galois_mem_lem_526⟩ := h_step_hyp_2702 μ ι K s a ψ Γ T ac fg E p x τ t mvpoly_poly_le_of_submodule_lem
      obtain ⟨u, u0, k⟩ := k u₀ w a1
      choose c hc using k
      refine ⟨u * (u₁ * u₀), by rw [map_mul]; exact mul_ne_zero u0 a0, artin_galois_mem_lem_526.toFinset.biUnion c, fun S o pr sl y m n => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at n
      obtain ⟨z, b, r⟩ := hc (fun i => aeval y (w i) / aeval y u₀) y (sl y m)
        (by rw [map_mul] at n ⊢; exact mul_ne_zero n.1 (right_ne_zero_of_mul n.2)) (pr y m) fun _ => rfl
      exact ⟨z, Finset.mem_biUnion.2 ⟨_, artin_galois_mem_lem_526.mem_toFinset.2 ⟨S, o, sl, y, m, n.2, fun _ => rfl⟩, b⟩, r⟩
  choose! c hc using s2
  refine ⟨s1.toFinset.biUnion c, fun S o pr => ?_⟩
  obtain ⟨y, m, -⟩ := o.2 ⊤ fun t _ => ValuationSubring.mem_top t
  obtain ⟨L, _, k, integrable_deriv_eq_of_cont_lem⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ K →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ K), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  have := ((k.comp C).charZero_iff (k.comp C).injective).1 inferInstance
  have e : ∀ Q : MvPolynomial ι ℚ, aeval (fun i => k (G a y (X i))) Q = k (G a y Q) := fun Q => DFunLike.congr_fun
    (ringHom_ext' (f := (aeval fun i => k (G a y (X i)) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom) (g := k.comp (G a y)) (RingHom.ext_rat _ _)
      fun i => aeval_X (R := ℚ) (fun i => k (G a y (X i))) i) Q
  obtain ⟨q, mvpolyPolyMvpolyDef_106, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := witt_subspace_eq_lem_2272 L fun i => k (G a y (X i))
  simp only [e, ne_eq, map_eq_zero_iff k integrable_deriv_eq_of_cont_lem] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨γ, g, n⟩ := not_forall₂.1 (mt (artin_galois_exists_lem_8 ac.dense) core_arithmetic_exists_lem_182)
  obtain ⟨z, b, r⟩ := hc q mvpolyPolyMvpolyDef_106 S o pr (fun y' m' Q u => ((o.1 y m).2 y' m').elim fun δ d =>
    (congrArg (aeval · Q) d).trans ((ev a y δ Q).symm.trans ((congrArg _ (witt_subspace_eq_lem_336 Q u)).trans (map_zero _)))) _ ((o.1 y m).1 γ g) ((ev a y _ _).symm.trans_ne n)
  exact ⟨_, (o.1 y m).1 γ g, z, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 mvpolyPolyMvpolyDef_106, b⟩, r⟩

end ProjectiveVarieties.D
