import Proofs.General.AuxModule38
import Proofs.Scheme.SchemeNumberFieldMatrix6
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero

namespace AuxNs4304

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Filter Topology aux_sym_5167.aux_sym_6953 AlgebraicGeometry

theorem aux_lem_712 : intermediateFieldNumberFieldMatrixDef_7 := by
  intro M hM h_step_21241 K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy aux_sym_6437 c
  obtain ⟨e, he⟩ : ∃ e : aux_sym_4014 →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L aux_sym_4014 := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L aux_sym_4014 := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K aux_sym_4014) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : RingHomComplexDerivStruct (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : aux_sym_4990 Ω := s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let j : V (Fin A.dim) →+ AuxStruct232 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ aux_sym_5201 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (aux_sym_5846 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, complex_eq_of_matrix_lem_102 Ω (Sum.elim l.1 l.2)⟩)
  have tr : aux_sym_1065 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← complex_eq_of_matrix_lem_102, ← hP] at q
    exact aux_iff_lem_303.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (aux_iff_lem_303.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := aux_ne_zero_lem_1154 s (aux_sym_5276 hM)
  have diff := complex_deriv_lem_25 (M := M) s
  obtain ⟨n, a, O, f, h_step_47882, h⟩ := sum_le_of_number_field_ring_hom_lem x i ((diff c).comp T.symm.differentiable)
    ((diff (aux_sym_5276 hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = aux_sym_5276 hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((aux_sym_3667 M Ω · (aux_sym_5276 hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : aux_sym_4629 B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e hσ
        obtain ⟨Q, rfl⟩ := eq_of_ring_hom_alg_hom_lem_50 (aux_lem_16877 aux_sym_1701.aux_sym_199) rfl (by positivity) o
        exact ((aux_sym_4831.eq_of_ring_hom_lem_227 rfl _ _ (ring_hom_alg_hom_eq_lem_28 hσ) Q).trans (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from aux_sym_6437 (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (injective_of_ring_hom_lem_3 B e rfl (((aux_sym_3628.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := complex_eq_of_ring_hom_lem_5 g₀ s hM.ne' (.trans (by decide) h_step_21241) hy
      obtain ⟨phase, k⟩ := eq_of_number_field_lem_28 tr principal hM.ne' h_step_21241 (eq_of_number_field_ring_hom_lem_5 g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (h_step_21241.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (AuxNs372.aux_sym_3628.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, aux_sym_6518, hκ⟩ := complex_ne_zero_lem_57 (M := M) s ((M : ℝ) • b)
      have v (c) : aux_sym_3667 M Ω z c = κ * complexDef_561 c * aux_sym_317 M Ω b c := by
        rw [AuxNs2092.K.aux_sym_317, ← aux_eq_lem_13289 s, ← hκ, complex_eq_lem_304, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (aux_lem_1779 s (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) hM.ne').2
        (aux_sym_5201 Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.aux_eq_lem_3278, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ aux_sym_6518, mul_left_comm (complexDef_561 _), mul_div_mul_left _ _ (aux_sym_6445.aux_ne_zero_lem_866 _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (aux_sym_3628.aux_decl_92 (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | aux_sym_3667 M Ω z (aux_sym_5276 hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ aux_sym_3628.aux_decl_92 (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, h_step_47882, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.aux_sym_5811 O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ aux_sym_3667 M Ω z (aux_sym_5276 hM) ≠ 0 := by
      by_contra! q
      exact ne ((MvpolyComplexNs4.aux_sym_5950 isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((frequently_nhds_le_of_complex_lem_3 x (h_step_47882.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (aux_sym_5276 hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [matrixComplexDef_113, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end AuxNs4304
