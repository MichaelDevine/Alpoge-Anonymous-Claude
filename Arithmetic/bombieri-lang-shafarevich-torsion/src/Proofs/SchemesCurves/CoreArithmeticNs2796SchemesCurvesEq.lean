import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.SchemesCurves.TAbsIff32
import Proofs.MatrixLinear.JMatrixExistsPred230
import Proofs.SchemesCurves.CoreArithmeticNs2796ArtinGalois1672
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEqPart2

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem schemes_curves_eq_lem_3554 {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : CoreArithmeticNs2664 A e} (h : IsOfFinAddOrder Q) :
    val_lt_lem_128 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := artin_galois_eq_lem_10586 (schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl m₀.ne' q
  exact SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext k) _ _ rfl P

theorem SchemesCurvesNs116.tor (h : SchemesCurvesNs116 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ CoreArithmeticNs1946 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem SchemesCurvesNs116.schemes_curves_prop_lem_1470 (h : SchemesCurvesNs116 A Ω j) {c : ℂ} {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers} (m : MatrixLinearNs1644 e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : val_lt_lem_128 A (fun z _ => k z) (j a) = j a') :
    PolynomialRingsNs922.IsPolynomialRingsExistsPred456 (σ ∘ abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω a)) (abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, idealDef_134⟩ := witt_subspace_iff_lem_84 s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨q, hq⟩ := h.IsCombinatoricsGraphNePred (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (suppCoeffDef 4 Ω b i)) ≠ 0 := (schemes_curves_eq_lem_2880 (witt_subspace_eq_lem_3548 s) σ).ne
  have key : ∀ i l, q (P a') i * abelianHeightsDef_556 4 Ω (P a') l = q (P a') l * abelianHeightsDef_556 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealDef_134.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (abs_eq_lem_938 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 r
    obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
    obtain ⟨d, hd⟩ := w _ _ (schemes_curves_eq_lem_3554 k (h.tor n1 (schemes_curves_iff_lem_218.2 polynomial_rings_not_lem_24))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, suppCoeffDef 4 Ω (linear_recurrence_eq_of_computable_lem b) i = c * e (polynomialRingsDef_1212 4 ε θ b i) := fun i => by
      rw [← SchemesCurvesNs448.witt_subspace_eq_lem_2528, PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, m.ex, m.mvpolyPolyDef_720, mul_left_comm]
    have v' := s.complex_analytic_eq_lem_190 4 (linear_recurrence_eq_of_computable_lem b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (idealDef_134.ne (P a'))
  replace hl : abelianHeightsDef_556 4 Ω (P a') l ≠ 0 := hl
  have v' := s.complex_analytic_eq_lem_190 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)
  have E : σ ∘ abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω a) =
      (d * q (P a') l / (σ x * abelianHeightsDef_556 4 Ω (P a') l)) • abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination abelianHeightsDef_556 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => idealDef_134.ne (convex_measure_exists_lem_240 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem SchemesCurvesNs116.sum_eq_lem_4 (h : SchemesCurvesNs116 A Ω j) (h' : SchemesCurvesNs116 B Ω' j') {c : ℂ} {θ : PolynomialRingsStruct384 (Fin g') → AlgebraicNumbers} (m : MatrixLinearNs1644 e Ω' c ε θ)
    {f : CoreArithmeticNs2664 A e →+ CoreArithmeticNs2664 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', convex_measure_exists_lem_240 Ω' a' = N *ᵥ convex_measure_exists_lem_240 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (val_lt_lem_128 A (fun z _ => k z) Q) = val_lt_lem_128 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_eq_hyp_7516, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := h'.sg.polynomial_rings_prop_lem_1754
  obtain ⟨Λ, l1, idealDef_134⟩ := witt_subspace_iff_lem_84 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : CoreArithmeticNs1462.CoreArithmeticNs2300.CoreArithmeticNs40 p (abelianHeightsDef_556 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, idealDef_134.diff, idealDef_134.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, abs_exists_lem_308 idealDef_134 e, e⟩⟩
      (idealDef_134.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, idealDef_134.core_arithmetic_eq_lem_19028,
    idealDef_134.matrix_linear_exists_lem_198.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have core_arithmetic_eq_zero_lem_70 : ∀ a, p (P' a) = 0 ↔ a ∈ CoreArithmeticNs1946 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : CoreArithmeticNs2664 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.combinatorics_graph_eq_lem_462)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (core_arithmetic_eq_zero_lem_70 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have matrix_le_lem_204 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.combinatorics_graph_eq_lem_462 R
    rw [← map_nsmul, hn a ((core_arithmetic_eq_zero_lem_70 a).1 ((hκ a).symm.trans z))]
  have matrix_linear_eq_zero_lem_412 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.combinatorics_graph_eq_lem_462 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (val_lt_lem_128 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv matrix_linear_eq_zero_lem_412)
      ⟨κ.comp (val_lt_lem_128 B fun z _ => k z), fun R z => (congrArg κ (schemes_curves_eq_lem_3554 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, matrix_le_lem_204 R z⟩))).trans z⟩⟩
  have sp := (schemes_curves_eq_lem_1756 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_eq_hyp_7516.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := SchemesCurvesNs450.matrix_eq_of_submodule_lem_2 hu sp em em kf (artin_galois_eq_lem_5448 fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.combinatorics_graph_eq_lem_462 (val_lt_lem_128 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.schemes_curves_prop_lem_1470 m k q.symm
    obtain ⟨y, sumDef_200, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 sumDef_200, by rw [e1, e2, smul_smul]⟩
  have z := SchemesCurvesNs450.schemes_curves_eq_zero_of_submodule_lem sp em.norm_exists_of_closed_lem (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (schemes_curves_eq_lem_3554 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, schemes_curves_eq_lem_3554 k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.combinatorics_graph_eq_lem_462 Q
  obtain ⟨x, hx⟩ := hu.surj (val_lt_lem_128 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := matrix_le_lem_204 _ this
  simp only [smul_sub, ← map_nsmul, J.matrix_linear_eq_lem_13054 n0] at this
  exact (sub_eq_zero.1 this).symm

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
