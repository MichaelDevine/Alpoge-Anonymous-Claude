import Proofs.SchemesCurves.SchemesCurvesNs558PolynomialRings22

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Polynomial CategoryTheory AlgebraicGeometry SmoothCurve
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs558
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem polynomial_rings_prop_lem_1754 (M : SchemesCurvesPointsNs L) {U : M.X.Opens} {A : Subring L} (h : M.IsChart U A) : ∃ e : Γ(M.X, U) ≃+* A,
    ∀ a, (e a).1 = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A fun a =>
    h.2.2.1.le ⟨_, ⟨_, a, rfl⟩, rfl⟩) ⟨fun a b e => germ_injective_of_isIntegral M.X _ h.2.1
      (M.ι.injective (congrArg Subtype.val e)), fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := h.2.2.1.ge x.2
  exact ⟨a, Subtype.ext e⟩

theorem artin_galois_mem_lem_720 {C : Subring L} {x y : L} (hx : x ∈ C) (hy : y ∈ C) {p : K[X][Y]}
    (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C) : aevalAeval x y p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  exact mul_mem (sum_mem fun j _ => by rw [Algebra.smul_def]; exact mul_mem (hp i j) (pow_mem hx j)) (pow_mem hy i)

variable {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ} {A : MatrixLinearNs52 Q d k} (S : Space2 A)

theorem abs_exists_of_matrix_lem_2 [CharZero K] (h : MatrixLinearNs88) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool} {c : ComplexAnalyticNs64 K L m}
    (hc : c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b) : ∃ O ≤ S.U j b, S.X.IsChart O (c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨e, g, z, u, -⟩ := (A.good j hj).artin_galois_eq_lem_7100 b c hc
  have φ : c.φ ∈ (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b := e ▸ ((A.good j hj).mem b).2
  obtain ⟨O, le, hO⟩ := ((h L).2 S.X).1 _ _ ((S.artin_galois_eq_lem_7100 j hj).2.1 b) (c.val c.h)
    (artin_galois_mem_lem_720 φ z fun i i' => core_arithmetic_iff_lem_466 (g.coeff i i').2) g.ne
  refine ⟨O, le, ?_⟩
  convert hO using 1
  refine le_antisymm (ideal_eventually_lem.2 ⟨fun a ha => Subring.subset_closure (.inr (core_arithmetic_iff_lem_466 ha)), ?_⟩)
    (Subring.closure_le.2 (Set.insert_subset (witt_subspace_mem_lem_370 (by simp))
      (ideal_eventually_lem.2 ⟨fun a ha => core_arithmetic_iff_lem_466 ha, Set.range_subset_iff.2 u⟩)))
  rintro _ (rfl | rfl | rfl)
  exacts [Subring.subset_closure (.inr φ), Subring.subset_closure (.inr z), Subring.subset_closure (.inl rfl)]

theorem scheme_eq_lem_202 {O : S.X.X.Opens} {V : S.T.X.Opens} (le : O ≤ S.π ⁻¹ᵁ V) {y : S.X.X} (hy : y ∈ O)
    (h : genericPoint S.X.X ∈ O) (h' : genericPoint S.T.X ∈ V) (x : Γ(S.T.X, V)) :
    S.X.ι (S.X.X.presheaf.germ O _ h (S.π.appLE V O le x)) =
      algebraMap K L (S.T.ι (S.T.X.presheaf.germ V _ h' x)) := by
  rw [← AbelianHeightsStateNs.SchemesCurvesNs606.schemes_curves_eq_lem_2740 (show S.π y ∈ V from le hy), ← S.compat,
    ← AbelianHeightsStateNs.SchemesCurvesNs606.schemes_curves_eq_lem_2740 hy, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

def mvpolyPolyIdealDef_2 : S.X.X.IdealSheafData := ⨅ j, core_arithmetic_eq_lem_306 S.X.ι (Q j).1

theorem ideal_ne_zero_lem_16 [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : IsAbsExistsPred186) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool}
    {c : ComplexAnalyticNs64 K L m} (hc : c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b) {O : S.X.X.Opens} (le : O ≤ S.π ⁻¹ᵁ S.V j)
    (hO : S.X.IsChart O (c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j))) : ∃ a : Γ(S.X.X, O), a ≠ 0 ∧
    S.X.ι (S.X.X.presheaf.germ O _ hO.2.1 a) = c.coeff_tot_deg_le_of_abs_lem Q ∧ (mvpolyPolyIdealDef_2 S).ideal ⟨O, hO.1⟩ = Ideal.span {a} ∧
    ((Ideal.Quotient.mk (Ideal.span {a})).comp (S.π.appLE (S.V j) O le).hom).Etale := by
  obtain ⟨-, a, ha, n, measurableDef_2, mem⟩ := h K L m Q _ c ((A.good j hj).artin_galois_eq_lem_7100 b c hc).2.1
  obtain ⟨e, he⟩ := polynomial_rings_prop_lem_1754 S.X hO
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := polynomial_rings_prop_lem_1754 S.T (S.artin_galois_eq_lem_7100 j hj).1
  obtain ⟨a, rfl⟩ := e.surjective a
  have sp : Ideal.span {a} = (Ideal.span {e a}).map e.symm.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  refine ⟨a, fun z => n (by rw [z, map_zero]), (he a).symm.trans ha, Ideal.ext fun y => ?_, ?_⟩
  · rw [mvpolyPolyIdealDef_2, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf, Ideal.mem_span_singleton,
      ← map_dvd_iff e, ← Ideal.mem_span_singleton, mem, he]
    refine forall_congr' fun i => (val_iff_lem_100 hO.2.1).trans (imp_congr_left ⟨fun H z hz => ?_, fun H z => ?_⟩)
    · obtain ⟨z', e⟩ := e.surjective ⟨z, hz⟩
      exact (congrArg (Q i).1 ((congrArg Subtype.val e).symm.trans (he z'))).trans_le (H z')
    · exact (congrArg (Q i).1 (he z)).symm.trans_le (H _ (e z).2)
  · have := RingHom.Etale.respectsIso.1 _ (Ideal.quotientEquiv _ _ e.symm sp)
      (RingHom.Etale.respectsIso.2 _ e' (RingHom.etale_algebraMap.2 measurableDef_2))
    convert this using 1
    ext x
    have : e (S.π.appLE (S.V j) O le x) = algebraMap (mvpoly_poly_finrank_eq_zero_lem A.ρ j) _ (e' x) := by
      apply Subtype.ext
      rw [core_arithmetic_eq_lem_18912, he, matrix_linear_eq_zero_lem_1192]
      exact scheme_eq_lem_202 S le hO.2.1 _ _ x
    change Ideal.Quotient.mk _ (S.π.appLE (S.V j) O le x) = Ideal.Quotient.mk _ (e.symm (algebraMap _ _ (e' x)))
    rw [← this, e.symm_apply_apply]

theorem schemes_curves_le_lem_62 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : S.U j b ≤ S.π ⁻¹ᵁ S.V j := by
  rw [(S.artin_galois_eq_lem_7100 j hj).2.2]
  cases b
  exacts [le_sup_left, le_sup_right]

end SchemesCurvesNs558
open SchemesCurvesNs558

theorem schemes_curves_eq_lem_2600 (h : CoreArithmeticStruct214) : IsIdealClosedSchemeIffPred := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _
  choose j hj b c hc O mem le hO using S.abs_exists_lem_108
  choose a n ha sp measurableDef_2 using fun y =>
    ideal_ne_zero_lem_16 S h.mvpolyPolyDef_1234 (hj y) (hc y) ((le y).trans (schemes_curves_le_lem_62 S (hj y) _)) (hO y)
  refine ⟨_, (mvpolyPolyIdealDef_2 S).subschemeι, fun y => S.X.X.presheaf.germ (O y) _ (hO y).2.1 (a y), inferInstance,
    schemes_curves_prop_of_mvpoly_poly_lem _ _ fun y => ⟨⟨O y, (hO y).1⟩, ⟨_, (S.artin_galois_eq_lem_7100 _ (hj y)).1.1⟩, _, mem y, sp y ▸ measurableDef_2 y⟩,
    fun y => ⟨⟨O y, (hO y).1⟩, (hO y).2.1, a y, mem y, ?_, fun w hw => ?_⟩, fun i hi β χ hχ y hy => ?_,
    fun y => artin_galois_eq_lem_84 _ _ (sp y) (mem y)⟩
  · rw [Scheme.IdealSheafData.ker_subschemeι, sp]
  · exact schemes_curves_prop_of_ideal_lem_70 _ _ _ (sp y) (sp w) hw (mem w) (n y) (n w)
  · obtain ⟨O', le', h_eq_hyp_4800⟩ := abs_exists_of_matrix_lem_2 S h.projective hi hχ
    obtain ⟨a', n', ha', h_exists_hyp_290, -⟩ := ideal_ne_zero_lem_16 S h.mvpolyPolyDef_1234 hi hχ (le'.trans (schemes_curves_le_lem_62 S hi _)) h_eq_hyp_4800
    obtain ⟨u, v, w⟩ := schemes_curves_prop_of_ideal_lem_70 _ (hO y).2.1 h_eq_hyp_4800.2.1 (sp y) h_exists_hyp_290 (mem y) ((h_eq_hyp_4800.2.2.2 y).2 hy) (n y) n'
    dsimp only
    rw [one_mul, ← ha', ← map_div₀]
    exact ⟨(_root_.map_ne_zero _).2 u, ⟨_, v, rfl⟩, ⟨_, w, map_inv₀ _ _⟩⟩

end Arithmetic2.CoreArithmeticNs50
