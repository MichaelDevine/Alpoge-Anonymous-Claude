import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq
import Proofs.SchemesCurves.EuclideanPlaneR2SchemesCurvesNs922
import Proofs.SchemesCurves.EuclideanPlaneR2DerivNormIntegral
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open CoreArithmeticNs1734 MvPowerSeries EuclideanPlaneR2
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem EuclideanPlaneR2.mvpoly_poly_le_of_submodule_lem (el : IsIdealExistsPred70) (hp : p.Prime) (hS : MatrixLinearNs1720 p S) {η : R →+* S} (h : SchemesCurvesNs418 p η) : SchemesCurvesNs922 p η := fun B _ => el p R S B η hp hS h

theorem EuclideanPlaneR2.val_mem_lem {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (MatrixLinearNs1250 m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ MatrixLinearNs1352.IsIdealCoeffSumIffPred (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := MatrixLinearNs1352.matrix_linear_exists_lem_22 f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (MatrixLinearNs1352.mvpoly_poly_mem_lem_184 i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact MatrixLinearNs1352.matrix_linear_prop_of_ideal_lem_24 c

theorem EuclideanPlaneR2.polynomial_rings_eq_lem_6690 {U V : SchemesCurvesNs794 p A m} {π : U.S →+* V.S} (h : MatrixLinearNs2814 U V π) : SchemesCurvesNs418 p π := by
  obtain ⟨f, f1, f2⟩ := U.measurableDef_2
  obtain ⟨g, g1, g2⟩ := V.measurableDef_2
  refine ⟨Ideal.quotientMap _ π (val_iff_lem_228 π), mvpoly_poly_ideal_mem_lem_30 f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem SchemesCurvesNs410.abs_eq_lem_542 (h : SchemesCurvesNs410 p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem polynomial_rings_eq_lem_2514 (el : IsIdealExistsPred70) (e1 : IsAbsSumLePred38) : IsDetNeZeroPred8 := fun p W _ m U hW z hz => by
  have L := mvpoly_poly_le_of_submodule_lem el hW.1 U.pad U.measurableDef_2
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := schemes_curves_prop_of_mvpoly_poly_lem_116 L hW.2.1.2 (Ideal.mem_span_singleton_self _) (EuclideanPlaneR2.val_mem_lem hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := core_arithmetic_eq_lem_236 L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (MatrixLinearNs1352.matrix_linear_exists_lem_22 f).imp fun _ => And.left) (fun B _ I c => MatrixLinearNs1352.convex_measure_exists_of_measurable_lem_2 c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem polynomial_rings_eq_lem_6428 (el : IsIdealExistsPred70) : IsMvpolyPolyDetExistsPred6 := fun p W _ m U hW => by
  have L := mvpoly_poly_le_of_submodule_lem el hW.1 U.pad U.measurableDef_2
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := schemes_curves_prop_of_mvpoly_poly_lem_116 L U.pad.2 (Ideal.mem_span_singleton_self _) (EuclideanPlaneR2.val_mem_lem U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := artin_galois_exists_lem_190 θ h1 h2 h3
  refine ⟨fun V π => polynomial_rings_eq_lem_6690, d, hd, fun T _ u δ c => log_card_sum_le_lem L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (abs_eq_lem_542 hW.abs_eq_lem_542 c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, schemes_curves_eq_lem_1776 _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => matrix_linear_eq_lem_128 L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.measurableDef_2
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem sumZmodDef_10 (el : IsIdealExistsPred70) (e1 : IsAbsSumLePred38) : IsIdealPrimeAbsExistsPred2 := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ polynomial_rings_eq_lem_4420 p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := mvpoly_poly_le_of_submodule_lem el hW.1 V.pad (polynomial_rings_eq_lem_6690 hπ)
  obtain ⟨f, hf, e⟩ := polynomial_rings_eq_lem_6690 hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.CoreArithmeticStepNs2 ↔ z ∈ V.CoreArithmeticStepNs2 := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.CoreArithmeticStepNs2, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := polynomial_rings_iff_of_mvpoly_poly_lem_42 hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have mvpoly_poly_mem_lem_158 : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := polynomial_rings_eq_lem_4420 p W) fun w => ⟨_, mvpoly_poly_mem_lem_158 w⟩) (val_iff_lem_228 z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q witt_subspace_eq_lem_336
    obtain ⟨y', core_arithmetic_le_lem_1694, y2⟩ := L.PolynomialRingsStruct354 hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ polynomial_rings_eq_lem_4420 p W := matrix_linear_ne_zero_lem_334.ge (Ideal.mem_comap.2 (by rw [map_sub, mvpoly_poly_mem_lem_158, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => core_arithmetic_exists_lem_182 (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (core_arithmetic_le_lem_1694 b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ polynomial_rings_eq_lem_4420 p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => tac_step_4 hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z matrix_linear_mem_lem_1776 k
    exact y2 (hb y ((sc y).1 matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38)
  · refine ms.1 (EuclideanPlaneR2.matrix_linear_prop_of_mvpoly_poly_lem_2 hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ matrix_linear_mem_lem_1776 ⟨z, matrix_linear_ne_zero_lem_38, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (witt_subspace_eq_zero_lem_8 V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := Ideal.exists_le_maximal (polynomial_rings_eq_lem_4420 p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((val_iff_lem_228 π).trans (Ideal.comap_mono log_sum_prod_exists_lem))
  exact ms.1 (core_arithmetic_exists_lem_182.le (witt_subspace_eq_lem_336 (ms.2 hx)))
end PureShimura.ArtinGaloisNs1838
