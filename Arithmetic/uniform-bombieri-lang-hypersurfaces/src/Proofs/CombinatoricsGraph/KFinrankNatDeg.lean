import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.AbelianHeights.ArtinGaloisNs2964ArtinGaloisMem
import Proofs.PolynomialRings.PolynomialRingsNs1638ArtinGaloisNs2082
set_option autoImplicit false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Module (finrank)
open ArtinGaloisNs2408 (log_height_finrank_eq_lem)
open PolynomialRingsNs1172 (Le tensorLiouvilleDef_134 core_arithmetic_le_lem_5026 core_arithmetic_le_lem_1264 core_arithmetic_le_lem_6424)
open PolynomialRingsNs1172.B.Z (inj_coeff_le_of_mvpoly_poly_lem polynomial_rings_le_lem_1924 polynomial_rings_eq_of_mvpoly_poly_lem_1084)
open Fintype (card)
open scoped Classical
noncomputable section
namespace MatrixLinearNs2212.K

namespace CombinatoricsGraphNs418
theorem finrank_nat_deg_le_of_poly_lem (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem convex_measure_le_lem_1108 {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  finrank_nat_deg_le_of_poly_lem k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → ArtinGaloisStruct462} {H : MvPolynomial (Option τ) ℤ}
theorem artinGaloisDef_4 (hb : Bounded2 g H) : PolynomialRingsNs1488 g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, inj_coeff_le_of_mvpoly_poly_lem hb⟩
theorem nz (hw : ¬ Exceptional g w) (h0 : H ≠ 0) (hb : Bounded2 g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] ArtinGaloisStruct462).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), inj_coeff_le_of_mvpoly_poly_lem hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] ArtinGaloisStruct462).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem card_le_of_mvpoly_poly_lem_20 [Fintype τ] (hw : ¬ Exceptional g w) (c : card τ ≤ g) :
    ∃ s : Finset ArtinGaloisStruct462, s.card ≤ PolynomialRingsNs1172.T 12 g ∧ ∀ a, a ∈ s ↔ AlgOfSize g w a := by
  have c0 := PolynomialRingsNs1172.B.PolynomialRingsNs1214.mvpolyPolySuppDef_10 (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ PolynomialRingsNs1172.T 2 g := tensorLiouvilleDef_134 2 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 le_rfl)).add ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 c)).add Le.abelian_heights_le_lem_14))
  have t : PolynomialRingsNs1172.T 8 (g + (card τ + 1)) ≤ PolynomialRingsNs1172.T 11 g := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] ArtinGaloisStruct462).toRingHom).roots.toFinset).filter (AlgOfSize g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (tensorLiouvilleDef_134 1 11 ((Le.coreArithmeticDef_56 (c0.trans t)).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (artinGaloisDef_4 (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_1084 a w H).trans he
theorem deg_ne_lem (F : IntermediateField ℚ ArtinGaloisStruct462) [FiniteDimensional ℚ F] (hw : ¬ Exceptional g w) (m : ∀ t, w t ∈ F) {a : ArtinGaloisStruct462}
    (h : AlgOfSize g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F ArtinGaloisStruct462).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] ArtinGaloisStruct462).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F ArtinGaloisStruct462 (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (convex_measure_le_lem_1108 F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (artinGaloisDef_4 hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_1084 a w H).trans he
theorem abs_exists_lem_226 (F : IntermediateField ℚ ArtinGaloisStruct462) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ PolynomialRingsNs1172.T 12 g) {a : ArtinGaloisStruct462} (u : a ∈ F)
    (h : log_height_finrank_eq_lem a ≤ g) : MatrixLinearNs1586 (PolynomialRingsNs1172.T 20 g) a := by
  haveI sum_exists_of_lin_indep_lem : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, log_height_finrank_eq_lem x.1 = Height.logHeight₁ x / finrank ℚ F := ArtinGaloisNs2408.ArtinGaloisNs1898.log_height_finrank_lt_lem_6 ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F ArtinGaloisStruct462).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := CombinatoricsGraphNs568.abs_le_of_sum_lem (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact polynomial_rings_le_lem_1924 (CombinatoricsGraphNs568.card_abs_exists_lem_6 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (tensorLiouvilleDef_134 1 19 ((Le.coreArithmeticDef_56 le_rfl).add Le.abelian_heights_le_lem_14))
end CombinatoricsGraphNs418
open CombinatoricsGraphNs418
theorem combinatorics_graph_eq_lem_3942 : IsAbelianHeightsEqPred394 := by
  have i : ∀ a : ArtinGaloisStruct462, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (abs_exists_lem_226 ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (core_arithmetic_le_lem_5026 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (core_arithmetic_le_lem_3872 (core_arithmetic_le_lem_1462 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨sum_exists_of_lin_indep_lem, r, -⟩ := (ArtinGaloisNs2964.abelian_heights_le_lem_14 g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (ArtinGaloisNs220 g) := sum_exists_of_lin_indep_lem.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨ArtinGaloisNs220 g, fd⟩, r.trans (core_arithmetic_le_lem_3872 (core_arithmetic_le_lem_1462 1 g)), fun a h => absurd h.1 c⟩
  have mvpolyPolyDef_250 : g ≤ G := (core_arithmetic_le_lem_1462 1 g).trans hG
  have hw : ¬ Exceptional g fun t => M.val (M.y t) := fun h => M.gen (polynomial_rings_le_lem_1924 h mvpolyPolyDef_250)
  obtain ⟨s, sc, hs⟩ := card_le_of_mvpoly_poly_lem_20 hw c
  have V := ArtinGaloisNs2964.PolynomialRingsNs1638.val Ω τ G M
  have key : ∀ a, MatrixLinearNs466 M.y g a → AlgOfSize g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a mvpolyPolyDef_250 h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ PolynomialRingsNs1172.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (deg_ne_lem (ArtinGaloisNs220 g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (PolynomialRingsNs1172.T 15 g * g) ^ s.card ≤ PolynomialRingsNs1172.T 18 g :=
    tensorLiouvilleDef_134 3 15 (((Le.coreArithmeticDef_56 le_rfl).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 15 le_rfl))).pow (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 sc)))
  have t2 : 2 * g + 2 ≤ PolynomialRingsNs1172.T 2 g := tensorLiouvilleDef_134 2 0 ((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 le_rfl))).add Le.abelian_heights_le_lem_14)
  have matrix_linear_le_lem_2088 : 2 * g + 2 ≤ U 1 g := t2.trans (core_arithmetic_le_lem_3872 (core_arithmetic_le_lem_1462 0 g))
  refine ⟨⟨adjoin ℚ (s : Set ArtinGaloisStruct462), finiteDimensional_adjoin fun z _ => i z⟩,
    ((CombinatoricsGraphNs568.inj_exists_of_matrix_lem s q).trans t).trans (core_arithmetic_le_lem_3872 (core_arithmetic_le_lem_1462 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((ArtinGaloisNs2964.artin_galois_eq_lem_5498.2 τ g fun t => M.val (M.y t)).2 _ _ (artinGaloisDef_4 hb) (nz hw h0 hb) ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_linear_le_lem_2088) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (ArtinGaloisNs2964.artin_galois_eq_lem_5498.1 _ 0).1) zero_le_one
end MatrixLinearNs2212.K
