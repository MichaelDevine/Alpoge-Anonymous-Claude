import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem PolynomialRingsNs232.artin_galois_eq_lem_1610 (hC : LinearRecurrenceNs64) (hL : MatrixLinearNs1578) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] {u : F}
    (hu : u ≠ 0) (P : Place Ω F) : val_iff_lem_160 Ω {1, u} P = max 0 (-P.nat_deg_exists_lem u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (artin_galois_eq_lem_5944 u)
  have a1 := (P.matrix_linear_iff_lem_570 one_ne_zero).1 ((hC.val_fld_2362 Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.matrix_linear_iff_lem_570 hu).1 ((hC.val_fld_2362 Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem mvpolyPolySumDef_66 : IsPolynomialRingsEqPred1158 := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have polynomial_rings_iff_lem_290 : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : MatrixLinearNs232 Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := polynomial_rings_iff_lem_290 ∅
  have key : ∀ S : Finset F, ArtinGaloisMemNs S → finrank Ω⟮y⟯ F * B (convex_measure_eq_lem_120 K t) (core_arithmetic_eq_lem_154 K S) = (val_iff_lem_160 Ω S).deg_ne_lem := fun S hS =>
    (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y h S _ hS.matrix_linear_ne_zero_of_matrix_lem_2).fibre
  have d0 := (zero_lt_one.trans_le (matrix_linear_lt_lem_2 hC hx h)).ne'
  have s1 : CombinatoricsGraphNs772 L Ω (convex_measure_eq_lem_120 K t) (core_arithmetic_eq_lem_154 K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [val_ne_zero_lem_74, val_eq_lem_262, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.matrix_linear_prop_of_mvpoly_poly_lem_16.artin_galois_eq_lem_2630 (artin_galois_eq_lem_6234 (artin_galois_eq_lem_5944 _)), fun D hD => ?_⟩
  · have : val_iff_lem_160 Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [PolynomialRingsNs232.artin_galois_eq_lem_1610 hC hL (by simpa using t0), hC.val_fld_270 Ω F P t t0]
      simp
    rw [s1.matrix_linear_prop_of_mvpoly_poly_lem_16.right hB, key _ (artin_galois_eq_lem_5944 _), this]
    simp [SchemesCurvesNs8.deg_ne_lem]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := polynomial_rings_iff_lem_290 S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (matrix_linear_lt_lem_2 hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : CombinatoricsGraphNs772 L Ω (Finsupp.single S 1) (IsSubmoduleIffPred (algebraMap F K ∘ a)) := fun V _ => by
        simp only [val_eq_lem_14, val_eq_lem_270 a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((matrix_eq_of_mvpoly_poly_lem_14 Ω a).deg_ne_lem / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.matrix_linear_prop_of_mvpoly_poly_lem_16.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (core_arithmetic_eq_lem_154 K ({1, y} : Finset F)) := fun V _ => by
      rw [val_eq_lem_262, val_eq_lem_262, h]
      rfl
    have mv := finrank_le_lem_198 hx h _ (List.mem_singleton_self _)
    have sumDef_200 : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : val_iff_lem_160 Ω ({1, y} : Finset F) = (core_arithmetic_eq_lem_300 Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [PolynomialRingsNs232.artin_galois_eq_lem_1610 hC hL sumDef_200, Finsupp.mapRange_apply, supp_eq_lem hC.val_fld_6160 sumDef_200]
    rw [s2.matrix_linear_prop_of_mvpoly_poly_lem_16.right hB, key _ (artin_galois_eq_lem_5944 _), this, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.artinGaloisDef_748 Ω F _ mv).2
  · rw [s1.matrix_linear_prop_of_mvpoly_poly_lem_16.both hB PolynomialRingsChainNs4.rfl]
    exact artin_galois_le_lem_2384 hB (artin_galois_eq_lem_5944 _) hD

end Arithmetic2.Parshin.MatrixLinearNs1896
