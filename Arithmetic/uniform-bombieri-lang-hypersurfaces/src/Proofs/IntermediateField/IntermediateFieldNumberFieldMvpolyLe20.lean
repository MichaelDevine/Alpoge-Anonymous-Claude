import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.NumberField.NumberFieldMvpolyPolyLe34
import Proofs.Valuation.ValuationMvpolyPoly11
set_option autoImplicit false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Module (finrank)
open AuxNs5292 (aux_decl_69)
open AuxNs3482 (Le aux_decl_769 aux_sym_8093 aux_decl_548 aux_le_lem_10082)
open AuxNs3482.B.Z (coeff_of_mvpoly_option_lem aux_sym_10828 aeval_of_mvpoly_option_lem_5)
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs5378.K

namespace AuxNs2815
theorem poly_finrank_le_of_aeval_lem (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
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
theorem aux_sym_2988 {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  poly_finrank_le_of_aeval_lem k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → aux_sym_7787} {H : MvPolynomial (Option τ) ℤ}
theorem aux_decl_29 (hb : aux_sym_388 g H) : AuxNs4315 g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, coeff_of_mvpoly_option_lem hb⟩
theorem nz (hw : ¬ aux_sym_6190 g w) (h0 : H ≠ 0) (hb : aux_sym_388 g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] aux_sym_7787).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), coeff_of_mvpoly_option_lem hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] aux_sym_7787).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem aux_sym_4293 [Fintype τ] (hw : ¬ aux_sym_6190 g w) (c : card τ ≤ g) :
    ∃ s : Finset aux_sym_7787, s.card ≤ AuxNs3482.T 12 g ∧ ∀ a, a ∈ s ↔ aux_sym_9536 g w a := by
  have c0 := AuxNs3482.B.AuxNs3579.aux_sym_1184 (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ AuxNs3482.T 2 g := aux_decl_769 2 0 ((Le.aux_decl_256 (aux_sym_8093 0 le_rfl)).add ((Le.aux_decl_256 (aux_sym_8093 0 c)).add Le.aux_sym_373))
  have t : AuxNs3482.T 8 (g + (card τ + 1)) ≤ AuxNs3482.T 11 g := aux_decl_548 (aux_le_lem_10082 t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] aux_sym_7787).toRingHom).roots.toFinset).filter (aux_sym_9536 g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (aux_decl_769 1 11 ((Le.aux_decl_256 (c0.trans t)).mul (Le.aux_decl_256 (aux_sym_8093 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (aux_decl_29 (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (aeval_of_mvpoly_option_lem_5 a w H).trans he
theorem aux_sym_377 (F : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ F] (hw : ¬ aux_sym_6190 g w) (m : ∀ t, w t ∈ F) {a : aux_sym_7787}
    (h : aux_sym_9536 g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F aux_sym_7787).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] aux_sym_7787).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F aux_sym_7787 (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (aux_sym_2988 F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (aux_decl_29 hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (aeval_of_mvpoly_option_lem_5 a w H).trans he
theorem aux_sym_4789 (F : IntermediateField ℚ aux_sym_7787) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ AuxNs3482.T 12 g) {a : aux_sym_7787} (u : a ∈ F)
    (h : aux_decl_69 a ≤ g) : AuxStruct196 (AuxNs3482.T 20 g) a := by
  haveI aux_sym_1319 : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, aux_decl_69 x.1 = Height.logHeight₁ x / finrank ℚ F := AuxNs5292.aux_sym_6541.finrank_eq_lem_77 ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F aux_sym_7787).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := AuxNs3705.aux_decl_16 (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact aux_sym_10828 (AuxNs3705.aux_lem_11358 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (aux_decl_769 1 19 ((Le.aux_decl_256 le_rfl).add Le.aux_sym_373))
end AuxNs2815
open AuxNs2815
theorem aux_lem_21058 : auxDef_4796 := by
  have i : ∀ a : aux_sym_7787, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (aux_sym_4789 ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (aux_sym_8093 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (aux_le_lem_5916 (aux_le_lem_2112 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨aux_sym_1319, r, -⟩ := (AuxNs6474.aux_sym_373 g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (aux_sym_789 g) := aux_sym_1319.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨aux_sym_789 g, fd⟩, r.trans (aux_le_lem_5916 (aux_le_lem_2112 1 g)), fun a h => absurd h.1 c⟩
  have aux_sym_1876 : g ≤ G := (aux_le_lem_2112 1 g).trans hG
  have hw : ¬ aux_sym_6190 g fun t => M.val (M.y t) := fun h => M.gen (aux_sym_10828 h aux_sym_1876)
  obtain ⟨s, sc, hs⟩ := aux_sym_4293 hw c
  have V := AuxNs6474.AuxNs4861.val Ω τ G M
  have key : ∀ a, aux_sym_1601 M.y g a → aux_sym_9536 g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a aux_sym_1876 h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ AuxNs3482.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (aux_sym_377 (aux_sym_789 g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (AuxNs3482.T 15 g * g) ^ s.card ≤ AuxNs3482.T 18 g :=
    aux_decl_769 3 15 (((Le.aux_decl_256 le_rfl).mul (Le.aux_decl_256 (aux_sym_8093 15 le_rfl))).pow (Le.aux_decl_256 (aux_decl_548 sc)))
  have t2 : 2 * g + 2 ≤ AuxNs3482.T 2 g := aux_decl_769 2 0 ((Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_8093 0 le_rfl))).add Le.aux_sym_373)
  have aux_sym_9222 : 2 * g + 2 ≤ U 1 g := t2.trans (aux_le_lem_5916 (aux_le_lem_2112 0 g))
  refine ⟨⟨adjoin ℚ (s : Set aux_sym_7787), finiteDimensional_adjoin fun z _ => i z⟩,
    ((AuxNs3705.aux_decl_128 s q).trans t).trans (aux_le_lem_5916 (aux_le_lem_2112 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((AuxNs6474.aux_lem_17594.2 τ g fun t => M.val (M.y t)).2 _ _ (aux_decl_29 hb) (nz hw h0 hb) ((aeval_of_mvpoly_option_lem_5 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9222) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (AuxNs6474.aux_lem_17594.1 _ 0).1) zero_le_one
end AuxNs5378.K
