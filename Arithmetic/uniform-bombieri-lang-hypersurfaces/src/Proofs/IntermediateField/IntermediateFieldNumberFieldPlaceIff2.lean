import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace92
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq16
import Proofs.MvPolynomial.MvpolyFinsetCard23
import Proofs.MvPolynomial.MvpolyCardCoeff3
set_option autoImplicit false
noncomputable section
namespace AuxNs6474.AuxNs3705
open Polynomial NumberField Height Module IntermediateField
open AuxNs5292 (aux_sym_4014 aux_decl_69)
open AuxNs3482 (T Le aux_decl_769 aux_sym_8093 aux_decl_548)
variable {g : ℕ} {a : aux_sym_4014}
theorem poly_aeval_iff_lem_2 : AuxStruct196 g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ aux_decl_269 p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), mvpoly_poly_iff_lem_4.1 b.1, coeff_sum_eq_lem_21.symm.trans_le b.2, (aux_lem_31987 _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨aux_sym_192 p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨mvpoly_poly_iff_lem_4.2 b, coeff_sum_eq_lem_21.trans_le c⟩, (aux_lem_31987 _).trans d⟩⟩
theorem aux_lem_11358 (h : AuxNs32 g a) : AuxStruct196 (g + 2) a := let ⟨p, u, b, c, d⟩ := h; poly_aeval_iff_lem_2.2 ⟨p, u, by omega, aux_lem_15915 b c, d⟩
theorem aux_sym_4293 (g : ℕ) : ∃ s : Finset aux_sym_4014, {a | AuxStruct196 g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := AuxNs3482.B.AuxNs3579.aux_sym_1184 Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (AuxNs3482.aux_lem_19385 8 ((Nat.add_right_comm _ _ _).trans_le (AuxNs3482.aux_le_lem_7736 1 _))).trans_eq (AuxNs3482.aux_eq_lem_8616 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots aux_sym_4014).toFinset).filter (AuxStruct196 g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (aux_decl_769 1 9 ((Le.aux_decl_256 (c.trans t)).mul (Le.aux_decl_256 (aux_sym_8093 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := poly_aeval_iff_lem_2.1 h
    refine Finset.mem_biUnion.2 ⟨aux_sym_192 p, f.mem_toFinset.2 ⟨mvpoly_poly_iff_lem_4.2 b, coeff_sum_eq_lem_21.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (mvpoly_poly_iff_lem_4.1 (f.mem_toFinset.1 m).1)))
theorem aux_sym_240 {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem aux_decl_16 {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have aux_sym_9436 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.aux_sym_373 ((Le.aux_decl_256 (aux_sym_8093 12 le_rfl)).mul (Le.aux_decl_256 r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b aux_sym_9436 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := aux_sym_4729.K.AuxNs4807.aux_decl_78 i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((aux_sym_240 x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (aux_decl_548 r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (aux_decl_769 7 12 ?_))
  exact ((aux_sym_9436.mul aux_sym_9436).pow (Le.aux_decl_256 r)).mul (((Le.aux_decl_256 r).pow (Le.aux_decl_256 r)).mul (aux_sym_9436.pow (Le.aux_decl_256 ((u.trans d).trans r))))
end AuxNs6474.AuxNs3705
namespace AuxNs6474
open AuxNs3705 Polynomial Module IntermediateField
open AuxNs5292 (aux_sym_4014 aux_decl_69)
open AuxNs3482 (T Le aux_decl_769 aux_sym_8093 aux_decl_548)
theorem aux_sym_373 : AuxNs1720 := fun g => by
  obtain ⟨s, e, c⟩ := aux_sym_4293 g
  choose! P p0 p1 p2 aux_sym_838 using fun a (h : AuxStruct196 g a) => poly_aeval_iff_lem_2.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (aux_sym_838 z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (aux_sym_789 g) := by
    rw [aux_sym_789, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (aux_sym_789 g) ≤ T 12 g := by
    rw [aux_sym_789, e]
    exact (AuxNs3705.aux_decl_128 s q).trans (aux_decl_769 2 10 ((Le.aux_decl_256 (aux_sym_8093 10 le_rfl)).pow (Le.aux_decl_256 c)))
  haveI aux_sym_1319 : NumberField (aux_sym_789 g) := { to_finiteDimensional := fd }
  have hq : ∀ x : aux_sym_789 g, aux_decl_69 x.1 = Height.logHeight₁ x / finrank ℚ (aux_sym_789 g) := AuxNs5292.aux_sym_6541.finrank_eq_lem_77 ⟨aux_sym_789 g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (aux_sym_789 g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (aux_sym_789 g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (aux_sym_789 g) aux_sym_4014).toIntAlgHom
  have m : ∀ a, AuxStruct196 g a → a ∈ (aux_sym_789 g) := fun a h => subset_adjoin ℚ {a | AuxStruct196 g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (aux_sym_789 g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (aux_sym_838 a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => aux_lem_11358, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    aux_sym_1319, aux_decl_548 r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := aux_decl_16 (K := (aux_sym_789 g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact AuxNs3482.B.Z.aux_sym_10828 (aux_lem_11358 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (aux_decl_769 1 19 ((Le.aux_decl_256 le_rfl).add Le.aux_sym_373))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact AuxNs3482.B.Z.aux_sym_768 _
    · exact AuxNs3482.B.Z.aux_lem_2348 (AuxNs3482.B.Z.aux_lem_8377 (AuxNs3482.B.Z.aux_sym_768 _)) (AuxNs3482.B.Z.aux_sym_10347 (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (aux_sym_789 g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, AuxStruct196 g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (aux_sym_8326 (K := (aux_sym_789 g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (aux_sym_789 g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (AuxNs3482.aux_lem_30024 12 g)) (aux_decl_548 c)
      (aux_decl_769 2 0 (Le.pow Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_8093 0 le_rfl)))) r).trans (aux_decl_769 4 12 (Le.pow Le.aux_sym_373 ((Le.aux_decl_256 le_rfl).pow Le.aux_sym_373)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end AuxNs6474
