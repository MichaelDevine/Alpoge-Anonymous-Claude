import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.MatrixLinear.MatrixLinearLocNsLocMatrixLinearLe
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

noncomputable section

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

theorem log_card_sum_le_lem {R : Type*} [CommSemiring R] [Algebra R MvpolyPolyStruct378] (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (hd : ∀ r : R, d (algebraMap R MvpolyPolyStruct378 r) = 0) (η : Fin 10 → MvpolyPolyStruct378) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem mvpoly_poly_deriv_eq_zero_lem_28 (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (r : ℤ) : d (algebraMap ℤ MvpolyPolyStruct378 r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem deriv_subset_of_mvpoly_poly_lem_4 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, h_step_hyp_11178⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at h_step_hyp_11178 ⊢
    rw [Finsupp.add_apply]; omega

theorem deriv_eq_of_mvpoly_poly_lem_28 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (k : Fin 10) (hk : k.val < z)
    (hd : TorusFourierNs6 z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ IsPolynomialRingsLtPred94 z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [log_card_sum_le_lem d (mvpoly_poly_deriv_eq_zero_lem_28 d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have h_step_hyp_16642 : j.val < z := by
        have := hp hj; simp only [IsPolynomialRingsLtPred94, Finset.mem_filter] at this; exact this.2
      rw [hd j h_step_hyp_16642, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_24 (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (hG : IsMvpolyPolyPropPred194 z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (hd : TorusFourierNs6 z η d i) (hd' : TorusFourierNs6 z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (polynomialRingsDef_314 z η) MvpolyPolyStruct378 := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (polynomialRingsDef_314 z η) MvpolyPolyStruct378
  apply AbelianHeightsNs446.G.AbelianHeightsNs60.schemes_curves_eq_lem_1356 ℚ (polynomialRingsDef_314 z η) MvpolyPolyStruct378 d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' IsAbsLtPred4 z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] in
theorem combinatorics_graph_lt_lem_610 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' IsAbsLtPred4 z := by
  ext x; simp [IsAbsLtPred4]

theorem combinatorics_graph_ne_zero_lem_352 (D : Derivation ℤ MvpolyPolyStruct378 MvpolyPolyStruct378) (q : ℚ) : D (algebraMap ℚ MvpolyPolyStruct378 q) = 0 := by
  have hden : ((q.den : ℕ) : MvpolyPolyStruct378) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : MvpolyPolyStruct378) * algebraMap ℚ MvpolyPolyStruct378 q = ((q.num : ℤ) : MvpolyPolyStruct378) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def combinatoricsGraphDef_32 (D : Derivation ℤ MvpolyPolyStruct378 MvpolyPolyStruct378) : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378 :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, combinatorics_graph_ne_zero_lem_352 D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem mvpoly_poly_exists_lem_180 (D : Derivation ℤ MvpolyPolyStruct378 MvpolyPolyStruct378) (x : MvpolyPolyStruct378) : combinatoricsGraphDef_32 D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_162 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (hG : IsMvpolyPolyPropPred194 z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378, TorusFourierNs6 z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → MvpolyPolyStruct378 := fun i => η i.1
  let PolynomialRingsNs1156 := Algebra.adjoin ℚ (Set.range x)
  let coreArithmeticDef_2592 := IntermediateField.adjoin ℚ (Set.range x)
  have h_prod_hyp_16 : FiniteDimensional coreArithmeticDef_2592 MvpolyPolyStruct378 := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) MvpolyPolyStruct378
    rw [combinatorics_graph_lt_lem_610]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] PolynomialRingsNs1156 := hind.aevalEquiv
  let MatrixLinearNs1698 : Derivation ℚ PolynomialRingsNs1156 PolynomialRingsNs1156 :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 ℤ PolynomialRingsNs1156 coreArithmeticDef_2592 (nonZeroDivisors PolynomialRingsNs1156) (MatrixLinearNs1698.restrictScalars ℤ)
  obtain ⟨MatrixLinearNs238, val_fld_3162, -⟩ := AbelianHeightsNs446.G.separable_eq_lem_18 ℤ coreArithmeticDef_2592 MvpolyPolyStruct378 D1
  refine ⟨combinatoricsGraphDef_32 MatrixLinearNs238, fun j hj => ?_⟩
  rw [mvpoly_poly_exists_lem_180]
  have h_step_hyp_8838 : η j = algebraMap coreArithmeticDef_2592 MvpolyPolyStruct378 (algebraMap PolynomialRingsNs1156 coreArithmeticDef_2592 (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : PolynomialRingsNs1156) : MvpolyPolyStruct378)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [h_step_hyp_8838, val_fld_3162, hD1]
  have h2 : (MatrixLinearNs1698.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : PolynomialRingsNs1156) : MvpolyPolyStruct378) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E

theorem combinatorics_graph_eq_lem_5068 : MvpolyPolyStruct382 := by
  intro F _ _ MvpolyPolyStruct378 _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := CombinatoricsGraphNs1032.combinatorics_graph_prop_of_mvpoly_poly_lem_162 z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_24 z δ ξ m η hG i d' d hd' hd⟩

end AbelianHeightsNs446.E

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

noncomputable section

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

abbrev mvpolyPolyMvpolyDef_106 (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem mvpoly_poly_tot_deg_eq_lem_18 (η : Fin 10 → MvpolyPolyStruct378) (p : MvPolynomial (Fin 10) ℤ) : aeval η (mvpolyPolyMvpolyDef_106 p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem mvpoly_poly_deriv_le_lem_38 (p : MvPolynomial (Fin 10) ℤ) : (mvpolyPolyMvpolyDef_106 p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_4 {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((AbelianHeightsNs446.G.ArtinGaloisCoreNs6.polynomial_rings_le_lem_846 m (Finsupp.single i 1)).trans (le_totalDegree hm))

def MatrixLinearNs2128 (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_76 (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    MatrixLinearNs2128 m T = MatrixLinearNs2128 m (T \ S) * MatrixLinearNs2128 m S := by
  classical
  unfold MatrixLinearNs2128; rw [Finset.prod_sdiff h]

theorem card_tot_deg_le_of_mvpoly_poly_lem_8 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : CoreArithmeticNs1322 z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ IsPolynomialRingsLePred120 z) : (MatrixLinearNs2128 m S).totalDegree ≤ δ * S.card := by
  unfold MatrixLinearNs2128
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [IsPolynomialRingsLePred120, Finset.mem_filter] at this; exact this.2
  exact (deriv_tot_deg_le_of_mvpoly_poly_lem_4 j (m j)).trans (hT j hz).2.1

theorem deriv_sum_lt_of_mvpoly_poly_lem (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (η : Fin 10 → MvpolyPolyStruct378) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ IsPolynomialRingsLePred j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := log_card_sum_le_lem d (mvpoly_poly_deriv_eq_zero_lem_28 d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem mvpoly_poly_card_le_lem_26 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10) (hT : CoreArithmeticNs1322 z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : TorusFourierNs6 z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((IsPolynomialRingsLePred120 z).filter (· ≤ j)).card ∧
      aeval η (MatrixLinearNs2128 m ((IsPolynomialRingsLePred120 z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((IsPolynomialRingsLePred120 z).filter (· ≤ j)).card ∧
      aeval η (MatrixLinearNs2128 m ((IsPolynomialRingsLePred120 z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases h_step_hyp_16642 : j.val < z
    · have hS : (IsPolynomialRingsLePred120 z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, MatrixLinearNs2128, Finset.prod_empty, map_one, one_mul, hd j h_step_hyp_16642, aeval_C]
      split_ifs <;> simp
    · push_neg at h_step_hyp_16642
      set T := (IsPolynomialRingsLePred120 z).filter (· < j) with h_step_hyp_60652
      have h_step_hyp_26426 : j ∉ T := by simp [T]
      have h_le_hyp_4488 : (IsPolynomialRingsLePred120 z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩
          rcases lt_or_eq_of_le core_arithmetic_eq_lem_1694 with h | h
          · exact Or.inr ⟨schemes_curves_mem_lem_272, h⟩
          · exact Or.inl h
        · rintro (h | ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩)
          · subst h; exact ⟨h_step_hyp_16642, le_refl _⟩
          · exact ⟨schemes_curves_mem_lem_272, le_of_lt core_arithmetic_eq_lem_1694⟩
      have hsub : ∀ k : Fin 10, k < j → (IsPolynomialRingsLePred120 z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have h_mem_hyp_962 : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((IsPolynomialRingsLePred120 z).filter (· ≤ k)).card ∧
          aeval η (MatrixLinearNs2128 m ((IsPolynomialRingsLePred120 z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! IsPolynomialRingsEqPred380 h_le_hyp_9594 h_step_hyp_36926 using h_mem_hyp_962
      have hrel := deriv_sum_lt_of_mvpoly_poly_lem d η j (m j) (hT j h_step_hyp_16642).1.1.1 (hm j h_step_hyp_16642)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        mvpolyPolyMvpolyDef_106 (pderiv k (m j)) * mvpolyPolyMvpolyDef_106 (MatrixLinearNs2128 m (T \ (IsPolynomialRingsLePred120 z).filter (· ≤ k))) * IsPolynomialRingsEqPred380 k, ?_, ?_⟩
      · rw [totalDegree_neg, h_le_hyp_4488, Finset.card_insert_of_notMem h_step_hyp_26426]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := card_tot_deg_le_of_mvpoly_poly_lem_8 z δ m hT (T \ (IsPolynomialRingsLePred120 z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (IsPolynomialRingsLePred120 z).filter (· ≤ k)).card + δ * ((IsPolynomialRingsLePred120 z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (deriv_tot_deg_le_of_mvpoly_poly_lem_4 k (m j)).trans (hT j h_step_hyp_16642).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [mvpoly_poly_deriv_le_lem_38, mvpoly_poly_deriv_le_lem_38]
        have h4 := h_le_hyp_9594 k hkj
        nlinarith
      · rw [h_le_hyp_4488, MatrixLinearNs2128, Finset.prod_insert h_step_hyp_26426, ← MatrixLinearNs2128, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [combinatorics_graph_eq_of_mvpoly_poly_lem_76 m (hsub k hkj), map_mul, map_mul, map_mul, mvpoly_poly_tot_deg_eq_lem_18, mvpoly_poly_tot_deg_eq_lem_18, ← h_step_hyp_36926 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E

open MvPolynomial

theorem combinatorics_graph_eq_lem_2040 : MvpolyPolyTotDegStruct34 := by
  classical
  intro F _ _ MvpolyPolyStruct378 _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, val_fld_2938, val_fld_4718⟩ := CombinatoricsGraphNs1032.mvpoly_poly_card_le_lem_26 z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (IsPolynomialRingsLePred120 z).filter (· ≤ j) ⊆ IsPolynomialRingsLePred120 z := Finset.filter_subset _ _
  refine ⟨CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.MatrixLinearNs2128 m (IsPolynomialRingsLePred120 z \ (IsPolynomialRingsLePred120 z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38]
    have h1 := CombinatoricsGraphNs1032.card_tot_deg_le_of_mvpoly_poly_lem_8 z δ m hT (IsPolynomialRingsLePred120 z \ (IsPolynomialRingsLePred120 z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (IsPolynomialRingsLePred120 z \ (IsPolynomialRingsLePred120 z).filter (· ≤ j)).card + δ * ((IsPolynomialRingsLePred120 z).filter (· ≤ j)).card =
        δ * (IsPolynomialRingsLePred120 (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (IsPolynomialRingsLePred120 (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (IsPolynomialRingsLePred120 (n := 10) z)
    have h4 : δ * (IsPolynomialRingsLePred120 (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (CombinatoricsGraphNs1032.MatrixLinearNs2128 m (IsPolynomialRingsLePred120 z)) * d (η j) = _
    rw [CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_76 m hsub, map_mul, map_mul, CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, mul_assoc, val_fld_4718]

end AbelianHeightsNs446.E

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

noncomputable section

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

theorem mvpoly_poly_tot_deg_le_lem_124 : (AbelianHeightsNs446.MatrixLinearNs90 ℤ).totalDegree ≤ 3 := by
  unfold AbelianHeightsNs446.MatrixLinearNs90 AbelianHeightsNs446.abelianHeightsDef_854 AbelianHeightsNs446.abelianHeightsDef_766
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def LinearRecurrenceNs96 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (AbelianHeightsNs446.MatrixLinearNs90 ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (AbelianHeightsNs446.MatrixLinearNs90 ℤ)

def CoreArithmeticNs3786 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  CoreArithmeticNs182 z m * LinearRecurrenceNs96 lam

theorem tot_deg_le_of_mvpoly_poly_lem_206 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : IsMvpolyPolyMvpolyLePred δ lam mu) :
    (LinearRecurrenceNs96 lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (AbelianHeightsNs446.G.supp_coeff_sum_mem_lem_48 (Fin 5) (Fin 10) (AbelianHeightsNs446.MatrixLinearNs90 ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (AbelianHeightsNs446.G.supp_coeff_sum_mem_lem_48 (Fin 5) (Fin 10) (AbelianHeightsNs446.MatrixLinearNs90 ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := mvpoly_poly_tot_deg_le_lem_124
  omega

theorem tot_deg_le_of_mvpoly_poly_lem_82 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : CoreArithmeticNs1322 z δ m) :
    (CoreArithmeticNs182 z m).totalDegree ≤ 10 * δ := by
  have h := card_tot_deg_le_of_mvpoly_poly_lem_8 z δ m hT (IsPolynomialRingsLePred120 z) (subset_refl _)
  have h3 : (IsPolynomialRingsLePred120 (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (IsPolynomialRingsLePred120 (n := 10) z)
  have h4 : δ * (IsPolynomialRingsLePred120 (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem tot_deg_le_of_mvpoly_poly_lem_336 (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : IsMvpolyPolyMvpolyLePred δ lam mu)
    (hT : CoreArithmeticNs1322 z δ m) : (CoreArithmeticNs3786 z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (tot_deg_le_of_mvpoly_poly_lem_82 z δ m hT) (tot_deg_le_of_mvpoly_poly_lem_206 δ lam mu hL))

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_8 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) :
    sumDef_606 z lam m η = aeval η (CoreArithmeticNs3786 z lam m) := by
  unfold sumDef_606 CoreArithmeticNs3786 LinearRecurrenceNs96
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_126 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : CoreArithmeticNs1322 z δ m) (hG : IsMvpolyPolyPropPred194 z δ ξ m η) (hΔ : aeval η (CoreArithmeticNs182 z m) ≠ 0)
    (hi : i.val < z) (hd : TorusFourierNs6 z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (CoreArithmeticNs182 z m) * d (aeval η X) = aeval η A := by
  choose h_step_hyp_47314 h_step_hyp_2422 h_step_hyp_8896 using AbelianHeightsNs446.E.combinatorics_graph_eq_lem_2040 F MvpolyPolyStruct378 z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * h_step_hyp_47314 j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (deriv_tot_deg_le_of_mvpoly_poly_lem_4 j X) (h_step_hyp_2422 j))
  · rw [log_card_sum_le_lem d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← h_step_hyp_8896 j]; ring

end

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E

open MvPolynomial

theorem combinatorics_graph_ne_zero_lem_244 : MvpolyPolyStruct368 := by
  intro F _ _ MvpolyPolyStruct378 _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m) ≠ 0 := by rwa [← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8]
  have hΔ : aeval η (CoreArithmeticNs182 z m) ≠ 0 := by
    intro h; apply hu'; rw [CombinatoricsGraphNs1032.CoreArithmeticNs3786, map_mul, h, zero_mul]
  have prop_fld_1338 := CombinatoricsGraphNs1032.tot_deg_le_of_mvpoly_poly_lem_336 z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨CoreArithmeticNs3954, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨CoreArithmeticNs3954 + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-CoreArithmeticNs3954, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨CoreArithmeticNs3954, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨CoreArithmeticNs3954 * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m)) c
      rw [CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38] at this
      have h2 : c * (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, ← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨MatrixLinearNs2372, h_step_hyp_31610, h_step_hyp_19136⟩ := CombinatoricsGraphNs1032.combinatorics_graph_prop_of_mvpoly_poly_lem_126 z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨OptimalSubvarieties, h_step_hyp_24130, h_step_hyp_18330⟩ := CombinatoricsGraphNs1032.combinatorics_graph_prop_of_mvpoly_poly_lem_126 z δ ξ m η d i hδ hT hG hΔ hi hd
      (CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m))
    rw [CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38] at h_step_hyp_24130
    rw [CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, ← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8] at h_step_hyp_18330
    have h_mem_hyp_744 := CombinatoricsGraphNs1032.tot_deg_le_of_mvpoly_poly_lem_206 δ lam mu hL
    refine ⟨CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m) * CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.LinearRecurrenceNs96 lam) * MatrixLinearNs2372 -
      C (k : ℚ) * G * CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.LinearRecurrenceNs96 lam) * OptimalSubvarieties, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38, CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [CombinatoricsGraphNs1032.mvpoly_poly_deriv_le_lem_38, totalDegree_C]
        nlinarith
    · have hUV : sumDef_606 z lam m η = aeval η (CoreArithmeticNs182 z m) * aeval η (CombinatoricsGraphNs1032.LinearRecurrenceNs96 lam) := by
        rw [CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8, CombinatoricsGraphNs1032.CoreArithmeticNs3786, map_mul]
      set u := sumDef_606 z lam m η with h_step_hyp_27284
      set a := aeval η G
      set Δ' := aeval η (CoreArithmeticNs182 z m)
      set v := aeval η (CombinatoricsGraphNs1032.LinearRecurrenceNs96 lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18,
        CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, ← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8, aeval_C, ← h_step_hyp_19136, ← h_step_hyp_18330, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have core_arithmetic_eq_lem_15176 : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have h_step_hyp_14886 : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← h_step_hyp_27284, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← h_step_hyp_27284, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end AbelianHeightsNs446.E

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

noncomputable section

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

theorem combinatorics_graph_prop_lem_876 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378)
    (hP : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ MvpolyPolyStruct378 c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (IsMvpolyPolyAbsLtPred2 z η)).injective).mpr hc)

theorem combinatorics_graph_prop_lem_970 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ))
    (π : MvpolyPolyStruct378) (hP : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ MvpolyPolyStruct378 c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [combinatorics_graph_prop_lem_876 z η w nu π hP c hc]

theorem combinatorics_graph_prop_lem_332 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378) (hP : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) :
    ∀ x ∈ polynomialRingsDef_806 z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' IsAbsLtPred4 z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases h_step_hyp_29518 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ IsMvpolyPolyAbsLtPred2 z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_1146 (κ := IsMvpolyPolyAbsLtPred2 z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact combinatorics_graph_prop_lem_970 z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_136 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (hG : IsMvpolyPolyPropPred194 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378)
    (hP : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_28 nu (polynomialRingsDef_806 z η) (combinatorics_graph_prop_lem_332 z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact combinatorics_graph_prop_lem_970 z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem mvpoly_poly_tot_deg_le_lem_168 (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ matrixLinearDef_768 : MvPolynomial (Fin 10) ℤ, mvpolyPolyMvpolyDef_106 matrixLinearDef_768 = C (b : ℚ) * G ∧
      matrixLinearDef_768.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have polynomial_rings_eq_lem_496 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨matrixLinearDef_768, h_le_hyp_12694⟩ := hmem
  refine ⟨b, polynomial_rings_eq_lem_496, matrixLinearDef_768, h_le_hyp_12694, ?_⟩
  rw [← mvpoly_poly_deriv_le_lem_38]
  show (map (algebraMap ℤ ℚ) matrixLinearDef_768).totalDegree ≤ _
  rw [h_le_hyp_12694]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E

open MvPolynomial

theorem combinatorics_graph_eq_lem_5754 (h5 : MvpolyPolyTotDegStruct18) : MvpolyPolyStruct22 := by
  intro F _ _ MvpolyPolyStruct378 _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ h_ne_zero_hyp_34
  obtain ⟨G, h_eq_hyp_7670, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m) ≠ 0 := by rwa [← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8]
  have ha0 : aeval η G ≠ 0 := by intro h; apply h_ne_zero_hyp_34; rw [h, zero_div]
  obtain ⟨b, polynomial_rings_eq_lem_496, matrixLinearDef_768, h_le_hyp_12694, h_step_hyp_40624⟩ := CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_le_lem_168 G
  have h_step_hyp_61864 : aeval η matrixLinearDef_768 = (b : MvpolyPolyStruct378) * aeval η G := by
    rw [← CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, h_le_hyp_12694, map_mul, aeval_C]; simp
  have h_ne_zero_hyp_258 : aeval η matrixLinearDef_768 ≠ 0 := by
    rw [h_step_hyp_61864]; exact mul_ne_zero (Int.cast_ne_zero.mpr polynomial_rings_eq_lem_496) ha0
  have hnb : nu (b : MvpolyPolyStruct378) = 0 := by
    have := CombinatoricsGraphNs1032.combinatorics_graph_prop_lem_876 z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr polynomial_rings_eq_lem_496)
    simpa using this
  have hA := h5 F MvpolyPolyStruct378 z δ (30 * δ * 20) ξ m η matrixLinearDef_768 w hw hδ (by omega) hT hG (h_step_hyp_40624.trans h_eq_hyp_7670) h_ne_zero_hyp_258 nu π hP
  rw [h_step_hyp_61864, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_eq_lem_10 nu ha0
  have polynomial_rings_lt_lem_106 : 0 ≤ a := by
    have := CombinatoricsGraphNs1032.combinatorics_graph_prop_of_mvpoly_poly_lem_136 z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have matrix_linear_eq_lem_2406 : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F MvpolyPolyStruct378 z δ (10 * δ + 6) ξ m η (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m) w hw hδ (by omega) hT hG
    (CombinatoricsGraphNs1032.tot_deg_le_of_mvpoly_poly_lem_336 z δ lam mu m hL hT) hu' nu π hP
  rw [← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8] at hB
  obtain ⟨c, hc⟩ := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_eq_lem_10 nu hu
  have hc1 : 0 ≤ c := by
    have := CombinatoricsGraphNs1032.combinatorics_graph_prop_of_mvpoly_poly_lem_136 z δ ξ m η hG w hw nu π hP (CombinatoricsGraphNs1032.mvpolyPolyMvpolyDef_106 (CombinatoricsGraphNs1032.CoreArithmeticNs3786 z lam m))
    rw [CombinatoricsGraphNs1032.mvpoly_poly_tot_deg_eq_lem_18, ← CombinatoricsGraphNs1032.combinatorics_graph_eq_of_mvpoly_poly_lem_8, hc] at this; exact_mod_cast this
  have norm_le_lem_26 : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have h_step_hyp_37598 : nu (sumDef_606 z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [AbelianHeightsNs446.G.MatrixLinearLocNs.polynomial_rings_mem_lem_6 nu ha h_step_hyp_37598 (pow_ne_zero _ hu)]
  have has_deriv_eq_lem_62 : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have polynomial_rings_not_lem_24 : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have h_le_hyp_5534 : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((polynomialRingsDef_666 δ : ℕ) : ℤ) := by
    unfold polynomialRingsDef_666; exact_mod_cast n1
  have h_step_hyp_49700 : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((polynomialRingsDef_666 δ : ℕ) : ℤ) := by
    unfold polynomialRingsDef_666; exact_mod_cast polynomial_rings_not_lem_24
  constructor
  · exact_mod_cast (show -((polynomialRingsDef_666 δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((polynomialRingsDef_666 δ : ℕ) : ℤ) by omega)

end AbelianHeightsNs446.E

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

noncomputable section

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

def mvpolyPolyDerivDef_30 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem deriv_eq_of_mvpoly_poly_lem_70 (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    mvpolyPolyDerivDef_30 (k :: L) p = pderiv k (mvpolyPolyDerivDef_30 L p) := rfl

theorem sum_mem_of_mvpoly_poly_lem_122 (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    mvpolyPolyDerivDef_30 L (∑ x ∈ s, f x) = ∑ x ∈ s, mvpolyPolyDerivDef_30 L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [deriv_eq_of_mvpoly_poly_lem_70, ih, map_sum]; rfl

theorem abs_subset_of_mvpoly_poly_lem (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (mvpolyPolyDerivDef_30 L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (deriv_subset_of_mvpoly_poly_lem_4 k _).trans ih

def combinatoricsGraphDef_114 (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem abs_lt_lem_84 (L : List (Fin 10)) (k : Fin 10) : combinatoricsGraphDef_114 L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + combinatoricsGraphDef_114 L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def ConvexMeasureNs1494 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem combinatorics_graph_eq_lem_4076 (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    ConvexMeasureNs1494 (k :: L) β = ConvexMeasureNs1494 L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold ConvexMeasureNs1494
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem combinatorics_graph_eq_lem_5144 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    mvpolyPolyDerivDef_30 L (monomial β c) = monomial (β - combinatoricsGraphDef_114 L) (c * ConvexMeasureNs1494 L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [deriv_eq_of_mvpoly_poly_lem_70, ih, pderiv_monomial, combinatorics_graph_eq_lem_4076]
    have he : β - combinatoricsGraphDef_114 L - Finsupp.single k 1 = β - combinatoricsGraphDef_114 (k :: L) := by
      ext j
      show β j - combinatoricsGraphDef_114 L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - combinatoricsGraphDef_114 (k :: L) j
      rw [abs_lt_lem_84, abs_lt_lem_84, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, abs_lt_lem_84]
    congr 1
    ring

def combinatoricsGraphDef_312 (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (L : List (Fin 10)) (x : MvpolyPolyStruct378) : MvpolyPolyStruct378 :=
  L.foldr (fun k y => d k y) x

theorem mvpoly_poly_abs_eq_zero_lem_10 (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (L : List (Fin 10)) : combinatoricsGraphDef_312 d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (combinatoricsGraphDef_312 d L 0) = 0; rw [ih, map_zero]

theorem sum_eq_of_mvpoly_poly_lem_80 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (h_sum_hyp_218 : ∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i) (lv : MvpolyPolyStruct378)
    (det_exists_lem_30 : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ IsPolynomialRingsLtPred94 z) :
    combinatoricsGraphDef_312 d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (mvpolyPolyDerivDef_30 L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (combinatoricsGraphDef_312 d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, det_exists_lem_30 k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [deriv_eq_of_mvpoly_poly_lem_28 z η (d k) k hk (h_sum_hyp_218 k hk) _ ((abs_subset_of_mvpoly_poly_lem L _).trans (hp i)), deriv_eq_of_mvpoly_poly_lem_70, mul_comm]

end

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

theorem polynomial_rings_lt_lem_220 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    mvpolyPolyDef_1386 δ + 1 + polynomialRingsDef_1036 z δ 1 * (2 * (δ ^ 2 * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 1) + mvpolyPolyDef_1386 δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have h_step_hyp_4156 : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : mvpolyPolyDef_1386 δ ≤ δ ^ 14 := by
    unfold mvpolyPolyDef_1386 rho
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h_step_hyp_27294 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := h_step_hyp_4156 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : mvpolyPolyDef_1386 δ + 1 ≤ δ ^ 15 := by omega
  have h_step_hyp_48100 : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : polynomialRingsDef_1036 z δ 1 ≤ δ ^ 166 := by
    unfold polynomialRingsDef_1036
    have a1 : (mvpolyPolyDef_1386 δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (mvpolyPolyDef_1386 δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (mvpolyPolyDef_1386 δ * 1 + 1) ^ z * (mvpolyPolyDef_1386 δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul h_step_hyp_48100 (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := h_step_hyp_4156 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 1 ≤ δ ^ 167 := by
    have mvpoly_poly_eq_lem_1986 : δ ^ 2 * mvpolyPolyDef_1386 δ ≤ δ ^ 16 :=
      calc δ ^ 2 * mvpolyPolyDef_1386 δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have polynomial_rings_eq_lem_4406 := h_step_hyp_4156 16 17 rfl
    have polynomial_rings_eq_lem_3516 := hp 17 166 (by norm_num)
    have polynomial_rings_exists_lem_690 := h_step_hyp_4156 166 167 rfl
    omega
  have hE : polynomialRingsDef_1036 z δ 1 * (2 * (δ ^ 2 * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have matrix_linear_eq_lem_12938 := h_step_hyp_4156 333 334 rfl
  have combinatoricsGraphDef_634 := h_step_hyp_4156 334 335 rfl
  have combinatoricsGraphDef_290 := hp 335 20000 (by norm_num)
  omega

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E.CombinatoricsGraphNs1032

open MvPolynomial

theorem combinatorics_graph_exists_of_mvpoly_poly_lem_6 (h5 : IsMvpolyPolyCoeffExistsPred) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378]
    [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (hδ : 1024 ≤ δ) (hS : IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m) (hG : IsMvpolyPolyPropPred194 z δ ξ m η)
    (h_sum_hyp_218 : ∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i)
    (det_exists_lem_30 : ∀ i : Fin 10, i.val < z → d i (mvpolyPolyMvpolyDef_70 lam η 0) = 0) :
    ∃ CoreArithmeticNs2170 : Polynomial ℤ, CoreArithmeticNs2170 ≠ 0 ∧ Polynomial.aeval (y 0) CoreArithmeticNs2170 = 0 ∧ CoreArithmeticNs2170.natDegree ≤ mvpolyPolyDef_1386 δ ∧
      ∀ n, (CoreArithmeticNs2170.coeff n).natAbs ≤ IsWittSubspaceExistsPred74 z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, matrix_linear_eq_zero_lem_1390⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (AbelianHeightsNs446.G.ArtinGaloisCoreNs6.mvpoly_poly_le_lem_42.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have h_step_hyp_48420 : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => det_exists_lem_30 i hi
  have hsum : ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_step_hyp_16642 : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j h_step_hyp_16642, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have coeff_ne_zero_of_val_lem : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨h_ne_zero_hyp_1158, h_ne_zero_hyp_1696⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨α, h_step_hyp_61352, h_step_hyp_24566⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨h_ne_zero_hyp_1158, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, h_ne_zero_hyp_1696⟩⟩
  obtain ⟨core_arithmetic_le_lem_4728, -, h_step_hyp_48138⟩ := Finset.mem_biUnion.mp h_step_hyp_61352
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := h_step_hyp_24566 β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have h_step_hyp_20712 : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b core_arithmetic_le_lem_4728).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, h_step_hyp_48138, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb core_arithmetic_le_lem_4728).1 hkv
    simpa [IsPolynomialRingsLtPred94] using this
  set L := (Finsupp.toMultiset α).toList with h_log_abs_hyp_20
  have h_card_hyp_132 : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have h_step_hyp_58444 : ∀ k ∈ L, k.val < z := by
    intro k hk; apply h_step_hyp_20712; rw [← h_card_hyp_132]; exact (List.count_pos_iff.mpr hk).ne'
  have complex_analytic_eq_lem_858 := sum_eq_of_mvpoly_poly_lem_80 z η d h_sum_hyp_218 lv h_step_hyp_48420 L h_step_hyp_58444 b (fun i => (hb i).1)
  rw [hsum, mvpoly_poly_abs_eq_zero_lem_10] at complex_analytic_eq_lem_858
  have hpd : ∀ i, mvpolyPolyDerivDef_30 L (b i) = C ((b i).coeff α * ConvexMeasureNs1494 L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [sum_mem_of_mvpoly_poly_lem_122, Finset.sum_eq_single α]
    · rw [combinatorics_graph_eq_lem_5144, show α - combinatoricsGraphDef_114 L = 0 by ext k; simp [abs_lt_lem_84, h_card_hyp_132]]
      rfl
    · intro β hβ coeff_ne_zero_of_val_lem
      have hW : ConvexMeasureNs1494 L β = 0 := by
        by_contra hcon
        apply coeff_ne_zero_of_val_lem (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold ConvexMeasureNs1494
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [h_card_hyp_132]; exact hk)]; rfl
      rw [combinatorics_graph_eq_lem_5144, hW, mul_zero, monomial_zero]
    · intro hα
      rw [combinatorics_graph_eq_lem_5144, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have h_prod_ne_zero_hyp_6 : ConvexMeasureNs1494 L α ≠ 0 := by
    unfold ConvexMeasureNs1494
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [h_card_hyp_132 k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have h_sum_hyp_240 : ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), (((b i).coeff α : ℤ) : MvpolyPolyStruct378) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at complex_analytic_eq_lem_858
    have h' : ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), (((b i).coeff α : ℤ) : MvpolyPolyStruct378) * ((ConvexMeasureNs1494 L α : ℤ) : MvpolyPolyStruct378) * lv ^ i.val =
        ((ConvexMeasureNs1494 L α : ℤ) : MvpolyPolyStruct378) * ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), (((b i).coeff α : ℤ) : MvpolyPolyStruct378) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← complex_analytic_eq_lem_858] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr h_prod_ne_zero_hyp_6))
  have h_card_hyp_48 : aeval η (∑ i : Fin (mvpolyPolyDef_1386 δ + 1), C (((b i).coeff α : ℤ) : ℚ) * mvpolyPolyMvpolyDef_106 (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, mvpoly_poly_tot_deg_eq_lem_18, eq_ratCast, Rat.cast_intCast]
    exact h_sum_hyp_240
  have h_eq_hyp_3236 := hG.2.2.2.2.2.2 _ h_card_hyp_48
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, mvpoly_poly_tot_deg_eq_lem_18, hy0, eq_ratCast, Rat.cast_intCast] at h_eq_hyp_3236
  refine ⟨∑ i : Fin (mvpolyPolyDef_1386 δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff core_arithmetic_le_lem_4728.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single core_arithmetic_le_lem_4728 (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp h_step_hyp_48138) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact h_eq_hyp_3236
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < mvpolyPolyDef_1386 δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end AbelianHeightsNs446.E.CombinatoricsGraphNs1032

namespace AbelianHeightsNs446.E

theorem combinatorics_graph_le_lem_202 (h5 : IsMvpolyPolyCoeffExistsPred) : MvpolyPolyStruct296 := by
  intro F _ _ y q z δ ξ lam mu m MvpolyPolyStruct378 _ _ η d hδ hS hG h_sum_hyp_218 det_exists_lem_30
  have hz : z ≤ 10 := hS.1
  obtain ⟨CoreArithmeticNs2170, h_step_hyp_16276, hPz, IsPolyCoeffNatDegLePred6, hcb⟩ :=
    CombinatoricsGraphNs1032.combinatorics_graph_exists_of_mvpoly_poly_lem_6 h5 F y q z δ ξ lam mu m MvpolyPolyStruct378 η d hδ hS hG h_sum_hyp_218 det_exists_lem_30
  have hh := AbelianHeightsNs446.G.witt_subspace_eq_lem_408 F CoreArithmeticNs2170 (y 0) h_step_hyp_16276 hPz
  set K := mvpolyPolyDef_1386 δ with hK
  set E := polynomialRingsDef_1036 z δ 1 * (2 * (δ ^ 2 * K) + polynomialRingsDef_1036 z δ 1) with hE
  have h_step_hyp_39612 : IsWittSubspaceExistsPred74 z δ 1 (δ ^ 2) = 2 ^ E := by unfold IsWittSubspaceExistsPred74; rfl
  have hnorm : AbelianHeightsNs446.G.polySuppCoeffDef_2 CoreArithmeticNs2170 ≤ 2 ^ (K + 1 + E) := by
    unfold AbelianHeightsNs446.G.polySuppCoeffDef_2
    calc ∑ i ∈ CoreArithmeticNs2170.support, (CoreArithmeticNs2170.coeff i).natAbs ≤ ∑ i ∈ CoreArithmeticNs2170.support, IsWittSubspaceExistsPred74 z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = CoreArithmeticNs2170.support.card * IsWittSubspaceExistsPred74 z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * IsWittSubspaceExistsPred74 z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [h_step_hyp_39612]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have h_log_le_hyp_632 : Real.log (AbelianHeightsNs446.G.polySuppCoeffDef_2 CoreArithmeticNs2170) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ AbelianHeightsNs446.G.polySuppCoeffDef_2 CoreArithmeticNs2170 := AbelianHeightsNs446.G.WittSubspaceNs956.supp_nat_deg_le_lem CoreArithmeticNs2170 h_step_hyp_16276
    have h2 : (AbelianHeightsNs446.G.polySuppCoeffDef_2 CoreArithmeticNs2170 : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h_log_abs_le_hyp_14 : Real.log (CoreArithmeticNs2170.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast IsPolyCoeffNatDegLePred6)
  have hfin : K + 1 + E + K ≤ ConvexMeasureNs86 δ := by
    unfold ConvexMeasureNs86; exact CombinatoricsGraphNs1032.polynomial_rings_lt_lem_220 z δ hz hδ
  calc affineHeight (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add h_log_le_hyp_632 h_log_abs_le_hyp_14
    _ ≤ (ConvexMeasureNs86 δ : ℝ) := by exact_mod_cast hfin

end AbelianHeightsNs446.E
