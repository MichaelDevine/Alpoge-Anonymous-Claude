module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly103
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open Polynomial

private theorem eval_lem_17 {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem eval_of_poly_coeff_lem {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem finset_eval_eq_of_ring_hom_lem {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (aux_sym_7719 : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h aux_sym_7719, map_zero]

private theorem finset_eval_eq_of_poly_lem_4 {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
    (φ : E →+* A) (n : ℕ) (Q : A[X]) (hQ : Q.natDegree ≤ n) :
    Q = ∑ e ∈ Finset.range (n + 1), C (Q.eval (φ (e : E))) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ := by
  classical
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((Finset.range (n + 1)).image fun e : ℕ => φ (e : E)) ?_ ?_
  · intro x hx
    obtain ⟨e', aux_sym_7719, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, finset_eval_eq_of_ring_hom_lem φ n e' e' aux_sym_7719 aux_sym_7719]
      simp
    · intro e he aux_sym_8036
      rw [eval_mul, finset_eval_eq_of_ring_hom_lem φ n e e' he aux_sym_7719]
      simp [aux_sym_8036]
    · intro h
      exact absurd aux_sym_7719 h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem aux_lem_23670 {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have h_step_16576 : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have h_step_24291 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, h_step_35766⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) h_step_16576 a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (h_step_24291.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have h_step_20619 : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, h_step_20619, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, h_step_20619, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp h_step_35766
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, eval_lem_17, hc,
      ← eval_lem_17]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem poly_power_series_ne_zero_lem (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ auxDef_682 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0 := by
  refine ⟨fun j => PowerSeries.C (PowerSeries.constantCoeff (u j)), fun j => ?_⟩
  refine ⟨by rw [pow_zero]; exact one_dvd _, by simp,
    (X - C (PowerSeries.constantCoeff (u j))).map C, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun P : E[X][X] => P.coeff 1) h
    simp [coeff_X_one] at h1
  · refine natDegree_map_le.trans ?_
    rw [natDegree_X_sub_C]
    nlinarith
  · rw [coeff_map, natDegree_C]
    exact Nat.zero_le _
  · rw [eval₂_map]
    simp [coeToPowerSeries.ringHom_apply, coe_C]

theorem aux_lem_4777 : polyPowerSeriesCardDef := by
  intro E _ _ ι _ u D₀ L p r hinj aux_sym_8036 h_step_22490
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact poly_power_series_ne_zero_lem E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h_step_48539 : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have h_step_16948 : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis h_step_48539 he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨aux_sym_3464, h_step_11261⟩ : ∃ aux_sym_3464 : ℕ → E[X], aux_sym_3464 = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have h_step_45493 : ∀ e ∈ Finset.range (n + 1), r e * aux_sym_3464 e = R := fun e he => by
    rw [h_step_11261, hR, Finset.mul_prod_erase _ _ he]
  have h_step_51560 : ∀ e ∈ Finset.range (n + 1), (aux_sym_3464 e).natDegree ≤ n * D₀ := by
    intro e he
    rw [h_step_11261]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' aux_sym_7719 =>
      (h_step_22490 e' (hsn e' (Finset.mem_of_mem_erase aux_sym_7719))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * aux_sym_3464 e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨aux_sym_7418, h_step_25290⟩ : ∃ aux_sym_7418 : (PowerSeries E)[X], aux_sym_7418 = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (aux_sym_3464 e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have h_step_23163 : W.map coeToPowerSeries.ringHom = aux_sym_7418 := by
    simp only [hW, h_step_25290, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have h_step_20553 : aux_sym_7418.natDegree ≤ n := by
    rw [h_step_25290]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (h_step_16948 e he).le
  have h_step_14138 : ∀ e' ∈ Finset.range (n + 1), aux_sym_7418.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (aux_sym_3464 e' : PowerSeries E) := by
    intro e' aux_sym_7719
    rw [h_step_25290, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, finset_eval_eq_of_ring_hom_lem (PowerSeries.C : E →+* PowerSeries E) n e' e' aux_sym_7719 aux_sym_7719]
      simp
    · intro e he aux_sym_8036
      rw [eval_mul, finset_eval_eq_of_ring_hom_lem (PowerSeries.C : E →+* PowerSeries E) n e e' he aux_sym_7719]
      simp [aux_sym_8036]
    · intro h
      exact absurd aux_sym_7719 h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have h_step_30869 : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have aux_sym_875 : f.coeff n = 1 := by
    rw [← h_step_30869]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨aux_sym_1305, aux_sym_706⟩ : ∃ aux_sym_1305 : PowerSeries E, aux_sym_1305 = ∏ j, -u j := ⟨_, rfl⟩
  have h_step_48660 : f.eval 0 = aux_sym_1305 := by
    rw [hf, Lagrange.eval_nodal, aux_sym_706]
    simp only [zero_sub]
  have h_step_54593 : PowerSeries.constantCoeff aux_sym_1305 ≠ 0 := by
    rw [aux_sym_706, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using aux_sym_8036 j 0 (Nat.zero_le _))
  have h_step_36492 : IsUnit aux_sym_1305 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr h_step_54593
  have h_step_44942 : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (h_step_22490 e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C aux_sym_1305 * aux_sym_7418 - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have h_step_44953 : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h_step_20553) ?_)
    exact (natDegree_C_mul_le _ _).trans h_step_30869.le
  have h_step_41706 : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (h_step_22490 e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(aux_sym_3464 e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, h_step_14138 e he, hf, Lagrange.eval_nodal,
        map_natCast, ← h_step_45493 e he, Polynomial.coe_mul, ← aux_sym_706]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have h_step_3241 : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [finset_eval_eq_of_poly_lem_4 (PowerSeries.C : E →+* PowerSeries E) n D h_step_44953, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (h_step_41706 e he) _
  have h_step_24291 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (aux_sym_7418.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (h_step_24291.trans (h_step_3241 n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, aux_sym_875, mul_one, map_sub, map_mul, h_step_44942] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, aux_sym_7418.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine aux_lem_23670 aux_sym_7418 (u j) L n hL h_step_20553 hlead ?_ ?_
    · have h1 := eval_of_poly_coeff_lem D _ (u j) h_step_3241
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact h_step_36492.dvd_mul_left.mp h1
    · have h1 := eval_of_poly_coeff_lem (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (h_step_3241 (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (h_step_24291.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, h_step_44942, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (h_step_24291.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : aux_sym_7418 = 0 := by rw [← h_step_23163, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((h_step_16948 e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (h_step_22490 e (hsn e he)).2.1
    have h2 := h_step_51560 e he
    nlinarith
  · rw [← eval_map, h_step_23163]
    exact (hσ j).1

end AuxNs3019.AuxNs6255
