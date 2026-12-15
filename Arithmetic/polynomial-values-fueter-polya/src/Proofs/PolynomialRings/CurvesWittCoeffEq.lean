module

public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial

private theorem witt_coeff_eq_of_mvpoly_lem_8 {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem polynomial_rings_dvd_of_coeff_lem {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem polynomial_rings_eq_lem_7054 {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (matrix_linear_eq_zero_lem_1192 : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h matrix_linear_eq_zero_lem_1192, map_zero]

private theorem sum_mem_of_nat_deg_lem {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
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
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, polynomial_rings_eq_lem_7054 φ n e' e' matrix_linear_eq_zero_lem_1192 matrix_linear_eq_zero_lem_1192]
      simp
    · intro e he coeff_ne_zero_of_val_lem
      rw [eval_mul, polynomial_rings_eq_lem_7054 φ n e e' he matrix_linear_eq_zero_lem_1192]
      simp [coeff_ne_zero_of_val_lem]
    · intro h
      exact absurd matrix_linear_eq_zero_lem_1192 h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem norm_exists_of_nat_deg_lem_4 {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have h_step_hyp_18768 : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have h_step_hyp_27468 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, h_step_hyp_40506⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) h_step_hyp_18768 a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (h_step_hyp_27468.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have h_step_hyp_23300 : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, h_step_hyp_23300, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, h_step_hyp_23300, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp h_step_hyp_40506
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, witt_coeff_eq_of_mvpoly_lem_8, hc,
      ← witt_coeff_eq_of_mvpoly_lem_8]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem poly_card_ne_zero_lem (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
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

theorem abs_eq_lem_244 : InjCardCoeffStruct := by
  intro E _ _ ι _ u D₀ L p r hinj coeff_ne_zero_of_val_lem h_step_hyp_25432
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact poly_card_ne_zero_lem E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h_inj_hyp_300 : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have h_nat_deg_le_hyp_40 : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis h_inj_hyp_300 he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨PolynomialRingsNs748, h_le_hyp_3060⟩ : ∃ PolynomialRingsNs748 : ℕ → E[X], PolynomialRingsNs748 = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have h_mem_hyp_3514 : ∀ e ∈ Finset.range (n + 1), r e * PolynomialRingsNs748 e = R := fun e he => by
    rw [h_le_hyp_3060, hR, Finset.mul_prod_erase _ _ he]
  have h_deg_hyp_20 : ∀ e ∈ Finset.range (n + 1), (PolynomialRingsNs748 e).natDegree ≤ n * D₀ := by
    intro e he
    rw [h_le_hyp_3060]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' matrix_linear_eq_zero_lem_1192 =>
      (h_step_hyp_25432 e' (hsn e' (Finset.mem_of_mem_erase matrix_linear_eq_zero_lem_1192))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * PolynomialRingsNs748 e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨ConvexMeasureNs1494, h_prod_eq_hyp_8⟩ : ∃ ConvexMeasureNs1494 : (PowerSeries E)[X], ConvexMeasureNs1494 = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (PolynomialRingsNs748 e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have h_step_hyp_26202 : W.map coeToPowerSeries.ringHom = ConvexMeasureNs1494 := by
    simp only [hW, h_prod_eq_hyp_8, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have h_nat_deg_le_hyp_50 : ConvexMeasureNs1494.natDegree ≤ n := by
    rw [h_prod_eq_hyp_8]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (h_nat_deg_le_hyp_40 e he).le
  have h_mem_hyp_1134 : ∀ e' ∈ Finset.range (n + 1), ConvexMeasureNs1494.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (PolynomialRingsNs748 e' : PowerSeries E) := by
    intro e' matrix_linear_eq_zero_lem_1192
    rw [h_prod_eq_hyp_8, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, polynomial_rings_eq_lem_7054 (PowerSeries.C : E →+* PowerSeries E) n e' e' matrix_linear_eq_zero_lem_1192 matrix_linear_eq_zero_lem_1192]
      simp
    · intro e he coeff_ne_zero_of_val_lem
      rw [eval_mul, polynomial_rings_eq_lem_7054 (PowerSeries.C : E →+* PowerSeries E) n e e' he matrix_linear_eq_zero_lem_1192]
      simp [coeff_ne_zero_of_val_lem]
    · intro h
      exact absurd matrix_linear_eq_zero_lem_1192 h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have h_step_hyp_35008 : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have matrix_eq_lem_224 : f.coeff n = 1 := by
    rw [← h_step_hyp_35008]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ : ∃ linear_recurrence_eq_lem_96 : PowerSeries E, linear_recurrence_eq_lem_96 = ∏ j, -u j := ⟨_, rfl⟩
  have h_step_hyp_54962 : f.eval 0 = linear_recurrence_eq_lem_96 := by
    rw [hf, Lagrange.eval_nodal, core_arithmetic_eq_zero_lem_46]
    simp only [zero_sub]
  have h_ne_zero_hyp_2028 : PowerSeries.constantCoeff linear_recurrence_eq_lem_96 ≠ 0 := by
    rw [core_arithmetic_eq_zero_lem_46, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using coeff_ne_zero_of_val_lem j 0 (Nat.zero_le _))
  have h_step_hyp_41346 : IsUnit linear_recurrence_eq_lem_96 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr h_ne_zero_hyp_2028
  have h_le_hyp_12520 : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (h_step_hyp_25432 e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C linear_recurrence_eq_lem_96 * ConvexMeasureNs1494 - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have h_tot_deg_le_hyp_78 : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h_nat_deg_le_hyp_50) ?_)
    exact (natDegree_C_mul_le _ _).trans h_step_hyp_35008.le
  have h_step_hyp_47186 : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (h_step_hyp_25432 e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(PolynomialRingsNs748 e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, h_mem_hyp_1134 e he, hf, Lagrange.eval_nodal,
        map_natCast, ← h_mem_hyp_3514 e he, Polynomial.coe_mul, ← core_arithmetic_eq_zero_lem_46]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have h_step_hyp_3686 : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [sum_mem_of_nat_deg_lem (PowerSeries.C : E →+* PowerSeries E) n D h_tot_deg_le_hyp_78, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (h_step_hyp_47186 e he) _
  have h_step_hyp_27468 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (ConvexMeasureNs1494.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (h_step_hyp_27468.trans (h_step_hyp_3686 n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, matrix_eq_lem_224, mul_one, map_sub, map_mul, h_le_hyp_12520] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, ConvexMeasureNs1494.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine norm_exists_of_nat_deg_lem_4 ConvexMeasureNs1494 (u j) L n hL h_nat_deg_le_hyp_50 hlead ?_ ?_
    · have h1 := polynomial_rings_dvd_of_coeff_lem D _ (u j) h_step_hyp_3686
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact h_step_hyp_41346.dvd_mul_left.mp h1
    · have h1 := polynomial_rings_dvd_of_coeff_lem (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (h_step_hyp_3686 (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (h_step_hyp_27468.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, h_le_hyp_12520, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (h_step_hyp_27468.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : ConvexMeasureNs1494 = 0 := by rw [← h_step_hyp_26202, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((h_nat_deg_le_hyp_40 e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (h_step_hyp_25432 e (hsn e he)).2.1
    have h2 := h_deg_hyp_20 e he
    nlinarith
  · rw [← eval_map, h_step_hyp_26202]
    exact (hσ j).1

end Corollaries.Curves
