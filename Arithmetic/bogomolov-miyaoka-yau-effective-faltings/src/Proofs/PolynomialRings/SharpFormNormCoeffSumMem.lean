module
public import Proofs.MatrixLinear.SharpFormSize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)

namespace PolynomialRingsNormNs

section Norm
variable {σ τ : Type}

theorem coeff_sum_mem_of_mvpoly_poly_lem_40 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyPolySuppDef_48 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold mvpolyPolySuppDef_48
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_40 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_40 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem sum_le_of_mvpoly_poly_lem_54 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_48]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_48]
  · simp [mvpolyPolySuppDef_48, support_monomial, hc]

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P * Q) ≤ mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  unfold mvpolyPolySuppDef_48
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul]

theorem prod_le_of_mvpoly_poly_lem_6 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', mvpoly_poly_supp_eq_zero_lem_6]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (n : ℕ) : mvpolyPolySuppDef_48 (P ^ n) ≤ mvpolyPolySuppDef_48 P ^ n := by
  simpa using prod_le_of_mvpoly_poly_lem_6 (Finset.range n) fun _ => P

theorem tot_deg_le_of_mvpoly_poly_lem_38 {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      mvpolyPolySuppDef_48 (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ mvpolyPolySuppDef_48 P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have h_step_hyp_35008 : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have h_step_hyp_55772 : ∀ v, mvpolyPolySuppDef_48 (f v) ≤ B := by
    rintro (k | t)
    · show mvpolyPolySuppDef_48 (C (q k)) ≤ B
      rw [← monomial_zero', mvpoly_poly_supp_eq_zero_lem_6]
      exact hq k
    · show mvpolyPolySuppDef_48 (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, mvpoly_poly_supp_eq_zero_lem_6]
      exact hB
  have h_abs_hyp_36 : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      mvpolyPolySuppDef_48 (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have IsPolyCoeffNatDegLePred6 : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans IsPolyCoeffNatDegLePred6)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (h_step_hyp_35008 v)
    · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
      rw [← monomial_zero', mvpoly_poly_supp_eq_zero_lem_6]
      refine Nat.mul_le_mul_left _ ?_
      refine (prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_
      calc ∏ v ∈ m.support, mvpolyPolySuppDef_48 (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (h_step_hyp_55772 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB IsPolyCoeffNatDegLePred6
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (h_abs_hyp_36 m hm).1)
  · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    rw [mvpolyPolySuppDef_48, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h_abs_hyp_36 m hm).2

end Norm

section ArtinGaloisNs1996
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev mvpolyPolyDef_50 := Σ o : κ, (φ o).support

def generic (o : κ) : MvPolynomial (mvpolyPolyDef_50 φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def coeffDef_2 (k : mvpolyPolyDef_50 φ) : ℤ := (φ k.1).coeff k.2

theorem abelian_heights_eq_lem_2790 (o : κ) :
    subst (fun k => (coeffDef_2 φ k : ℚ)) (generic φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [generic, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [coeffDef_2, Finsupp.prod]

theorem matrix_linear_eq_lem_7446 (k : mvpolyPolyDef_50 φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (mvpolyPolyDef_50 φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem card_sum_le_lem_158 {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    mvpolyPolySuppDef_48 (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  simp [mvpoly_poly_supp_eq_zero_lem_6]

theorem card_supp_le_of_mvpoly_poly_lem_30 [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases core_arithmetic_eq_lem_15176 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176
      · simp [Finsupp.notMem_support_iff.mp core_arithmetic_eq_lem_15176]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem card_supp_tot_deg_le_lem (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (generic φ o).totalDegree ≤ D + 1 ∧ mvpolyPolySuppDef_48 (generic φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : generic φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => matrix_linear_eq_lem_7446 φ _ _
    rw [h]
    exact (card_sum_le_lem_158 _ _).trans (Finset.card_attach).le

theorem card_supp_le_of_tot_deg_lem [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : Bounded2 ((D + 1) * 2 ^ (a + 2)) (generic φ o) := by
  obtain ⟨h1, h2⟩ := card_supp_tot_deg_le_lem φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change mvpolyPolySuppDef_48 (generic φ o) ≤ _
  calc mvpolyPolySuppDef_48 (generic φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (card_supp_le_of_mvpoly_poly_lem_30 _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end ArtinGaloisNs1996

section Growth

theorem core_arithmetic_le_lem_5170 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem core_arithmetic_le_lem_5722 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem mono_abs_le_lem_16 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem mono_abs_eq_lem_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem abelian_heights_le_lem_24 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  exact Nat.mul_le_mul hx hy

theorem abelian_heights_le_lem_76 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem abelian_heights_le_lem_190 (h_le_hyp_5482 : WittSubspaceNs66.IsCoreArithmeticLePred296) (a L : ℕ) :
    (size L + 1) * (WittSubspaceNs66.coreArithmeticDef_1626 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := mono_abs_eq_lem_14 le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (core_arithmetic_le_lem_5722 (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (core_arithmetic_le_lem_5722 (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := abelian_heights_le_lem_24 hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (core_arithmetic_le_lem_5722 (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := mono_abs_eq_lem_14 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (core_arithmetic_le_lem_5170 2).trans (core_arithmetic_le_lem_5722 (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := mono_abs_eq_lem_14 hsum htwo
  have matrix_linear_eq_lem_5150 : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have core_arithmetic_le_of_exp_norm_lem := ((h_le_hyp_5482 _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (abelian_heights_le_lem_76 hbase matrix_linear_eq_lem_5150)
  have h_step_hyp_27502 : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (core_arithmetic_le_lem_5722 (by omega))
  exact (abelian_heights_le_lem_24 h_step_hyp_27502 core_arithmetic_le_of_exp_norm_lem).trans (core_arithmetic_le_lem_5722 (by omega))

end Growth

end PolynomialRingsNormNs

open PolynomialRingsNormNs in
theorem mvpoly_poly_eq_lem_1728 : PolynomialRingsNormNs := by
  classical
  intro h_le_hyp_5482 h_step_hyp_12922 a X L K ι _ _ _ T ρ h x hι h_lt_hyp_154 hX hρ hh h_step_hyp_35400
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have IsPolyCoeffNatDegLePred6 : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, mvpolyPolySuppDef_48 (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => card_supp_le_of_tot_deg_lem φ a (size L) hι o (IsPolyCoeffNatDegLePred6 o)
  have h_step_hyp_50270 : IsMvpolyPolyPropPred238 T (fun i => subst (fun k => (coeffDef_2 φ k : ℚ)) (generic φ (some i))) x := by
    simp only [abelian_heights_eq_lem_2790]
    refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 hrel => h_step_hyp_35400.2 v core_arithmetic_eq_lem_15176 fun i hi => ?_⟩
    · rw [hcast]
      exact h_step_hyp_35400.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := h_step_hyp_12922 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (mvpolyPolyDef_50 φ) ι
    (fun k => (coeffDef_2 φ k : ℚ)) T (fun i => generic φ (some i)) (generic φ none) x hcard (fun i => hb (some i))
    (hb none) h_step_hyp_50270
  set N := (WittSubspaceNs66.coreArithmeticDef_1626 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have mvpoly_poly_coeff_eq_lem_106 := polynomial_rings_eq_of_mvpoly_poly_lem_142 (coeffDef_2 φ) P
  have hB : ∀ k, (coeffDef_2 φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨h_step_hyp_19510, h_nat_deg_hyp_20⟩ := tot_deg_le_of_mvpoly_poly_lem_38 (coeffDef_2 φ) hX1 hB P hPb.1
  have h_log_norm_eventually_hyp := abelian_heights_le_lem_190 h_le_hyp_5482 a L
  rw [← hN] at h_log_norm_eventually_hyp
  refine ⟨aeval (Sum.elim (fun k => C (coeffDef_2 φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h_ne_zero_hyp_604
    apply hP0
    rw [← mvpoly_poly_coeff_eq_lem_106, h_ne_zero_hyp_604, map_zero]
  · exact h_step_hyp_19510.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h_log_norm_eventually_hyp)
  · calc _ ≤ mvpolyPolySuppDef_48 P * (X ^ size L) ^ N := h_nat_deg_hyp_20
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) h_log_norm_eventually_hyp
  · have hh' : aeval x (subst (fun k => (coeffDef_2 φ k : ℚ)) (generic φ none)) = aeval x h := by
      rw [abelian_heights_eq_lem_2790]
      exact hcast _ _
    rw [hh', ← mvpoly_poly_coeff_eq_lem_106, hcast] at hPz
    exact hPz

end Arithmetic2.V.SharpForm
