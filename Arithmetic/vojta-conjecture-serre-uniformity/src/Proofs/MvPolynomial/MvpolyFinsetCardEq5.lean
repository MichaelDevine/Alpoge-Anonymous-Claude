module
public import Proofs.Derivation.DerivationMvpolyPoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

namespace AuxNs5085

section Norm
variable {σ τ : Type}

theorem coeff_sum_eq_of_mvpoly_lem_52 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyCoeffSumDef_18 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold mvpolyCoeffSumDef_18
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_52 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_52 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_52 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem sum_le_of_mvpoly_finset_lem_16 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_18]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_10125 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_18 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyCoeffSumDef_18]
  · simp [mvpolyCoeffSumDef_18, support_monomial, hc]

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  unfold mvpolyCoeffSumDef_18
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, aux_lem_10125, Int.natAbs_mul]

theorem prod_le_of_mvpoly_finset_lem_3 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', aux_lem_10125]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem le_of_mvpoly_lem_84 (P : MvPolynomial σ ℤ) (n : ℕ) : mvpolyCoeffSumDef_18 (P ^ n) ≤ mvpolyCoeffSumDef_18 P ^ n := by
  simpa using prod_le_of_mvpoly_finset_lem_3 (Finset.range n) fun _ => P

theorem mvpoly_aeval_le_lem_5 {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      mvpolyCoeffSumDef_18 (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ mvpolyCoeffSumDef_18 P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have h_step_30869 : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have h_step_49396 : ∀ v, mvpolyCoeffSumDef_18 (f v) ≤ B := by
    rintro (k | t)
    · show mvpolyCoeffSumDef_18 (C (q k)) ≤ B
      rw [← monomial_zero', aux_lem_10125]
      exact hq k
    · show mvpolyCoeffSumDef_18 (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, aux_lem_10125]
      exact hB
  have h_step_12338 : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      mvpolyCoeffSumDef_18 (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have aux_sym_8921 : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans aux_sym_8921)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (h_step_30869 v)
    · refine (le_of_mvpoly_lem_131 _ _).trans ?_
      rw [← monomial_zero', aux_lem_10125]
      refine Nat.mul_le_mul_left _ ?_
      refine (prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_
      calc ∏ v ∈ m.support, mvpolyCoeffSumDef_18 (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (h_step_49396 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB aux_sym_8921
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (h_step_12338 m hm).1)
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    rw [mvpolyCoeffSumDef_18, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h_step_12338 m hm).2

end Norm

section AuxNs4317
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev auxDef_256 := Σ o : κ, (φ o).support

def aux_sym_7162 (o : κ) : MvPolynomial (auxDef_256 φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def aux_decl_325 (k : auxDef_256 φ) : ℤ := (φ k.1).coeff k.2

theorem aux_eq_lem_14365 (o : κ) :
    subst (fun k => (aux_decl_325 φ k : ℚ)) (aux_sym_7162 φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [aux_sym_7162, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [aux_decl_325, Finsupp.prod]

theorem aux_lem_17448 (k : auxDef_256 φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (auxDef_256 φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem card_sum_le_lem_68 {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    mvpolyCoeffSumDef_18 (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  simp [aux_lem_10125]

theorem aux_le_lem_8643 [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases aux_sym_6589 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) aux_sym_6589
      · simp [Finsupp.notMem_support_iff.mp aux_sym_6589]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem mvpoly_card_le_lem_11 (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (aux_sym_7162 φ o).totalDegree ≤ D + 1 ∧ mvpolyCoeffSumDef_18 (aux_sym_7162 φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : aux_sym_7162 φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => aux_lem_17448 φ _ _
    rw [h]
    exact (card_sum_le_lem_68 _ _).trans (Finset.card_attach).le

theorem of_mvpoly_lem_147 [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : aux_sym_388 ((D + 1) * 2 ^ (a + 2)) (aux_sym_7162 φ o) := by
  obtain ⟨h1, h2⟩ := mvpoly_card_le_lem_11 φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change mvpolyCoeffSumDef_18 (aux_sym_7162 φ o) ≤ _
  calc mvpolyCoeffSumDef_18 (aux_sym_7162 φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (aux_le_lem_8643 _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem aeval_of_mvpoly_lem_11 {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end AuxNs4317

section Growth

theorem aux_le_lem_8039 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem aux_lem_28060 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem aux_eq_lem_9961 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem aux_lem_29836 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [aux_eq_lem_9961]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem aux_lem_718 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [aux_eq_lem_9961]
  exact Nat.mul_le_mul hx hy

theorem aux_le_lem_607 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem aux_sym_1741 (h_step_19720 : AuxNs391.auxDef_8382) (a L : ℕ) :
    (size L + 1) * (AuxNs391.aux_sym_6031 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := aux_lem_29836 le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (aux_lem_28060 (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (aux_lem_28060 (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := aux_lem_718 hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (aux_lem_28060 (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := aux_lem_29836 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (aux_le_lem_8039 2).trans (aux_lem_28060 (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := aux_lem_29836 hsum htwo
  have aux_sym_4200 : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have aux_sym_6565 := ((h_step_19720 _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (aux_le_lem_607 hbase aux_sym_4200)
  have h_step_24322 : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (aux_lem_28060 (by omega))
  exact (aux_lem_718 h_step_24322 aux_sym_6565).trans (aux_lem_28060 (by omega))

end Growth

end AuxNs5085

open AuxNs5085 in
theorem aux_sym_7201 : AuxNs5085 := by
  classical
  intro h_step_19720 h_step_11403 a X L K ι _ _ _ T ρ h x hι h_step_4123 hX hρ hh h_step_31211
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have aux_sym_8921 : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, mvpolyCoeffSumDef_18 (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => of_mvpoly_lem_147 φ a (size L) hι o (aux_sym_8921 o)
  have h_step_44498 : mvpolyFinsetAevalDef_14 T (fun i => subst (fun k => (aux_decl_325 φ k : ℚ)) (aux_sym_7162 φ (some i))) x := by
    simp only [aux_eq_lem_14365]
    refine ⟨fun i hi => ?_, fun v aux_sym_6589 hrel => h_step_31211.2 v aux_sym_6589 fun i hi => ?_⟩
    · rw [hcast]
      exact h_step_31211.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := h_step_11403 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (auxDef_256 φ) ι
    (fun k => (aux_decl_325 φ k : ℚ)) T (fun i => aux_sym_7162 φ (some i)) (aux_sym_7162 φ none) x hcard (fun i => hb (some i))
    (hb none) h_step_44498
  set N := (AuxNs391.aux_sym_6031 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have aux_sym_5060 := aeval_of_mvpoly_lem_11 (aux_decl_325 φ) P
  have hB : ∀ k, (aux_decl_325 φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨h_step_17269, h_step_22423⟩ := mvpoly_aeval_le_lem_5 (aux_decl_325 φ) hX1 hB P hPb.1
  have h_step_41657 := aux_sym_1741 h_step_19720 a L
  rw [← hN] at h_step_41657
  refine ⟨aeval (Sum.elim (fun k => C (aux_decl_325 φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h_step_17208
    apply hP0
    rw [← aux_sym_5060, h_step_17208, map_zero]
  · exact h_step_17269.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h_step_41657)
  · calc _ ≤ mvpolyCoeffSumDef_18 P * (X ^ size L) ^ N := h_step_22423
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) h_step_41657
  · have hh' : aeval x (subst (fun k => (aux_decl_325 φ k : ℚ)) (aux_sym_7162 φ none)) = aeval x h := by
      rw [aux_eq_lem_14365]
      exact hcast _ _
    rw [hh', ← aux_sym_5060, hcast] at hPz
    exact hPz

end aux_sym_5167.V.AuxNs1303
