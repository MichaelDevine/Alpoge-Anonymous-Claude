module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.IntermediateFieldValuationNs61

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

section Values

variable {R : Type} [CommRing R]

lemma aux_eq_zero_lem_1364 (x : ℕ → R) : AuxNs44.val x [] = 0 := by simp [AuxNs44.val]

lemma prod_eq_of_list_lem_2 (x : ℕ → R) (m : Bool × List ℕ) (p : AuxNs44) :
    AuxNs44.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + AuxNs44.val x p := by
  simp [AuxNs44.val]

lemma aux_eq_lem_14841 (x : ℕ → R) (p q : AuxNs44) :
    AuxNs44.val x (p ++ q) = AuxNs44.val x p + AuxNs44.val x q := by
  simp [AuxNs44.val]

lemma aux_eq_lem_42 {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : AuxNs44) : f (AuxNs44.val x p) = AuxNs44.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [aux_eq_zero_lem_1364]
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma aux_eq_lem_4963 {x x' : ℕ → R} {p : AuxNs44} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    AuxNs44.val x p = AuxNs44.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma aeval_eq_lem_120 (x : ℕ → R) (p : AuxNs44) :
    AuxNs44.val x p = aeval x (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [aux_eq_lem_42]
  simp

lemma aux_sym_8186 (hL : mvpolyCoeffMultisetDef) (p q : AuxNs44) :
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_sym_60 q) = AuxNs44.val X p - AuxNs44.val X q ∧
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = AuxNs44.val X p * AuxNs44.val X q ∧
    (∀ l, AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_decl_81 l) = pderiv l (AuxNs44.val X p)) ∧
    (p.auxDef_130 = true ↔ AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma aux_lem_432 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) (p q : AuxNs44) :
    AuxNs44.val x (p.aux_sym_60 q) = AuxNs44.val x p - AuxNs44.val x q := by
  rw [aeval_eq_lem_120, (aux_sym_8186 hL p q).1, map_sub, ← aeval_eq_lem_120, ← aeval_eq_lem_120]

lemma aux_lem_585 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) (p q : AuxNs44) :
    AuxNs44.val x (p.mul q) = AuxNs44.val x p * AuxNs44.val x q := by
  rw [aeval_eq_lem_120, (aux_sym_8186 hL p q).2.1, map_mul, ← aeval_eq_lem_120, ← aeval_eq_lem_120]

lemma mvpoly_eq_lem_141 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) (p : AuxNs44) (l : ℕ) :
    AuxNs44.val x (p.aux_decl_81 l) = aeval x (pderiv l (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [aeval_eq_lem_120, (aux_sym_8186 hL p p).2.2.1]

lemma aux_eq_zero_lem_863 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) {p : AuxNs44}
    (h : p.auxDef_130 = true) : AuxNs44.val x p = 0 := by
  rw [aeval_eq_lem_120, (aux_sym_8186 hL p p).2.2.2.1 h, map_zero]

lemma mvpoly_ne_zero_lem_34 (hL : mvpolyCoeffMultisetDef) {p : AuxNs44} (h : p.auxDef_130 = false) :
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (aux_sym_8186 hL p p).2.2.2] at h0
  simp [h0] at h

lemma finset_list_eq_lem_9 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) : ∀ p q : List AuxNs44,
    AuxNs44.val x (AuxNs44.aux_decl_262 p q) =
      ∑ l ∈ Finset.range p.length, AuxNs44.val x (p.getD l []) * AuxNs44.val x (q.getD l [])
  | [], q => by simp [AuxNs44.aux_decl_262, aux_eq_zero_lem_1364]
  | a :: p, [] => by simp [AuxNs44.aux_decl_262, aux_eq_zero_lem_1364]
  | a :: p, b :: q => by
    rw [show AuxNs44.aux_decl_262 (a :: p) (b :: q) = a.mul b ++ AuxNs44.aux_decl_262 p q by simp [AuxNs44.aux_decl_262],
      aux_eq_lem_14841, aux_lem_585 hL, finset_list_eq_lem_9 hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma aux_sym_2946 {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma eq_zero_of_list_lem_5 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) (p q : List AuxNs44)
    (hq : ∀ b ∈ q, AuxNs44.val x b = 0) : AuxNs44.val x (AuxNs44.aux_decl_262 p q) = 0 := by
  rw [finset_list_eq_lem_9 hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases aux_sym_2946 q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, aux_eq_zero_lem_1364, mul_zero]

lemma prod_of_list_lem_7 (hL : mvpolyCoeffMultisetDef) (x : ℕ → R) (l : List AuxNs5049) :
    AuxNs44.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => AuxNs44.val x P.1).prod := by
  induction l with
  | nil => simp [AuxNs44.val]
  | cons P l ih => rw [List.foldr_cons, aux_lem_585 hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def mvpolyDef_242 {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma aux_eq_lem_3382 {ι : Type} (e : ι → ℕ) (p : AuxNs44)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (AuxNs44.val (mvpolyDef_242 e) p) = AuxNs44.val X p := by
  rw [aux_eq_lem_42]
  exact aux_eq_lem_4963 fun m hm i hi => by
    rw [mvpolyDef_242, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma aeval_eq_lem_83 {ι R : Type} [CommRing R] (e : ι → ℕ) (p : AuxNs44)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (AuxNs44.val (mvpolyDef_242 e) p) = AuxNs44.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, aux_eq_lem_3382 e p hp,
    ← aeval_eq_lem_120]

section AuxNs6858

variable {σ : Type}

def coeffSumDef_12 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_sum_eq_of_mvpoly_lem_20 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffSumDef_12 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma aux_le_lem_8735 (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_12 (P + Q) ≤ coeffSumDef_12 P + coeffSumDef_12 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_20 (s := P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_20 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_20 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma aux_eq_lem_10424 (P : MvPolynomial σ ℤ) : coeffSumDef_12 (-P) = coeffSumDef_12 P := by
  simp [coeffSumDef_12, support_neg]

lemma aux_eq_lem_9449 (d : σ →₀ ℕ) (c : ℤ) : coeffSumDef_12 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coeffSumDef_12, hc]
  · simp [coeffSumDef_12, support_monomial, hc]

lemma sum_le_of_finset_lem_21 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_12]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (aux_le_lem_8735 _ _).trans (by omega)

lemma aux_le_lem_3909 (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_12 (P * Q) ≤ coeffSumDef_12 P * coeffSumDef_12 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (sum_le_of_finset_lem_21 _ _).trans ?_
  calc ∑ a ∈ P.support, coeffSumDef_12 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_finset_lem_21 _ _).trans
          (by simp [aux_eq_lem_9449, Int.natAbs_mul])
    _ = coeffSumDef_12 P * coeffSumDef_12 Q := by rw [coeffSumDef_12, coeffSumDef_12, Finset.sum_mul_sum]

lemma mvpoly_eq_lem_82 : coeffSumDef_12 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', aux_eq_lem_9449]
  rfl

lemma prod_le_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_12 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSumDef_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_lem_82]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (aux_le_lem_3909 _ _).trans (Nat.mul_le_mul_left _ ih)

lemma aux_le_lem_4056 {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, coeffSumDef_12 (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ coeffSumDef_12 M.det ≤ s.factorial * B ^ s := by
  have h_step_56076 : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        coeffSumDef_12 (Equiv.Perm.sign σ' • Q) = coeffSumDef_12 Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, aux_eq_lem_10424]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(h_step_56076 σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (sum_le_of_finset_lem_21 _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), coeffSumDef_12 (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ h_step_36883 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(h_step_56076 σ' _).2]
          refine (prod_le_lem_11 _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma aux_sym_6714 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma mvpoly_prod_le_of_list_lem (e : σ → ℕ) (L : List ℕ) :
    ((L.map (mvpolyDef_242 e)).prod).totalDegree ≤ L.length ∧
      coeffSumDef_12 (L.map (mvpolyDef_242 e)).prod ≤ 1 := by
  induction L with
  | nil => simp [mvpoly_eq_lem_82]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (mvpolyDef_242 e i).totalDegree ≤ 1 ∧ coeffSumDef_12 (mvpolyDef_242 e i) ≤ 1 := by
      unfold mvpolyDef_242
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, aux_eq_lem_9449]; rfl⟩
      · simp [coeffSumDef_12]
    refine ⟨(totalDegree_mul _ _).trans ?_, (aux_le_lem_3909 _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma mvpoly_le_lem_249 (e : σ → ℕ) (E : ℕ) : ∀ p : AuxNs44, (∀ m ∈ p, m.2.length ≤ E) →
    (AuxNs44.val (mvpolyDef_242 e) p).totalDegree ≤ E ∧ coeffSumDef_12 (AuxNs44.val (mvpolyDef_242 e) p) ≤ p.length
  | [], _ => by simp [aux_eq_zero_lem_1364, coeffSumDef_12]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := mvpoly_prod_le_of_list_lem e m.2
    obtain ⟨h3, h4⟩ := mvpoly_le_lem_249 e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (mvpolyDef_242 e)).prod).totalDegree ≤ E ∧
        coeffSumDef_12 ((if m.1 then -1 else 1) * (m.2.map (mvpolyDef_242 e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, aux_eq_lem_10424]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [prod_eq_of_list_lem_2]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (aux_le_lem_8735 _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end AuxNs6858

lemma list_le_of_computable_lem {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (list_le_of_computable_lem h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma le_of_computable_lem_4 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma le_of_computable_lem_2 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma mvpoly_le_lem_13 {σ : Type} (e : σ → ℕ) {p : AuxNs44} {E : ℕ} (h : encode p ≤ E) :
    (AuxNs44.val (mvpolyDef_242 e) p).totalDegree ≤ E ∧ coeffSumDef_12 (AuxNs44.val (mvpolyDef_242 e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := mvpoly_le_lem_249 e E p fun m hm =>
    (length_le_encode _).trans ((le_of_computable_lem_2 m).trans ((list_le_of_computable_lem hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma aux_lem_19621 {σ : Type} (e : σ → ℕ) {p : AuxNs44} {E : ℕ} (h : encode p ≤ E) :
    aux_sym_388 E (AuxNs44.val (mvpolyDef_242 e) p) :=
  ⟨(mvpoly_le_lem_13 e h).1, (mvpoly_le_lem_13 e h).2.trans Nat.lt_two_pow_self.le⟩

def auxDef_2935 (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma aux_le_lem_249 (E : ℕ) : E ≤ auxDef_2935 E := by
  unfold auxDef_2935
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma aux_le_lem_9755 {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ auxDef_2935 E ∧ s.factorial * E ^ s ≤ 2 ^ auxDef_2935 E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold auxDef_2935; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold auxDef_2935; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma aux_lem_27346 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, aux_sym_6714 h hp, aux_sym_6714 h hq, h1, h2⟩

lemma aux_sym_6240 {a : ℕ} {L : List ℕ} {p : AuxNs44} :
    p.listDef_72 a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [AuxNs44.listDef_72]

lemma aux_lt_lem_447 {a : ℕ} {p : AuxNs44} (h : p.listDef_72 a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using aux_sym_6240.1 h m hm i hi

lemma aux_iff_lem_1970 {a : ℕ} {p : AuxNs44} :
    p.auxDef_159 a = true ↔ p.listDef_72 a [] = true ∧ p.auxDef_130 = false := by
  simp [AuxNs44.auxDef_159]

lemma aux_lem_253 (hL : mvpolyCoeffMultisetDef) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : AuxNs44}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.auxDef_130 = false) : AuxNs44.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : AuxNs44.val (mvpolyDef_242 (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    mvpoly_ne_zero_lem_34 hL hz (by rw [← aux_eq_lem_3382 _ p hr, h, map_zero])
  rw [← aeval_eq_lem_83 _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (AuxNs44.val (mvpolyDef_242 (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma aux_mem_lem_1421 {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : AuxNs44}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : AuxNs44.val x p ∈ S := by
  induction p with
  | nil => rw [aux_eq_zero_lem_1364]; exact zero_mem S
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma prod_le_lem_4 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma prod_lt_of_list_lem {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, h_step_19727⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (prod_le_lem_4 O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, h_step_19727⟩

lemma valuation_list_le_lem {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : AuxNs44, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (AuxNs44.val x p) < 1
  | [], _ => by simp [aux_eq_zero_lem_1364]
  | m :: p, h => by
    rw [prod_eq_of_list_lem_2]
    refine Valuation.map_add_lt _ ?_
      (valuation_list_le_lem O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact prod_lt_of_list_lem O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma aux_lt_lem_1046 {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma list_mem_lem_5 {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := list_mem_lem_5 B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma mem_of_list_lem_29 {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma mem_of_list_lem_24 {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma aux_eq_lem_7397 {K : Type} [Field K] (C : AuxNs4737) {x' : ℕ → K}
    (aux_sym_446 : ∀ q ∈ C.listDef_88, AuxNs44.val x' q = 0) {t : ℕ} (ht : t ∈ C.aux_sym_1281) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.listDef_88 := by
    simp only [AuxNs4737.listDef_88, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := aux_sym_446 _ hm
  simp [AuxNs44.val] at h
  linear_combination h

end aux_sym_5167.V.aux_sym_956.IntermediateFieldValuationNs61
