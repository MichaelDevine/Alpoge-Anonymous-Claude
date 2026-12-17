module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.General.AuxModule128

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
namespace NumberFieldMvpolyNs26
open Polynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Real

abbrev auxDef_13443 (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def aux_sym_4433 (u : auxDef_13443 d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def sumDef_50 (u : auxDef_13443 d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem sum_lt_lem_24 {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem coeff_lt_lem_3 (u : auxDef_13443 d n → k) (c : Fin 3) (j : ℕ) :
    (sumDef_50 u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [sumDef_50, finsetSum_coeff, coeff_monomial]
  exact sum_lt_lem_24 (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem coeff_lt_lem_4 (u : auxDef_13443 d n → k) (i j : ℕ) : ((aux_sym_4433 u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (aux_sym_4433 u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [aux_sym_4433, finsetSum_coeff, coeff_monomial]
    exact sum_lt_lem_24 (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact sum_lt_lem_24 (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem poly_le_lem_143 (u : auxDef_13443 d n → k) (c : Fin 3) : (sumDef_50 u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [coeff_lt_lem_3, dite_eq_right (by omega)]

theorem poly_lt_lem_4 (u : auxDef_13443 d n → k) (hd : 0 < d) : (aux_sym_4433 u).natDegree < d := by
  have : (aux_sym_4433 u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [coeff_lt_lem_4, dite_eq_right (by omega)]
    simp
  omega

theorem poly_coeff_le_lem_31 (u : auxDef_13443 d n → k) (i : ℕ) : ((aux_sym_4433 u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_lt_lem_4]
    split_ifs <;> first | omega | rfl

theorem eval_sum_eq_lem_12 (u : auxDef_13443 d n → k) (c : Fin 3) (v : k) :
    (sumDef_50 u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [sumDef_50, eval_finsetSum]

theorem sum_lem_185 (u : auxDef_13443 d n → k) (x y : k) : (aux_sym_4433 u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [aux_sym_4433, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev mvpolyDef_6 (x : auxDef_13443 d n) : MvPolynomial (auxDef_13443 d n) ℤ := MvPolynomial.X x

def mvpolySumDef_21 (z : Fin 2 → ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvpolyDef_6 (.inl (i, j))

def mvpolySumDef_40 (c : Fin 3) (a b : MvPolynomial (auxDef_13443 d n) ℤ) (e : ℕ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ j : Fin (n + 1), mvpolyDef_6 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def mvpolySumDef_7 (t : ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * mvpolyDef_6 (.inr (.inl (0, j)))

def aux_sym_282 (z : Fin 2 → ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  MvPolynomial.C (z 0) * (mvpolySumDef_21 z - mvpolyDef_6 (.inr (.inr 0)) * mvpolySumDef_7 (z 0)) *
    (mvpolySumDef_21 z - mvpolyDef_6 (.inr (.inr 1)) * mvpolySumDef_7 (z 0)) *
      mvpolySumDef_40 2 (mvpolySumDef_21 z) (mvpolySumDef_7 (z 0)) n - mvpolySumDef_40 1 (mvpolySumDef_21 z) (mvpolySumDef_7 (z 0)) (n + 2)

def aux_sym_14 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (auxDef_13443 d n) ℤ :=
  mvpolyDef_6 (.inl (i₀, j₀)) * mvpolyDef_6 (.inr (.inl (0, e))) -
    mvpolyDef_6 (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then mvpolyDef_6 (.inr (.inl (0, j₀))) else 0)

def mvpolyDef_283 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (auxDef_13443 d n) ℤ :=
  mvpolyDef_6 (.inr (.inr 2)) * (mvpolyDef_6 (.inr (.inr 0)) - mvpolyDef_6 (.inr (.inr 1))) *
    mvpolySumDef_40 1 (mvpolyDef_6 (.inr (.inr 0))) 1 n * mvpolySumDef_40 1 (mvpolyDef_6 (.inr (.inr 1))) 1 n *
      mvpolyDef_6 (.inr (.inl (0, e))) * aux_sym_14 i₀ i₁ j₀ e - 1

def aux_sym_2690 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (auxDef_13443 d n) ℤ) :=
  insert (mvpolyDef_283 i₀ i₁ j₀ e) (aux_sym_282 '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : auxDef_13443 d n → k)

theorem mvpoly_aeval_lem_48 (c : Fin 3) (a b : MvPolynomial (auxDef_13443 d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (mvpolySumDef_40 c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [mvpolySumDef_40]

theorem eval_sum_eq_lem_17 (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (sumDef_50 u c).eval (a / b) := by
  rw [eval_sum_eq_lem_12, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem mvpoly_aeval_eq_lem_80 (t : ℤ) : MvPolynomial.aeval u (mvpolySumDef_7 t) = (sumDef_50 u 0).eval (t : k) := by
  rw [eval_sum_eq_lem_12]
  simp [mvpolySumDef_7, mul_comm]

theorem mvpoly_aeval_eq_lem_40 (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (mvpolySumDef_21 z) = (aux_sym_4433 u).evalEval (z 0 : k) (z 1 : k) := by
  rw [sum_lem_185]
  simp [mvpolySumDef_21, mul_comm]

theorem aux_sym_8542 (z : Fin 2 → ℤ) (hb : (sumDef_50 u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (aux_sym_282 z) = (sumDef_50 u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z - u (.inr (.inr 0))) *
        (aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z - u (.inr (.inr 1))) *
          (sumDef_50 u 2).eval (aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z) -
        (sumDef_50 u 1).eval (aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z)) := by
  simp only [aux_sym_282, map_sub, map_mul, mvpoly_aeval_lem_48, mvpoly_aeval_eq_lem_80, mvpoly_aeval_eq_lem_40,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [eval_sum_eq_lem_17 u 2 hb le_rfl, eval_sum_eq_lem_17 u 1 hb (by omega)]
  have aux_sym_6589 : (aux_sym_4433 u).evalEval (z 0 : k) (z 1 : k) =
      aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z * (sumDef_50 u 0).eval (z 0 : k) := by
    rw [aux_sym_42, div_mul_cancel₀ _ hb]
  rw [show (aux_sym_4433 u).evalEval (z 0 : k) (z 1 : k) / (sumDef_50 u 0).eval (z 0 : k) =
    aux_sym_42 (aux_sym_4433 u) (sumDef_50 u 0) z from rfl, aux_sym_6589]
  ring

theorem aeval_lem_32 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (aux_sym_14 i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [aux_sym_14, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem mvpoly_aeval_eq_lem_72 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (mvpolyDef_283 i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (sumDef_50 u 1).eval (u (.inr (.inr 0))) * (sumDef_50 u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (aux_sym_14 i₀ i₁ j₀ e) - 1 := by
  simp only [mvpolyDef_283, map_sub, map_mul, map_one, mvpoly_aeval_lem_48, MvPolynomial.aeval_X]
  rw [eval_sum_eq_lem_17 u 1 one_ne_zero le_rfl, eval_sum_eq_lem_17 u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem of_finset_card_lem_18 {F : Type} [Field F] [CharZero F] (S : F → Prop) (h_step_11691 : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : auxDef_13443 d n → F) (hS : ∀ x, S (u x)) (hu : AuxNs434 (aux_sym_2690 T E i₀ i₁ j₀ e) u) :
    polyFinsetCardDef_17 S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [mvpoly_aeval_eq_lem_72, sub_eq_zero] at hinv
  have aux_sym_8036 := one_ne_zero (α := F)
  rw [← hinv] at aux_sym_8036
  simp only [mul_ne_zero_iff] at aux_sym_8036
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, h_step_16722⟩, hbe⟩, hm⟩ := aux_sym_8036
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((sumDef_50 u c).coeff j) := fun c j => by
    rw [coeff_lt_lem_3]
    split_ifs
    exacts [hS _, h_step_11691]
  have hB : sumDef_50 u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [coeff_lt_lem_3, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨aux_sym_4433 u, sumDef_50 u 0, sumDef_50 u 1, sumDef_50 u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (sumDef_50 u 0).eval (t : F) = 0),
    ⟨poly_lt_lem_4 u (Nat.zero_lt_of_lt i₀.isLt), fun i => (poly_coeff_le_lem_31 u i).trans
      (by omega), hB, (poly_le_lem_143 u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, h_step_16722, (poly_le_lem_143 u 1).trans (by omega), (poly_le_lem_143 u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [coeff_lt_lem_4]
    split_ifs
    exacts [hS _, h_step_11691, h_step_11691]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [coeff_lt_lem_4, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [coeff_lt_lem_3, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [aeval_lem_32, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (sumDef_50 u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (sumDef_50 u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (poly_le_lem_143 u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz h_step_18620
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at h_step_18620
    have hb : (sumDef_50 u 0).eval (z 0 : F) ≠ 0 := h_step_18620.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, h_step_18620.1⟩, rfl⟩)
    rw [aux_sym_8542 u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem exists_of_poly_finset_lem {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (h_step_51209 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (h_step_16722 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (aux_sym_42 A B z - α) * (aux_sym_42 A B z - β) * r.eval (aux_sym_42 A B z) = p.eval (aux_sym_42 A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : auxDef_13443 d n → k, AuxNs434 (aux_sym_2690 T E i₀ i₁ j₀ e) u := by
  have aux_sym_8036 : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) h_step_16722) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ aux_sym_8036).symm⟩
  set u : auxDef_13443 d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have aux_sym_8159 : ∀ c : Fin 3, sumDef_50 u c = ![B, p, r] c := by
    intro c
    ext j
    rw [coeff_lt_lem_3]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : aux_sym_4433 u = A := by
    ext i j
    rw [coeff_lt_lem_4]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((h_step_51209 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : sumDef_50 u 0 = B := aux_sym_8159 0
  have h1 : sumDef_50 u 1 = p := aux_sym_8159 1
  have h2 : sumDef_50 u 2 = r := aux_sym_8159 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, h_step_18620⟩, rfl⟩
  · rw [mvpoly_aeval_eq_lem_72, aeval_lem_32, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz h_step_18620
    rw [← h0] at hb
    rw [aux_sym_8542 u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section AuxNs6858
variable {σ : Type}

def AuxNs1035 (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ aux_sym_388 s P

theorem AuxNs1035.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : AuxNs1035 e s P) (he : e ≤ e') (hs : s ≤ s') :
    AuxNs1035 e' s' P :=
  ⟨h.1.trans he, (aux_lem_31905 σ σ s s' P 0).1 hs h.2⟩

theorem mvpoly_lem_140 (x : σ) : AuxNs1035 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (aux_lem_31905 σ σ 0 0 0 0).2.2.1 x⟩

theorem aux_lem_3742 (e s : ℕ) : AuxNs1035 e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (aux_lem_31905 σ σ s 0 0 0).2.1⟩

theorem mvpoly_lem_306 {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : AuxNs1035 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (aux_lem_31905 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem mvpoly_lem_242 (e s : ℕ) : AuxNs1035 e s (1 : MvPolynomial σ ℤ) := by
  simpa using (mvpoly_lem_306 (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem AuxNs1035.aux_sym_60 {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxNs1035 e s P) (hQ : AuxNs1035 e s Q) : AuxNs1035 e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (aux_lem_31905 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((aux_lem_31905 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem AuxNs1035.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxNs1035 e s P) (hQ : AuxNs1035 e' s' Q) :
    AuxNs1035 (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (aux_lem_31905 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem AuxNs1035.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : AuxNs1035 e s P) (m : ℕ) : AuxNs1035 (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (aux_lem_31905 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem card_sum_mem_of_mvpoly_lem_2 {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, AuxNs1035 e s (f i)) :
    AuxNs1035 e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := aux_lem_31905 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem AuxNs1035.aux_decl_140 {e s : ℕ} {P : MvPolynomial σ ℤ} (h : AuxNs1035 e s P) : AuxNs302 e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have aux_sym_4200 : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans aux_sym_4200)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end AuxNs6858

section AuxNs5374
variable {L : ℕ}

theorem aux_lem_27412 (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    AuxNs1035 1 ((2 * n + 1) * L + 2 * n + 2) (mvpolySumDef_21 (d := d) (n := n) z) := by
  have h_step_12338 : ∀ (i : Fin d) (j : Fin (n + 1)), AuxNs1035 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvpolyDef_6 (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((mvpoly_lem_306 ?_).mul (mvpoly_lem_140 _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := card_sum_mem_of_mvpoly_lem_2 Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    card_sum_mem_of_mvpoly_lem_2 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_step_12338 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem aux_lem_16454 {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    AuxNs1035 1 ((2 * n + 1) * L + 2 * n + 2) (mvpolySumDef_7 (d := d) (n := n) t) := by
  have h_step_12338 : ∀ j : Fin (n + 1), AuxNs1035 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * mvpolyDef_6 (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((mvpoly_lem_306 ?_).mul (mvpoly_lem_140 _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := card_sum_mem_of_mvpoly_lem_2 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_step_12338 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem of_mvpoly_lem_253 {s e : ℕ} {a b : MvPolynomial (auxDef_13443 d n) ℤ} (ha : AuxNs1035 1 s a) (hb : AuxNs1035 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : AuxNs1035 (e + 1) ((e + 1) * s + (n + 1)) (mvpolySumDef_40 c a b e) := by
  have h_step_12338 : ∀ j : Fin (n + 1), AuxNs1035 (e + 1) ((e + 1) * s)
      (mvpolyDef_6 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((mvpoly_lem_140 _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := card_sum_mem_of_mvpoly_lem_2 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_step_12338 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem mem_of_finset_lem_4 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ aux_sym_2690 T E i₀ i₁ j₀ e,
      AuxNs1035 ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : auxDef_13443 d n, AuxNs1035 1 S (mvpolyDef_6 x) := fun x => (mvpoly_lem_140 x).mono le_rfl (by omega)
  have h1 : AuxNs1035 1 S (1 : MvPolynomial (auxDef_13443 d n) ℤ) := mvpoly_lem_242 1 S
  rintro f (rfl | ⟨z, ⟨h_step_36618, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).aux_sym_60 (hX (.inr (.inr 1)))
    have hpα := of_mvpoly_lem_253 (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have h_step_16722 := of_mvpoly_lem_253 (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have h_step_51808 : AuxNs1035 1 S (if (i₀ : ℕ) = 0 then mvpolyDef_6 (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, aux_lem_3742 1 S]
    have aux_sym_2099 := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).aux_sym_60 ((hX (.inl (i₁, e))).mul h_step_51808)
    have aux_sym_8200 := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul h_step_16722).mul (hX (.inr (.inl (0, e))))).mul aux_sym_2099
    exact (aux_sym_8200.mono (by nlinarith) (by nlinarith)).aux_sym_60 (mvpoly_lem_242 _ _)
  · have hA := aux_lem_27412 (d := d) hdn (hz z h_step_36618)
    have hB := aux_lem_16454 (d := d) (n := n) (hz z h_step_36618 0)
    have hC : AuxNs1035 1 S (MvPolynomial.C (z 0) : MvPolynomial (auxDef_13443 d n) ℤ) :=
      (mvpoly_lem_306 ((hz z h_step_36618 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, AuxNs1035 2 (S + S + 1) (mvpolySumDef_21 (d := d) (n := n) z - mvpolyDef_6 x * mvpolySumDef_7 (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).aux_sym_60 ((hX x).mul hB)
    have h2 := of_mvpoly_lem_253 hA hB (by omega) le_rfl 2
    have h3 := of_mvpoly_lem_253 hA hB (by omega) (by omega : n ≤ n + 2) 1
    have aux_sym_8200 := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (aux_sym_8200.mono (by nlinarith) (by nlinarith)).aux_sym_60 (h3.mono (by nlinarith) (by nlinarith))

end AuxNs5374

section Bounds

theorem aux_le_lem_10679 {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def aux_sym_9884 (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem aux_le_lem_7435 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * aux_sym_9884 n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.aux_le_lem_9459 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.aux_sym_351 g1 g1
  have aux_sym_8244 : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.aux_le_lem_6 g2
  have aux_sym_10718 : n + 12 ≤ G^[12] n := hG.1.aux_le_lem_9459 12 n
  have aux_sym_1654 : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.aux_sym_351 aux_sym_10718 aux_sym_10718
  have aux_sym_4651 : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.aux_sym_351 aux_sym_1654 (hG.1.up aux_sym_10718 (by norm_num))
  have aux_sym_421 : 2 * aux_sym_9884 n ≤ G^[14] n := le_trans (by unfold aux_sym_9884; nlinarith) aux_sym_4651
  have aux_sym_9160 : G ((n + 3) ^ 2) * (2 * aux_sym_9884 n) ≤ G^[15] n := hG.1.aux_sym_351 (hG.1.up aux_sym_8244 (by norm_num)) aux_sym_421
  exact hG.le aux_sym_9160 (by norm_num)

theorem aux_lem_23 (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ aux_sym_9884 n * K := by
  unfold aux_sym_9884
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end NumberFieldMvpolyNs26

open Polynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Real NumberFieldMvpolyNs26 in
theorem aux_sym_6152 : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : AuxNs5824 G), AuxNs641 G' polyFinsetCardDef_17 := by
  intro G G' hG zero d n J T hdn aux_sym_5952 hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨aux_sym_1012, h_step_51209, hB0, h_step_6099, -, -⟩, h_step_30459, hαβ, hpα, h_step_16722, hp, hr, -, -, -, hE, h_step_42701⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact h_step_30459 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((h_step_51209 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (h_step_6099.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with aux_sym_8999
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := exists_of_poly_finset_lem (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) aux_sym_1012 h_step_51209 h_step_6099 hp hr hαβ hpα h_step_16722 h_step_42701 hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => aux_le_lem_10679 (hT z hz i)
  have hcard : Fintype.card (auxDef_13443 d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, h_step_41736, aux_sym_6589, h_step_43670⟩ := zero ((n + 3) ^ 2) _ (auxDef_13443 d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (mem_of_finset_lem_4 hdn hz f hf).aux_decl_140) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have h_step_24797 : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := aux_le_lem_7435 hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        aux_sym_9884 n * (2 * J) := by
      have := aux_lem_23 n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((aux_sym_9884 n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (aux_sym_9884 n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * aux_sym_9884 n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (aux_sym_9884 n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * aux_sym_9884 n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have h_step_49339 : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold aux_sym_9884; omega)) hN
  refine ⟨F, _, _, ⟨h_step_41736.1.trans h_step_49339, h_step_41736.2.trans key⟩,
    of_finset_card_lem_18 _ ?_ (by omega) rfl v (fun x => (h_step_43670 x).trans key) aux_sym_6589⟩
  simp only [logHeight₁_zero]
  positivity

end AuxNs3019.AuxNs3895
