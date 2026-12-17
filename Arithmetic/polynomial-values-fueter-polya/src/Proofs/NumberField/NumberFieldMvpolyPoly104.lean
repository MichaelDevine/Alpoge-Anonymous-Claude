module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq7
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq2

public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open NumberField Height Real Module Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

namespace NumberFieldMvpolyNs14

abbrev auxDef_13443 (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def aux_decl_293 (c : Fin d × Fin (n + 1) → auxDef_13443 d n) (z : Fin 2 → ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def mvpolyDef_217 (j : Fin (n + 1)) : MvPolynomial (auxDef_13443 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def aux_decl_171 (x : ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * mvpolyDef_217 j

def aux_sym_196 (a : Fin 3) : MvPolynomial (auxDef_13443 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def aux_sym_282 (z : Fin 2 → ℤ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  aux_decl_293 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * aux_decl_171 (z 0) - ∏ a : Fin 3, (aux_decl_293 Sum.inl z - aux_sym_196 a * aux_decl_171 (z 0))

def aux_sym_14 (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (auxDef_13443 d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * mvpolyDef_217 l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvpolyDef_217 j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (auxDef_13443 d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (mvpolyDef_217 l * aux_sym_14 i j l * ((aux_sym_196 0 - aux_sym_196 1) * (aux_sym_196 0 - aux_sym_196 2) * (aux_sym_196 1 - aux_sym_196 2))) - 1

def aux_sym_2690 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (auxDef_13443 d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = aux_sym_282 z) ∨ f = inverse i j l}

theorem mvpoly_aeval_lem_78 {Ω : Type} [CommRing Ω] (u : auxDef_13443 d n → Ω) (c : Fin d × Fin (n + 1) → auxDef_13443 d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (aux_decl_293 c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [aux_decl_293, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem mvpoly_aeval_lem_30 {Ω : Type} [CommRing Ω] (u : auxDef_13443 d n → Ω) (x : ℤ) : MvPolynomial.aeval u (aux_decl_171 x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [aux_decl_171, mvpolyDef_217, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem aux_sym_8542 {Ω : Type} [CommRing Ω] (u : auxDef_13443 d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (aux_sym_282 z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [aux_sym_282, map_sub, map_mul, map_pow, map_prod, mvpoly_aeval_lem_78, mvpoly_aeval_lem_30, aux_sym_196, MvPolynomial.aeval_X]

theorem mvpoly_aeval_eq_zero_lem_4 {Ω : Type} [CommRing Ω] (u : auxDef_13443 d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, aux_sym_14, mvpolyDef_217, aux_sym_196, hi]


section AuxNs5669
variable {k : Type} [Field k]

def aux_decl_447 (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def polySumDef_32 (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem coeff_sum_eq_lem_4 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((aux_decl_447 a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [aux_decl_447, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem coeff_sum_eq_lem_39 (b : Fin (n + 1) → k) (j : ℕ) :
    (polySumDef_32 b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [polySumDef_32, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem coeff_eq_lem_64 (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((aux_decl_447 a).coeff p.1).coeff p.2 = a p := by
  rw [coeff_sum_eq_lem_4, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem coeff_eq_lem_108 (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (polySumDef_32 b).coeff j = b j := by
  rw [coeff_sum_eq_lem_39, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem coeff_eq_zero_lem_54 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((aux_decl_447 a).coeff i).coeff j = 0 ∨ ∃ p, ((aux_decl_447 a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, coeff_eq_lem_64 a p⟩
  · refine Or.inl ?_
    rw [coeff_sum_eq_lem_4]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem coeff_eq_zero_lem_22 (b : Fin (n + 1) → k) (j : ℕ) :
    (polySumDef_32 b).coeff j = 0 ∨ ∃ q, (polySumDef_32 b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, coeff_eq_lem_108 b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [coeff_sum_eq_lem_39]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem poly_lt_lem_24 (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (aux_decl_447 a).natDegree < d := by
  have : (aux_decl_447 a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [coeff_sum_eq_lem_4, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem poly_coeff_le_lem_21 (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((aux_decl_447 a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_sum_eq_lem_4]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem poly_le_lem_128 (b : Fin (n + 1) → k) : (polySumDef_32 b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_sum_eq_lem_39]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem sum_eq_lem_819 (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (aux_decl_447 a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [aux_decl_447, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem eval_sum_eq_lem_8 (b : Fin (n + 1) → k) (x : k) :
    (polySumDef_32 b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [polySumDef_32, eval_finsetSum]

theorem coeff_eq_of_poly_lem_11 {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    aux_decl_447 (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact coeff_eq_lem_64 _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [coeff_sum_eq_lem_4, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem coeff_eq_of_poly_lem_67 {B : k[X]} (hB : B.natDegree ≤ n) :
    polySumDef_32 (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact coeff_eq_lem_108 _ ⟨j, h⟩
  · rw [coeff_sum_eq_lem_39, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end AuxNs5669

theorem of_finset_card_lem_10 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : auxDef_13443 d n → k) (hu : AuxNs434 (aux_sym_2690 T E i j l) u)
    (h_step_11691 : S 0) (hS : ∀ s, S (u s)) : polyFinsetCardDef_10 S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [mvpoly_aeval_eq_zero_lem_4] at hinv
  have aux_sym_8200 : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at aux_sym_8200
  obtain ⟨⟨hbl, hm⟩, ⟨aux_sym_3145, h_step_32407⟩, h12⟩ := aux_sym_8200
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : polySumDef_32 b ≠ 0 := fun h => hbl (by rw [← coeff_eq_lem_108 b l, h, coeff_zero])
  have h_step_43002 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → AuxNs6069 S d (2 * n) (aux_decl_447 c) (polySumDef_32 b) :=
    fun c hc => ⟨poly_lt_lem_24 hd c, fun i => (poly_coeff_le_lem_21 c i).trans (by omega), hB,
      (poly_le_lem_128 b).trans (by omega),
      fun i j => (coeff_eq_zero_lem_54 c i j).elim (fun h => h ▸ h_step_11691) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_eq_zero_lem_22 b j).elim (fun h => h ▸ h_step_11691) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (polySumDef_32 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (polySumDef_32 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
      _ ≤ (polySumDef_32 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (polySumDef_32 b).natDegree := card_roots' _
      _ ≤ n := poly_le_lem_128 b
  refine ⟨aux_decl_447 a, aux_decl_447 a', polySumDef_32 b, e, E ∪ R, h_step_43002 a fun p => hS _, h_step_43002 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_eq_lem_64 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_eq_lem_108]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy aux_sym_3145
      | exact absurd hxy.symm aux_sym_3145
      | exact absurd hxy h_step_32407
      | exact absurd hxy.symm h_step_32407
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_step_18620
    simp only [Finset.mem_union, not_or] at h_step_18620
    have hB0 : (polySumDef_32 b).eval (z 0 : k) ≠ 0 := fun h =>
      h_step_18620.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_step_18620.1, rfl⟩)
    rw [aux_sym_8542] at hr
    simp only [aux_sym_42, sum_eq_lem_819, eval_sum_eq_lem_8] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have aux_sym_8842 : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right aux_sym_8842]
    rw [← hr]
    field_simp
    ring

theorem coeff_sum_eq_of_poly_lem_24 {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← coeff_eq_of_poly_lem_11 hA hA']
  exact sum_eq_lem_819 _ x y

theorem eval_sum_eq_lem {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← coeff_eq_of_poly_lem_67 hB]
  exact eval_sum_eq_lem_8 _ x

theorem aux_lem_9275 {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : polyFinsetCardDef_10 S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : auxDef_13443 d n → k),
      AuxNs434 (aux_sym_2690 T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, h_step_18620, rfl⟩ | rfl)
  · rw [aux_sym_8542]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← coeff_sum_eq_of_poly_lem_24 hA.1 hA.2.1, ← coeff_sum_eq_of_poly_lem_24 hA'.1 hA'.2.1, ← eval_sum_eq_lem hA.2.2.2.1]
    obtain ⟨hB0, aux_sym_6589⟩ := hT z hz h_step_18620
    simp only [aux_sym_42] at aux_sym_6589
    rw [Fin.prod_univ_three] at aux_sym_6589 ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, aux_sym_6589, sub_self, mul_zero]
  · rw [mvpoly_aeval_eq_zero_lem_4]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have aux_sym_8036 : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at aux_sym_8036
    rw [inv_mul_cancel₀ aux_sym_8036, sub_self]

def aux_sym_270 {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (mvpolyCoeffSumDef_22 P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem aux_sym_270.mono (h : aux_sym_270 m r P) (hm : m ≤ m') (hr : r ≤ s) : aux_sym_270 m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem aux_sym_270.add (hP : aux_sym_270 m r P) (hQ : aux_sym_270 m s Q) : aux_sym_270 m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (aux_lem_16481 P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem aux_sym_270.aux_sym_60 (hP : aux_sym_270 m r P) (hQ : aux_sym_270 m s Q) : aux_sym_270 m (r + s) (P - Q) := by
  have hQ' : aux_sym_270 m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : mvpolyCoeffSumDef_22 (-Q) = mvpolyCoeffSumDef_22 Q := by simp [mvpolyCoeffSumDef_22]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem aux_sym_270.mul (hP : aux_sym_270 m r P) (hQ : aux_sym_270 m' s Q) : aux_sym_270 (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (aux_lem_26199 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem mvpoly_lem_139 (c : ℤ) (v : σ) : aux_sym_270 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [mvpolyCoeffSumDef_22, hc]
  · rw [mvpolyCoeffSumDef_22, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem aux_lem_12292 (v : σ) : aux_sym_270 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_139 1 v

theorem aux_sym_270.aux_sym_39 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, aux_sym_270 m (r x) (f x)) : aux_sym_270 m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_270, mvpolyCoeffSumDef_22]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem mvpoly_card_mem_of_finset_lem_2 {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    aux_sym_270 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (aux_sym_270.aux_sym_39 t fun x _ => mvpoly_lem_139 (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem aux_sym_270.aux_decl_140 (h : aux_sym_270 m r P) {t : ℝ} (hr : r ≤ exp t) : AuxNs302 m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [mvpolyCoeffSumDef_22, Nat.cast_sum]

end Small

theorem aux_le_lem_9743 {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem aux_lem_29224 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → auxDef_13443 d n) : aux_sym_270 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (aux_decl_293 c z) := by
  refine (mvpoly_card_mem_of_finset_lem_2 Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => aux_le_lem_9743 (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem aux_lem_7049 {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    aux_sym_270 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (aux_decl_171 (d := d) (n := n) x) := by
  refine (mvpoly_card_mem_of_finset_lem_2 (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : auxDef_13443 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem aux_lem_31945 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    aux_sym_270 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (aux_sym_282 (d := d) (n := n) z) := by
  have hA := aux_lem_29224 hdn hK hz Sum.inl
  have hA' := aux_lem_29224 hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := aux_lem_7049 (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, aux_sym_270 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (aux_decl_293 Sum.inl z - aux_sym_196 a * aux_decl_171 (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).aux_sym_60 ((aux_lem_12292 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [aux_sym_282, Fin.prod_univ_three, sq (aux_decl_293 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).aux_sym_60 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem aux_lem_18166 (i : Fin d) (j l : Fin (n + 1)) : aux_sym_270 7 17 (inverse i j l) := by
  have aux_sym_6647 : aux_sym_270 2 1 (0 : MvPolynomial (auxDef_13443 d n) ℤ) := ⟨by simp, by simp [mvpolyCoeffSumDef_22]⟩
  have h_step_51808 : aux_sym_270 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvpolyDef_217 j else 0 :
      MvPolynomial (auxDef_13443 d n) ℤ) := by
    split_ifs
    · exact ((aux_lem_12292 _).mul (aux_lem_12292 _)).mono le_rfl (by norm_num)
    · exact aux_sym_6647
  have hm : aux_sym_270 2 (1 * 1 + 1) (aux_sym_14 i j l) := ((aux_lem_12292 _).mul (aux_lem_12292 _)).aux_sym_60 h_step_51808
  have aux_sym_3898 : ∀ a b : Fin 3, aux_sym_270 1 (1 + 1) (aux_sym_196 (d := d) (n := n) a - aux_sym_196 b) :=
    fun a b => (aux_lem_12292 _).aux_sym_60 (aux_lem_12292 _)
  have aux_sym_3753 : aux_sym_270 7 1 (1 : MvPolynomial (auxDef_13443 d n) ℤ) := ⟨by simp, by simp [mvpolyCoeffSumDef_22]⟩
  have hb : aux_sym_270 1 1 (mvpolyDef_217 (d := d) l) := aux_lem_12292 _
  have h := (aux_lem_12292 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((aux_sym_3898 0 1).mul (aux_sym_3898 0 2)).mul (aux_sym_3898 1 2)))
  exact ((h.mono (by norm_num) le_rfl).aux_sym_60 aux_sym_3753).mono le_rfl (by norm_num)

theorem exp_le_lem (n : ℕ) {J : ℝ} (aux_sym_5952 : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have aux_sym_10106 : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end NumberFieldMvpolyNs14

open NumberFieldMvpolyNs14 in
theorem aux_sym_10178 : ∀ (G G' : ℕ → ℕ), aux_sym_5167.V.aux_sym_7037.Lift G G' → AuxNs5824 G → AuxNs641 G' polyFinsetCardDef_10 := by
  intro G G' hG zero d n J T hdn aux_sym_5952 hT h_step_15124
  obtain ⟨E, hE, i, j, l, u₀, h_step_22970⟩ := aux_lem_9275 h_step_15124
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_step_39017 : ∀ f ∈ aux_sym_2690 T E i j l, AuxNs302 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((aux_lem_31945 hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).aux_decl_140
        (exp_le_lem n aux_sym_5952)
    · exact ((aux_lem_18166 i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).aux_decl_140
        (exp_le_lem n aux_sym_5952)
  have hcard : Fintype.card (auxDef_13443 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, aux_sym_5389, h_step_46425, u, hF, hu, h_step_43670⟩ := zero _ _ (auxDef_13443 d n) _ hcard (by positivity) h_step_39017 ⟨u₀, h_step_22970⟩
  have h_step_49339 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.aux_le_lem_9459 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.aux_le_lem_4309 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.aux_sym_351 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.aux_sym_351 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.aux_sym_266 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.aux_sym_351 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.aux_sym_351 (g.aux_le_lem_6 hg) hc) (by norm_num)
  have h_step_48072 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_step_49339
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, aux_sym_5389, h_step_46425, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_49339), hF.2.trans h_step_48072⟩,
    of_finset_card_lem_10 _ hE u hu ?_ fun s => (h_step_43670 s).trans h_step_48072⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end AuxNs3019.AuxNs3895
