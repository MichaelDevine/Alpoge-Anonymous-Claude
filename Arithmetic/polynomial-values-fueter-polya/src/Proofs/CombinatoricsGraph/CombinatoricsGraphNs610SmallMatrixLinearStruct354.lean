module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.PolynomialRings.Sized2CoeffAbsMemPart2
public import Proofs.PolynomialRings.Sized2CoeffAbsMem

public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Module Polynomial Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

namespace CombinatoricsGraphSmallNs

abbrev MatrixLinearStruct354 (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def IsAbsPropPred (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n) (z : Fin 2 → ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def mvpolyPolyDef_910 (j : Fin (n + 1)) : MvPolynomial (MatrixLinearStruct354 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def sum_le_lem_4 (x : ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * mvpolyPolyDef_910 j

def matrix_linear_exists_of_poly_lem (a : Fin 3) : MvPolynomial (MatrixLinearStruct354 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def mvpolyPolyAbsDef_2 (z : Fin 2 → ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  IsAbsPropPred (fun p => Sum.inr (Sum.inl p)) z ^ 2 * sum_le_lem_4 (z 0) - ∏ a : Fin 3, (IsAbsPropPred Sum.inl z - matrix_linear_exists_of_poly_lem a * sum_le_lem_4 (z 0))

def mvpolyPolyMvpolyDef (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * mvpolyPolyDef_910 l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvpolyPolyDef_910 j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (mvpolyPolyDef_910 l * mvpolyPolyMvpolyDef i j l * ((matrix_linear_exists_of_poly_lem 0 - matrix_linear_exists_of_poly_lem 1) * (matrix_linear_exists_of_poly_lem 0 - matrix_linear_exists_of_poly_lem 2) * (matrix_linear_exists_of_poly_lem 1 - matrix_linear_exists_of_poly_lem 2))) - 1

def mvpolyPolyDef_368 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (MatrixLinearStruct354 d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = mvpolyPolyAbsDef_2 z) ∨ f = inverse i j l}

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_166 {Ω : Type} [CommRing Ω] (u : MatrixLinearStruct354 d n → Ω) (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (IsAbsPropPred c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [IsAbsPropPred, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_70 {Ω : Type} [CommRing Ω] (u : MatrixLinearStruct354 d n → Ω) (x : ℤ) : MvPolynomial.aeval u (sum_le_lem_4 x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [sum_le_lem_4, mvpolyPolyDef_910, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem sum_eq_of_mvpoly_poly_lem_72 {Ω : Type} [CommRing Ω] (u : MatrixLinearStruct354 d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (mvpolyPolyAbsDef_2 z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, map_pow, map_prod, combinatorics_graph_prop_of_mvpoly_poly_lem_166, combinatorics_graph_prop_of_mvpoly_poly_lem_70, matrix_linear_exists_of_poly_lem, MvPolynomial.aeval_X]

theorem mvpoly_poly_eq_zero_lem_100 {Ω : Type} [CommRing Ω] (u : MatrixLinearStruct354 d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, mvpolyPolyMvpolyDef, mvpolyPolyDef_910, matrix_linear_exists_of_poly_lem, hi]


section CoreArithmeticNs3330
variable {k : Type} [Field k]

def artin_galois_exists_lem_20 (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def coeffSumDef_18 (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem combinatorics_graph_eq_of_coeff_sum_lem (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((artin_galois_exists_lem_20 a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [artin_galois_exists_lem_20, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem combinatorics_graph_eq_of_coeff_sum_lem_2 (b : Fin (n + 1) → k) (j : ℕ) :
    (coeffSumDef_18 b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [coeffSumDef_18, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem coeff_eq_lem_326 (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((artin_galois_exists_lem_20 a).coeff p.1).coeff p.2 = a p := by
  rw [combinatorics_graph_eq_of_coeff_sum_lem, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem coeff_exists_lem_48 (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (coeffSumDef_18 b).coeff j = b j := by
  rw [combinatorics_graph_eq_of_coeff_sum_lem_2, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem coeff_exists_lem_74 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((artin_galois_exists_lem_20 a).coeff i).coeff j = 0 ∨ ∃ p, ((artin_galois_exists_lem_20 a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, coeff_eq_lem_326 a p⟩
  · refine Or.inl ?_
    rw [combinatorics_graph_eq_of_coeff_sum_lem]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem coeff_exists_lem_32 (b : Fin (n + 1) → k) (j : ℕ) :
    (coeffSumDef_18 b).coeff j = 0 ∨ ∃ q, (coeffSumDef_18 b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, coeff_exists_lem_48 b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [combinatorics_graph_eq_of_coeff_sum_lem_2]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem nat_deg_le_lem_190 (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (artin_galois_exists_lem_20 a).natDegree < d := by
  have : (artin_galois_exists_lem_20 a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [combinatorics_graph_eq_of_coeff_sum_lem, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem coeff_nat_deg_le_lem_42 (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((artin_galois_exists_lem_20 a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [combinatorics_graph_eq_of_coeff_sum_lem]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem coeff_nat_deg_le_lem_94 (b : Fin (n + 1) → k) : (coeffSumDef_18 b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [combinatorics_graph_eq_of_coeff_sum_lem_2]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem combinatorics_graph_prop_of_sum_lem_64 (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (artin_galois_exists_lem_20 a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [artin_galois_exists_lem_20, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem combinatorics_graph_prop_of_sum_lem_32 (b : Fin (n + 1) → k) (x : k) :
    (coeffSumDef_18 b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [coeffSumDef_18, eval_finsetSum]

theorem coeff_eq_of_nat_deg_lem_14 {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    artin_galois_exists_lem_20 (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact coeff_eq_lem_326 _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [combinatorics_graph_eq_of_coeff_sum_lem, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem coeff_eq_of_nat_deg_lem_64 {B : k[X]} (hB : B.natDegree ≤ n) :
    coeffSumDef_18 (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact coeff_exists_lem_48 _ ⟨j, h⟩
  · rw [combinatorics_graph_eq_of_coeff_sum_lem_2, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end CoreArithmeticNs3330

theorem combinatorics_graph_prop_of_card_lem_18 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : MatrixLinearStruct354 d n → k) (hu : MatrixLinearNs134 (mvpolyPolyDef_368 T E i j l) u)
    (h_eq_hyp_2056 : S 0) (hS : ∀ s, S (u s)) : IsInjCardProdExistsPred S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [mvpoly_poly_eq_zero_lem_100] at hinv
  have mvpoly_poly_tot_deg_le_lem_206 : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨⟨hbl, hm⟩, ⟨matrix_linear_le_lem_662, h_ne_hyp_266⟩, h12⟩ := mvpoly_poly_tot_deg_le_lem_206
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : coeffSumDef_18 b ≠ 0 := fun h => hbl (by rw [← coeff_exists_lem_48 b l, h, coeff_zero])
  have h_eq_hyp_7502 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → ArtinGaloisSpreadNs8 S d (2 * n) (artin_galois_exists_lem_20 c) (coeffSumDef_18 b) :=
    fun c hc => ⟨nat_deg_le_lem_190 hd c, fun i => (coeff_nat_deg_le_lem_42 c i).trans (by omega), hB,
      (coeff_nat_deg_le_lem_94 b).trans (by omega),
      fun i j => (coeff_exists_lem_74 c i j).elim (fun h => h ▸ h_eq_hyp_2056) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_exists_lem_32 b j).elim (fun h => h ▸ h_eq_hyp_2056) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (coeffSumDef_18 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (coeffSumDef_18 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
      _ ≤ (coeffSumDef_18 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (coeffSumDef_18 b).natDegree := card_roots' _
      _ ≤ n := coeff_nat_deg_le_lem_94 b
  refine ⟨artin_galois_exists_lem_20 a, artin_galois_exists_lem_20 a', coeffSumDef_18 b, e, E ∪ R, h_eq_hyp_7502 a fun p => hS _, h_eq_hyp_7502 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_eq_lem_326 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_exists_lem_48]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy matrix_linear_le_lem_662
      | exact absurd hxy.symm matrix_linear_le_lem_662
      | exact absurd hxy h_ne_hyp_266
      | exact absurd hxy.symm h_ne_hyp_266
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_abs_hyp_52
    simp only [Finset.mem_union, not_or] at h_abs_hyp_52
    have hB0 : (coeffSumDef_18 b).eval (z 0 : k) ≠ 0 := fun h =>
      h_abs_hyp_52.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_abs_hyp_52.1, rfl⟩)
    rw [sum_eq_of_mvpoly_poly_lem_72] at hr
    simp only [value_2, combinatorics_graph_prop_of_sum_lem_64, combinatorics_graph_prop_of_sum_lem_32] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have val_fld_5392 : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right val_fld_5392]
    rw [← hr]
    field_simp
    ring

theorem coeff_sum_mem_of_nat_deg_lem_16 {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← coeff_eq_of_nat_deg_lem_14 hA hA']
  exact combinatorics_graph_prop_of_sum_lem_64 _ x y

theorem polynomial_rings_prop_of_mvpoly_poly_lem_8 {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← coeff_eq_of_nat_deg_lem_64 hB]
  exact combinatorics_graph_prop_of_sum_lem_32 _ x

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : IsInjCardProdExistsPred S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : MatrixLinearStruct354 d n → k),
      MatrixLinearNs134 (mvpolyPolyDef_368 T E i j l) u := by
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
  rintro f (⟨z, hz, h_abs_hyp_52, rfl⟩ | rfl)
  · rw [sum_eq_of_mvpoly_poly_lem_72]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← coeff_sum_mem_of_nat_deg_lem_16 hA.1 hA.2.1, ← coeff_sum_mem_of_nat_deg_lem_16 hA'.1 hA'.2.1, ← polynomial_rings_prop_of_mvpoly_poly_lem_8 hA.2.2.2.1]
    obtain ⟨hB0, core_arithmetic_eq_lem_15176⟩ := hT z hz h_abs_hyp_52
    simp only [value_2] at core_arithmetic_eq_lem_15176
    rw [Fin.prod_univ_three] at core_arithmetic_eq_lem_15176 ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, core_arithmetic_eq_lem_15176, sub_self, mul_zero]
  · rw [mvpoly_poly_eq_zero_lem_100]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have coeff_ne_zero_of_val_lem : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at coeff_ne_zero_of_val_lem
    rw [inv_mul_cancel₀ coeff_ne_zero_of_val_lem, sub_self]

def ConvexMeasurePermNs {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (IsMvpolyPolySuppLePred22 P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem ConvexMeasurePermNs.mono (h : ConvexMeasurePermNs m r P) (hm : m ≤ m') (hr : r ≤ s) : ConvexMeasurePermNs m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem ConvexMeasurePermNs.add (hP : ConvexMeasurePermNs m r P) (hQ : ConvexMeasurePermNs m s Q) : ConvexMeasurePermNs m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (supp_subset_lem_44 P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem ConvexMeasurePermNs.core_arithmetic_prop_lem_12 (hP : ConvexMeasurePermNs m r P) (hQ : ConvexMeasurePermNs m s Q) : ConvexMeasurePermNs m (r + s) (P - Q) := by
  have hQ' : ConvexMeasurePermNs m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : IsMvpolyPolySuppLePred22 (-Q) = IsMvpolyPolySuppLePred22 Q := by simp [IsMvpolyPolySuppLePred22]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem ConvexMeasurePermNs.mul (hP : ConvexMeasurePermNs m r P) (hQ : ConvexMeasurePermNs m' s Q) : ConvexMeasurePermNs (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (supp_coeff_sum_mem_lem_44 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem mvpoly_poly_supp_eq_zero_lem_10 (c : ℤ) (v : σ) : ConvexMeasurePermNs 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [IsMvpolyPolySuppLePred22, hc]
  · rw [IsMvpolyPolySuppLePred22, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem mvpoly_poly_prop_lem_158 (v : σ) : ConvexMeasurePermNs 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_supp_eq_zero_lem_10 1 v

theorem ConvexMeasurePermNs.core_arithmetic_prop_lem_8 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, ConvexMeasurePermNs m (r x) (f x)) : ConvexMeasurePermNs m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ConvexMeasurePermNs, IsMvpolyPolySuppLePred22]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem mvpoly_poly_mem_of_abs_lem {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    ConvexMeasurePermNs 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (ConvexMeasurePermNs.core_arithmetic_prop_lem_8 t fun x _ => mvpoly_poly_supp_eq_zero_lem_10 (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem ConvexMeasurePermNs.expDef (h : ConvexMeasurePermNs m r P) {t : ℝ} (hr : r ≤ exp t) : Sized2 m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [IsMvpolyPolySuppLePred22, Nat.cast_sum]

end Small

theorem abs_le_lem_2252 {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem combinatorics_graph_prop_of_abs_lem_42 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n) : ConvexMeasurePermNs 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (IsAbsPropPred c z) := by
  refine (mvpoly_poly_mem_of_abs_lem Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => abs_le_lem_2252 (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem combinatorics_graph_prop_of_abs_lem_12 {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    ConvexMeasurePermNs 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (sum_le_lem_4 (d := d) (n := n) x) := by
  refine (mvpoly_poly_mem_of_abs_lem (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : MatrixLinearStruct354 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem combinatorics_graph_prop_of_abs_lem_46 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    ConvexMeasurePermNs 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (mvpolyPolyAbsDef_2 (d := d) (n := n) z) := by
  have hA := combinatorics_graph_prop_of_abs_lem_42 hdn hK hz Sum.inl
  have hA' := combinatorics_graph_prop_of_abs_lem_42 hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := combinatorics_graph_prop_of_abs_lem_12 (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, ConvexMeasurePermNs 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (IsAbsPropPred Sum.inl z - matrix_linear_exists_of_poly_lem a * sum_le_lem_4 (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).core_arithmetic_prop_lem_12 ((mvpoly_poly_prop_lem_158 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [mvpolyPolyAbsDef_2, Fin.prod_univ_three, sq (IsAbsPropPred (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).core_arithmetic_prop_lem_12 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem mvpoly_poly_eq_lem_1452 (i : Fin d) (j l : Fin (n + 1)) : ConvexMeasurePermNs 7 17 (inverse i j l) := by
  have witt_subspace_eq_zero_lem_174 : ConvexMeasurePermNs 2 1 (0 : MvPolynomial (MatrixLinearStruct354 d n) ℤ) := ⟨by simp, by simp [IsMvpolyPolySuppLePred22]⟩
  have h_step_hyp_58522 : ConvexMeasurePermNs 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvpolyPolyDef_910 j else 0 :
      MvPolynomial (MatrixLinearStruct354 d n) ℤ) := by
    split_ifs
    · exact ((mvpoly_poly_prop_lem_158 _).mul (mvpoly_poly_prop_lem_158 _)).mono le_rfl (by norm_num)
    · exact witt_subspace_eq_zero_lem_174
  have hm : ConvexMeasurePermNs 2 (1 * 1 + 1) (mvpolyPolyMvpolyDef i j l) := ((mvpoly_poly_prop_lem_158 _).mul (mvpoly_poly_prop_lem_158 _)).core_arithmetic_prop_lem_12 h_step_hyp_58522
  have val_fld_2332 : ∀ a b : Fin 3, ConvexMeasurePermNs 1 (1 + 1) (matrix_linear_exists_of_poly_lem (d := d) (n := n) a - matrix_linear_exists_of_poly_lem b) :=
    fun a b => (mvpoly_poly_prop_lem_158 _).core_arithmetic_prop_lem_12 (mvpoly_poly_prop_lem_158 _)
  have matrix_linear_le_lem_796 : ConvexMeasurePermNs 7 1 (1 : MvPolynomial (MatrixLinearStruct354 d n) ℤ) := ⟨by simp, by simp [IsMvpolyPolySuppLePred22]⟩
  have hb : ConvexMeasurePermNs 1 1 (mvpolyPolyDef_910 (d := d) l) := mvpoly_poly_prop_lem_158 _
  have h := (mvpoly_poly_prop_lem_158 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((val_fld_2332 0 1).mul (val_fld_2332 0 2)).mul (val_fld_2332 1 2)))
  exact ((h.mono (by norm_num) le_rfl).core_arithmetic_prop_lem_12 matrix_linear_le_lem_796).mono le_rfl (by norm_num)

theorem log_exp_le_lem (n : ℕ) {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have core_arithmetic_eq_lem_23628 : (17 : ℝ) ≤ exp 6 := by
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

end CombinatoricsGraphSmallNs

open CombinatoricsGraphSmallNs in
theorem combinatorics_graph_eq_lem_5866 : ∀ (G G' : ℕ → ℕ), Arithmetic2.V.EffectiveForm.Lift G G' → CombinatoricsGraphNs908 G → CombinatoricsGraphNs74 G' IsInjCardProdExistsPred := by
  intro G G' hG zero d n J T hdn matrix_eq_zero_lem_168 hT h_step_hyp_17138
  obtain ⟨E, hE, i, j, l, u₀, h_ne_zero_hyp_810⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 h_step_hyp_17138
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_eq_hyp_6796 : ∀ f ∈ mvpolyPolyDef_368 T E i j l, Sized2 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((combinatorics_graph_prop_of_abs_lem_46 hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).expDef
        (log_exp_le_lem n matrix_eq_zero_lem_168)
    · exact ((mvpoly_poly_eq_lem_1452 i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).expDef
        (log_exp_le_lem n matrix_eq_zero_lem_168)
  have hcard : Fintype.card (MatrixLinearStruct354 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, IsArtinGaloisExistsPred252, h_step_hyp_52440, u, hF, hu, h_eq_hyp_7622⟩ := zero _ _ (MatrixLinearStruct354 d n) _ hcard (by positivity) h_eq_hyp_6796 ⟨u₀, h_ne_zero_hyp_810⟩
  have h_step_hyp_55716 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.artin_galois_le_lem_3310 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.core_arithmetic_le_lem_2840 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.tensor_liouville_le_lem_8 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.tensor_liouville_le_lem_8 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.log_le_lem_14 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.tensor_liouville_le_lem_8 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.tensor_liouville_le_lem_8 (g.abelian_heights_le_lem_2 hg) hc) (by norm_num)
  have h_step_hyp_54284 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_step_hyp_55716
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, IsArtinGaloisExistsPred252, h_step_hyp_52440, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_hyp_55716), hF.2.trans h_step_hyp_54284⟩,
    combinatorics_graph_prop_of_card_lem_18 _ hE u hu ?_ fun s => (h_eq_hyp_7622 s).trans h_step_hyp_54284⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end Corollaries.CombinatoricsGraphNs610
