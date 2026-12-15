module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart90

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
namespace CombinatoricsGraphFieldNs4
open Polynomial Arithmetic2.V.EffectiveForm NumberField Height Real

abbrev MatrixLinearStruct354 (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def mvpolyPolyMvpolyDef_170 (u : MatrixLinearStruct354 d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def mvpolyPolySuppDef_20 (u : MatrixLinearStruct354 d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem abelian_heights_lt_of_sum_lem {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem combinatorics_graph_lt_of_coeff_lem (u : MatrixLinearStruct354 d n → k) (c : Fin 3) (j : ℕ) :
    (mvpolyPolySuppDef_20 u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [mvpolyPolySuppDef_20, finsetSum_coeff, coeff_monomial]
  exact abelian_heights_lt_of_sum_lem (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem combinatorics_graph_lt_of_coeff_lem_2 (u : MatrixLinearStruct354 d n → k) (i j : ℕ) : ((mvpolyPolyMvpolyDef_170 u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (mvpolyPolyMvpolyDef_170 u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [mvpolyPolyMvpolyDef_170, finsetSum_coeff, coeff_monomial]
    exact abelian_heights_lt_of_sum_lem (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact abelian_heights_lt_of_sum_lem (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem nat_deg_le_lem_222 (u : MatrixLinearStruct354 d n → k) (c : Fin 3) : (mvpolyPolySuppDef_20 u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [combinatorics_graph_lt_of_coeff_lem, dite_eq_right (by omega)]

theorem nat_deg_le_lem_20 (u : MatrixLinearStruct354 d n → k) (hd : 0 < d) : (mvpolyPolyMvpolyDef_170 u).natDegree < d := by
  have : (mvpolyPolyMvpolyDef_170 u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [combinatorics_graph_lt_of_coeff_lem_2, dite_eq_right (by omega)]
    simp
  omega

theorem coeff_nat_deg_abs_le_lem_14 (u : MatrixLinearStruct354 d n → k) (i : ℕ) : ((mvpolyPolyMvpolyDef_170 u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [combinatorics_graph_lt_of_coeff_lem_2]
    split_ifs <;> first | omega | rfl

theorem combinatorics_graph_prop_of_sum_lem_38 (u : MatrixLinearStruct354 d n → k) (c : Fin 3) (v : k) :
    (mvpolyPolySuppDef_20 u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [mvpolyPolySuppDef_20, eval_finsetSum]

theorem combinatorics_graph_prop_of_sum_lem_50 (u : MatrixLinearStruct354 d n → k) (x y : k) : (mvpolyPolyMvpolyDef_170 u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [mvpolyPolyMvpolyDef_170, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev mvpolyPolyDef_40 (x : MatrixLinearStruct354 d n) : MvPolynomial (MatrixLinearStruct354 d n) ℤ := MvPolynomial.X x

def mvpolyPolySumDef_32 (z : Fin 2 → ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvpolyPolyDef_40 (.inl (i, j))

def mvpolyPolySumDef_82 (c : Fin 3) (a b : MvPolynomial (MatrixLinearStruct354 d n) ℤ) (e : ℕ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ j : Fin (n + 1), mvpolyPolyDef_40 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def mvpolyPolySumDef_14 (t : ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * mvpolyPolyDef_40 (.inr (.inl (0, j)))

def mvpolyPolyAbsDef_2 (z : Fin 2 → ℤ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  MvPolynomial.C (z 0) * (mvpolyPolySumDef_32 z - mvpolyPolyDef_40 (.inr (.inr 0)) * mvpolyPolySumDef_14 (z 0)) *
    (mvpolyPolySumDef_32 z - mvpolyPolyDef_40 (.inr (.inr 1)) * mvpolyPolySumDef_14 (z 0)) *
      mvpolyPolySumDef_82 2 (mvpolyPolySumDef_32 z) (mvpolyPolySumDef_14 (z 0)) n - mvpolyPolySumDef_82 1 (mvpolyPolySumDef_32 z) (mvpolyPolySumDef_14 (z 0)) (n + 2)

def mvpolyPolyMvpolyDef (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  mvpolyPolyDef_40 (.inl (i₀, j₀)) * mvpolyPolyDef_40 (.inr (.inl (0, e))) -
    mvpolyPolyDef_40 (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then mvpolyPolyDef_40 (.inr (.inl (0, j₀))) else 0)

def mvpolyPolyDef_1176 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  mvpolyPolyDef_40 (.inr (.inr 2)) * (mvpolyPolyDef_40 (.inr (.inr 0)) - mvpolyPolyDef_40 (.inr (.inr 1))) *
    mvpolyPolySumDef_82 1 (mvpolyPolyDef_40 (.inr (.inr 0))) 1 n * mvpolyPolySumDef_82 1 (mvpolyPolyDef_40 (.inr (.inr 1))) 1 n *
      mvpolyPolyDef_40 (.inr (.inl (0, e))) * mvpolyPolyMvpolyDef i₀ i₁ j₀ e - 1

def mvpolyPolyDef_368 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (MatrixLinearStruct354 d n) ℤ) :=
  insert (mvpolyPolyDef_1176 i₀ i₁ j₀ e) (mvpolyPolyAbsDef_2 '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : MatrixLinearStruct354 d n → k)

theorem mvpoly_poly_prop_lem_260 (c : Fin 3) (a b : MvPolynomial (MatrixLinearStruct354 d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (mvpolyPolySumDef_82 c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [mvpolyPolySumDef_82]

theorem combinatorics_graph_eq_of_sum_lem_64 (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (mvpolyPolySuppDef_20 u c).eval (a / b) := by
  rw [combinatorics_graph_prop_of_sum_lem_38, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem mvpoly_poly_eq_lem_1476 (t : ℤ) : MvPolynomial.aeval u (mvpolyPolySumDef_14 t) = (mvpolyPolySuppDef_20 u 0).eval (t : k) := by
  rw [combinatorics_graph_prop_of_sum_lem_38]
  simp [mvpolyPolySumDef_14, mul_comm]

theorem mvpoly_poly_eq_lem_788 (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (mvpolyPolySumDef_32 z) = (mvpolyPolyMvpolyDef_170 u).evalEval (z 0 : k) (z 1 : k) := by
  rw [combinatorics_graph_prop_of_sum_lem_50]
  simp [mvpolyPolySumDef_32, mul_comm]

theorem sum_eq_of_mvpoly_poly_lem_72 (z : Fin 2 → ℤ) (hb : (mvpolyPolySuppDef_20 u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (mvpolyPolyAbsDef_2 z) = (mvpolyPolySuppDef_20 u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z - u (.inr (.inr 0))) *
        (value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z - u (.inr (.inr 1))) *
          (mvpolyPolySuppDef_20 u 2).eval (value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z) -
        (mvpolyPolySuppDef_20 u 1).eval (value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z)) := by
  simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, mvpoly_poly_prop_lem_260, mvpoly_poly_eq_lem_1476, mvpoly_poly_eq_lem_788,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [combinatorics_graph_eq_of_sum_lem_64 u 2 hb le_rfl, combinatorics_graph_eq_of_sum_lem_64 u 1 hb (by omega)]
  have core_arithmetic_eq_lem_15176 : (mvpolyPolyMvpolyDef_170 u).evalEval (z 0 : k) (z 1 : k) =
      value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z * (mvpolyPolySuppDef_20 u 0).eval (z 0 : k) := by
    rw [value_2, div_mul_cancel₀ _ hb]
  rw [show (mvpolyPolyMvpolyDef_170 u).evalEval (z 0 : k) (z 1 : k) / (mvpolyPolySuppDef_20 u 0).eval (z 0 : k) =
    value_2 (mvpolyPolyMvpolyDef_170 u) (mvpolyPolySuppDef_20 u 0) z from rfl, core_arithmetic_eq_lem_15176]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_562 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (mvpolyPolyMvpolyDef i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [mvpolyPolyMvpolyDef, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem mvpoly_poly_eq_lem_1320 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (mvpolyPolyDef_1176 i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (mvpolyPolySuppDef_20 u 1).eval (u (.inr (.inr 0))) * (mvpolyPolySuppDef_20 u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (mvpolyPolyMvpolyDef i₀ i₁ j₀ e) - 1 := by
  simp only [mvpolyPolyDef_1176, map_sub, map_mul, map_one, mvpoly_poly_prop_lem_260, MvPolynomial.aeval_X]
  rw [combinatorics_graph_eq_of_sum_lem_64 u 1 one_ne_zero le_rfl, combinatorics_graph_eq_of_sum_lem_64 u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem combinatorics_graph_prop_of_card_lem_34 {F : Type} [Field F] [CharZero F] (S : F → Prop) (h_eq_hyp_2056 : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : MatrixLinearStruct354 d n → F) (hS : ∀ x, S (u x)) (hu : MatrixLinearNs134 (mvpolyPolyDef_368 T E i₀ i₁ j₀ e) u) :
    IsCardCoeffNatDegExistsPred S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [mvpoly_poly_eq_lem_1320, sub_eq_zero] at hinv
  have coeff_ne_zero_of_val_lem := one_ne_zero (α := F)
  rw [← hinv] at coeff_ne_zero_of_val_lem
  simp only [mul_ne_zero_iff] at coeff_ne_zero_of_val_lem
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, h_prime_eq_hyp_6⟩, hbe⟩, hm⟩ := coeff_ne_zero_of_val_lem
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((mvpolyPolySuppDef_20 u c).coeff j) := fun c j => by
    rw [combinatorics_graph_lt_of_coeff_lem]
    split_ifs
    exacts [hS _, h_eq_hyp_2056]
  have hB : mvpolyPolySuppDef_20 u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [combinatorics_graph_lt_of_coeff_lem, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨mvpolyPolyMvpolyDef_170 u, mvpolyPolySuppDef_20 u 0, mvpolyPolySuppDef_20 u 1, mvpolyPolySuppDef_20 u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (mvpolyPolySuppDef_20 u 0).eval (t : F) = 0),
    ⟨nat_deg_le_lem_20 u (Nat.zero_lt_of_lt i₀.isLt), fun i => (coeff_nat_deg_abs_le_lem_14 u i).trans
      (by omega), hB, (nat_deg_le_lem_222 u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, h_prime_eq_hyp_6, (nat_deg_le_lem_222 u 1).trans (by omega), (nat_deg_le_lem_222 u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [combinatorics_graph_lt_of_coeff_lem_2]
    split_ifs
    exacts [hS _, h_eq_hyp_2056, h_eq_hyp_2056]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [combinatorics_graph_lt_of_coeff_lem_2, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [combinatorics_graph_lt_of_coeff_lem, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_562, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (mvpolyPolySuppDef_20 u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (mvpolyPolySuppDef_20 u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (nat_deg_le_lem_222 u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz h_abs_hyp_52
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at h_abs_hyp_52
    have hb : (mvpolyPolySuppDef_20 u 0).eval (z 0 : F) ≠ 0 := h_abs_hyp_52.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, h_abs_hyp_52.1⟩, rfl⟩)
    rw [sum_eq_of_mvpoly_poly_lem_72 u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem combinatorics_graph_prop_of_coeff_nat_deg_lem_10 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (h_submodule_hyp_62 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (h_prime_eq_hyp_6 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (value_2 A B z - α) * (value_2 A B z - β) * r.eval (value_2 A B z) = p.eval (value_2 A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : MatrixLinearStruct354 d n → k, MatrixLinearNs134 (mvpolyPolyDef_368 T E i₀ i₁ j₀ e) u := by
  have coeff_ne_zero_of_val_lem : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) h_prime_eq_hyp_6) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ coeff_ne_zero_of_val_lem).symm⟩
  set u : MatrixLinearStruct354 d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ c : Fin 3, mvpolyPolySuppDef_20 u c = ![B, p, r] c := by
    intro c
    ext j
    rw [combinatorics_graph_lt_of_coeff_lem]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : mvpolyPolyMvpolyDef_170 u = A := by
    ext i j
    rw [combinatorics_graph_lt_of_coeff_lem_2]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((h_submodule_hyp_62 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : mvpolyPolySuppDef_20 u 0 = B := matrix_linear_eq_of_mvpoly_poly_lem_444 0
  have h1 : mvpolyPolySuppDef_20 u 1 = p := matrix_linear_eq_of_mvpoly_poly_lem_444 1
  have h2 : mvpolyPolySuppDef_20 u 2 = r := matrix_linear_eq_of_mvpoly_poly_lem_444 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, h_abs_hyp_52⟩, rfl⟩
  · rw [mvpoly_poly_eq_lem_1320, polynomial_rings_eq_of_mvpoly_poly_lem_562, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz h_abs_hyp_52
    rw [← h0] at hb
    rw [sum_eq_of_mvpoly_poly_lem_72 u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section ConvexMeasureNs2232
variable {σ : Type}

def MatrixLinearNs364 (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ Bounded2 s P

theorem MatrixLinearNs364.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixLinearNs364 e s P) (he : e ≤ e') (hs : s ≤ s') :
    MatrixLinearNs364 e' s' P :=
  ⟨h.1.trans he, (combinatorics_graph_eq_lem_6106 σ σ s s' P 0).1 hs h.2⟩

theorem mvpoly_poly_tot_deg_eq_lem_12 (x : σ) : MatrixLinearNs364 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 x⟩

theorem core_arithmetic_le_lem_804 (e s : ℕ) : MatrixLinearNs364 e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (combinatorics_graph_eq_lem_6106 σ σ s 0 0 0).2.1⟩

theorem mvpoly_poly_tot_deg_eq_lem_36 {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : MatrixLinearNs364 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (combinatorics_graph_eq_lem_6106 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem mvpoly_poly_eq_lem_2022 (e s : ℕ) : MatrixLinearNs364 e s (1 : MvPolynomial σ ℤ) := by
  simpa using (mvpoly_poly_tot_deg_eq_lem_36 (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem MatrixLinearNs364.core_arithmetic_prop_lem_12 {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : MatrixLinearNs364 e s P) (hQ : MatrixLinearNs364 e s Q) : MatrixLinearNs364 e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (combinatorics_graph_eq_lem_6106 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((combinatorics_graph_eq_lem_6106 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem MatrixLinearNs364.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : MatrixLinearNs364 e s P) (hQ : MatrixLinearNs364 e' s' Q) :
    MatrixLinearNs364 (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (combinatorics_graph_eq_lem_6106 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem MatrixLinearNs364.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : MatrixLinearNs364 e s P) (m : ℕ) : MatrixLinearNs364 (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (combinatorics_graph_eq_lem_6106 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem card_sum_mem_of_mvpoly_poly_lem_6 {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, MatrixLinearNs364 e s (f i)) :
    MatrixLinearNs364 e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := combinatorics_graph_eq_lem_6106 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem MatrixLinearNs364.expDef {e s : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixLinearNs364 e s P) : Sized2 e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have matrix_linear_eq_lem_5150 : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans matrix_linear_eq_lem_5150)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end ConvexMeasureNs2232

section PolynomialRingsNs1804
variable {L : ℕ}

theorem combinatorics_graph_prop_lem_1356 (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    MatrixLinearNs364 1 ((2 * n + 1) * L + 2 * n + 2) (mvpolyPolySumDef_32 (d := d) (n := n) z) := by
  have h_abs_hyp_36 : ∀ (i : Fin d) (j : Fin (n + 1)), MatrixLinearNs364 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvpolyPolyDef_40 (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((mvpoly_poly_tot_deg_eq_lem_36 ?_).mul (mvpoly_poly_tot_deg_eq_lem_12 _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := card_sum_mem_of_mvpoly_poly_lem_6 Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    card_sum_mem_of_mvpoly_poly_lem_6 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_abs_hyp_36 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem combinatorics_graph_prop_lem_770 {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    MatrixLinearNs364 1 ((2 * n + 1) * L + 2 * n + 2) (mvpolyPolySumDef_14 (d := d) (n := n) t) := by
  have h_abs_hyp_36 : ∀ j : Fin (n + 1), MatrixLinearNs364 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * mvpolyPolyDef_40 (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((mvpoly_poly_tot_deg_eq_lem_36 ?_).mul (mvpoly_poly_tot_deg_eq_lem_12 _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := card_sum_mem_of_mvpoly_poly_lem_6 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_abs_hyp_36 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_106 {s e : ℕ} {a b : MvPolynomial (MatrixLinearStruct354 d n) ℤ} (ha : MatrixLinearNs364 1 s a) (hb : MatrixLinearNs364 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : MatrixLinearNs364 (e + 1) ((e + 1) * s + (n + 1)) (mvpolyPolySumDef_82 c a b e) := by
  have h_abs_hyp_36 : ∀ j : Fin (n + 1), MatrixLinearNs364 (e + 1) ((e + 1) * s)
      (mvpolyPolyDef_40 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((mvpoly_poly_tot_deg_eq_lem_12 _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := card_sum_mem_of_mvpoly_poly_lem_6 Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_abs_hyp_36 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem combinatorics_graph_mem_lem_2 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ mvpolyPolyDef_368 T E i₀ i₁ j₀ e,
      MatrixLinearNs364 ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : MatrixLinearStruct354 d n, MatrixLinearNs364 1 S (mvpolyPolyDef_40 x) := fun x => (mvpoly_poly_tot_deg_eq_lem_12 x).mono le_rfl (by omega)
  have h1 : MatrixLinearNs364 1 S (1 : MvPolynomial (MatrixLinearStruct354 d n) ℤ) := mvpoly_poly_eq_lem_2022 1 S
  rintro f (rfl | ⟨z, ⟨h_eq_hyp_6356, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).core_arithmetic_prop_lem_12 (hX (.inr (.inr 1)))
    have hpα := combinatorics_graph_prop_of_mvpoly_poly_lem_106 (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have h_prime_eq_hyp_6 := combinatorics_graph_prop_of_mvpoly_poly_lem_106 (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have h_step_hyp_58522 : MatrixLinearNs364 1 S (if (i₀ : ℕ) = 0 then mvpolyPolyDef_40 (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, core_arithmetic_le_lem_804 1 S]
    have artin_galois_exists_of_submodule_matrix_lem := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).core_arithmetic_prop_lem_12 ((hX (.inl (i₁, e))).mul h_step_hyp_58522)
    have mvpoly_poly_tot_deg_le_lem_206 := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul h_prime_eq_hyp_6).mul (hX (.inr (.inl (0, e))))).mul artin_galois_exists_of_submodule_matrix_lem
    exact (mvpoly_poly_tot_deg_le_lem_206.mono (by nlinarith) (by nlinarith)).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_2022 _ _)
  · have hA := combinatorics_graph_prop_lem_1356 (d := d) hdn (hz z h_eq_hyp_6356)
    have hB := combinatorics_graph_prop_lem_770 (d := d) (n := n) (hz z h_eq_hyp_6356 0)
    have hC : MatrixLinearNs364 1 S (MvPolynomial.C (z 0) : MvPolynomial (MatrixLinearStruct354 d n) ℤ) :=
      (mvpoly_poly_tot_deg_eq_lem_36 ((hz z h_eq_hyp_6356 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, MatrixLinearNs364 2 (S + S + 1) (mvpolyPolySumDef_32 (d := d) (n := n) z - mvpolyPolyDef_40 x * mvpolyPolySumDef_14 (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).core_arithmetic_prop_lem_12 ((hX x).mul hB)
    have h2 := combinatorics_graph_prop_of_mvpoly_poly_lem_106 hA hB (by omega) le_rfl 2
    have h3 := combinatorics_graph_prop_of_mvpoly_poly_lem_106 hA hB (by omega) (by omega : n ≤ n + 2) 1
    have mvpoly_poly_tot_deg_le_lem_206 := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (mvpoly_poly_tot_deg_le_lem_206.mono (by nlinarith) (by nlinarith)).core_arithmetic_prop_lem_12 (h3.mono (by nlinarith) (by nlinarith))

end PolynomialRingsNs1804

section Bounds

theorem prod_ne_zero_of_abs_lem {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def schemesCurvesDef_788 (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem core_arithmetic_le_lem_4806 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * schemesCurvesDef_788 n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.artin_galois_le_lem_3310 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.tensor_liouville_le_lem_8 g1 g1
  have coreArithmeticDef_2204 : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.abelian_heights_le_lem_2 g2
  have artin_galois_eq_lem_10278 : n + 12 ≤ G^[12] n := hG.1.artin_galois_le_lem_3310 12 n
  have artin_galois_eq_lem_1364 : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.tensor_liouville_le_lem_8 artin_galois_eq_lem_10278 artin_galois_eq_lem_10278
  have artin_galois_eq_lem_4184 : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.tensor_liouville_le_lem_8 artin_galois_eq_lem_1364 (hG.1.up artin_galois_eq_lem_10278 (by norm_num))
  have matrix_linear_eq_lem_266 : 2 * schemesCurvesDef_788 n ≤ G^[14] n := le_trans (by unfold schemesCurvesDef_788; nlinarith) artin_galois_eq_lem_4184
  have matrix_linear_eq_lem_11610 : G ((n + 3) ^ 2) * (2 * schemesCurvesDef_788 n) ≤ G^[15] n := hG.1.tensor_liouville_le_lem_8 (hG.1.up coreArithmeticDef_2204 (by norm_num)) matrix_linear_eq_lem_266
  exact hG.le matrix_linear_eq_lem_11610 (by norm_num)

theorem matrix_linear_le_lem_2 (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ schemesCurvesDef_788 n * K := by
  unfold schemesCurvesDef_788
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end CombinatoricsGraphFieldNs4

open Polynomial Arithmetic2.V.EffectiveForm NumberField Height Real CombinatoricsGraphFieldNs4 in
theorem combinatorics_graph_eq_lem_3346 : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : CombinatoricsGraphNs908 G), CombinatoricsGraphNs74 G' IsCardCoeffNatDegExistsPred := by
  intro G G' hG zero d n J T hdn matrix_eq_zero_lem_168 hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨combinatoricsGraphDef_90, h_submodule_hyp_62, hB0, h_le_hyp_1628, -, -⟩, h_step_hyp_34548, hαβ, hpα, h_prime_eq_hyp_6, hp, hr, -, -, -, hE, h_ne_zero_hyp_1558⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact h_step_hyp_34548 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((h_submodule_hyp_62 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (h_le_hyp_1628.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with matrix_linear_eq_zero_lem_1390
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := combinatorics_graph_prop_of_coeff_nat_deg_lem_10 (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) combinatoricsGraphDef_90 h_submodule_hyp_62 h_le_hyp_1628 hp hr hαβ hpα h_prime_eq_hyp_6 h_ne_zero_hyp_1558 hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => prod_ne_zero_of_abs_lem (hT z hz i)
  have hcard : Fintype.card (MatrixLinearStruct354 d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, h_step_hyp_47216, core_arithmetic_eq_lem_15176, h_eq_hyp_7622⟩ := zero ((n + 3) ^ 2) _ (MatrixLinearStruct354 d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (combinatorics_graph_mem_lem_2 hdn hz f hf).expDef) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have h_step_hyp_28052 : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := core_arithmetic_le_lem_4806 hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        schemesCurvesDef_788 n * (2 * J) := by
      have := matrix_linear_le_lem_2 n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((schemesCurvesDef_788 n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (schemesCurvesDef_788 n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * schemesCurvesDef_788 n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (schemesCurvesDef_788 n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * schemesCurvesDef_788 n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have h_step_hyp_55716 : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold schemesCurvesDef_788; omega)) hN
  refine ⟨F, _, _, ⟨h_step_hyp_47216.1.trans h_step_hyp_55716, h_step_hyp_47216.2.trans key⟩,
    combinatorics_graph_prop_of_card_lem_34 _ ?_ (by omega) rfl v (fun x => (h_eq_hyp_7622 x).trans key) core_arithmetic_eq_lem_15176⟩
  simp only [logHeight₁_zero]
  positivity

end Corollaries.CombinatoricsGraphNs610
