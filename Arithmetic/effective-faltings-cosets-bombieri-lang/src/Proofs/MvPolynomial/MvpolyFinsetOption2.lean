module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial

def auxDef_4738 (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def mvpolyDef_166 (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def mvpolyFinsetOptionDef_4 (b : AuxNs323 d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.aux_sym_2922 : ℕ)) * mvpolyDef_166 b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem option_aeval_lem_3 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvpolyDef_166 u i) =
      auxDef_3566 u (x i) := by
  fin_cases u <;> simp [mvpolyDef_166, auxDef_3566]

theorem option_aeval_lem {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : AuxNs323 d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvpolyFinsetOptionDef_4 b) =
      b.aux_sym_363 ζ x := by
  cases h : b.shift <;> simp [mvpolyFinsetOptionDef_4, AuxNs323.aux_sym_363, h, option_aeval_lem_3]

theorem mvpoly_le_lem_36 (u : Fin 3) (i : Fin d) : (mvpolyDef_166 u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [mvpolyDef_166, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [mvpolyDef_166, totalDegree_X]

theorem aux_le_lem_6984 (u : Fin 3) (i : Fin d) : mvpolyCoeffSumDef_18 (mvpolyDef_166 u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), mvpolyCoeffSumDef_18 (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, aux_lem_10125]; rfl
  fin_cases u
  · simp [mvpolyDef_166, hX]
  · show mvpolyCoeffSumDef_18 (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, mvpoly_eq_lem_190, hX]
  · simp [mvpolyDef_166, hX]

theorem mvpoly_le_lem_114 (b : AuxNs323 d) : (mvpolyFinsetOptionDef_4 b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.aux_sym_2922 : ℕ) < d.factorial := b.aux_sym_2922.2
    have hjk : j * (b.aux_sym_2922 : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := mvpoly_le_lem_36 b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.aux_sym_2922 : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.aux_sym_2922 : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem aux_le_lem_9697 (b : AuxNs323 d) : mvpolyCoeffSumDef_18 (mvpolyFinsetOptionDef_4 b) ≤ 3 * d.factorial := by
  have hX : mvpolyCoeffSumDef_18 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, aux_lem_10125]; rfl
  have h_step_12338 : ∀ j, mvpolyCoeffSumDef_18 (X none ^ (j * (b.aux_sym_2922 : ℕ)) * mvpolyDef_166 b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (le_of_mvpoly_lem_131 _ _).trans (by
      have := (le_of_mvpoly_lem_84 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.aux_sym_2922 : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [aux_le_lem_6984 b.coord ((b.perm ^ j) b.start)])
  have hsum : mvpolyCoeffSumDef_18 (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.aux_sym_2922 : ℕ)) * mvpolyDef_166 b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (sum_le_of_mvpoly_finset_lem_16 _ _).trans ((Finset.sum_le_sum fun j _ => h_step_12338 j).trans (by simp [mul_comm]))
  have hc : mvpolyCoeffSumDef_18 (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [mvpoly_eq_lem_190, mvpoly_eq_zero_lem_60]
  have hpos := d.factorial_pos
  refine (le_of_mvpoly_lem_32 _ _).trans ?_
  omega

theorem aux_le_lem_342 (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem aux_lem_6174 (b : AuxNs323 d) : aux_sym_270 2 (auxDef_4738 d) (mvpolyFinsetOptionDef_4 b) := by
  have hpos := d.factorial_pos
  have h_step_32201 : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(mvpoly_le_lem_114 b).trans h_step_32201, (aux_le_lem_9697 b).trans
    ((aux_le_lem_342 _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold auxDef_4738
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem aux_lem_8353 (b : AuxNs323 d) : aux_sym_270 2 (auxDef_4738 d) (mvpolyFinsetOptionDef_4 b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (le_of_mvpoly_lem_84 _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (mvpoly_le_lem_114 b)
    unfold auxDef_4738
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((aux_le_lem_9697 b).trans (aux_le_lem_342 _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold auxDef_4738
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem aux_sym_270.aux_lem_31155 {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : aux_sym_270 2 m P) (hmn : m ≤ n) :
    aux_sym_270 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem aux_lem_22381 : AuxNs6582 mvpolyOptionAevalDef_2 :=
  ⟨auxDef_4738, fun _ _ hG d b => ⟨mvpolyFinsetOptionDef_4 b, mvpolyFinsetOptionDef_4 b ^ d.factorial, (aux_lem_6174 b).aux_lem_31155 (hG d),
    (aux_lem_8353 b).aux_lem_31155 (hG d), fun K _ ζ x =>
      ⟨option_aeval_lem ζ x b, by rw [map_pow, option_aeval_lem]; rfl⟩⟩⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
