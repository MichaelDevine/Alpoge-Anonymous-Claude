module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

section h_step_295

variable {σ : Type*}

def mvpolyCoeffSumDef_9 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def AuxNs6900 (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ mvpolyCoeffSumDef_9 p ≤ B

theorem coeff_sum_eq_of_mvpoly_lem_25 {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : mvpolyCoeffSumDef_9 p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold mvpolyCoeffSumDef_9
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem coeff_le_of_mvpoly_lem_36 (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ mvpolyCoeffSumDef_9 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem mvpoly_eq_zero_lem_20 : mvpolyCoeffSumDef_9 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyCoeffSumDef_9]

theorem mvpoly_eq_lem_219 (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_9 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyCoeffSumDef_9]
  · simp [mvpolyCoeffSumDef_9, support_monomial, hc]

theorem le_of_mvpoly_lem_136 (p q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_9 (p + q) ≤ mvpolyCoeffSumDef_9 p + mvpolyCoeffSumDef_9 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_25 (s := p.support ∪ q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_25 (s := p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_25 (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem eq_of_mvpoly_lem_216 (p : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_9 (-p) = mvpolyCoeffSumDef_9 p := by
  simp [mvpolyCoeffSumDef_9, support_neg]

theorem sum_le_of_mvpoly_finset_lem {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_9 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_9 (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_136 _ _).trans (Nat.add_le_add_left ih _)

theorem le_of_mvpoly_lem_49 (p q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_9 (p * q) ≤ mvpolyCoeffSumDef_9 p * mvpolyCoeffSumDef_9 q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc mvpolyCoeffSumDef_9 (p * q)
      = mvpolyCoeffSumDef_9 ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          mvpolyCoeffSumDef_9 (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (sum_le_of_mvpoly_finset_lem _ _).trans (Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_finset_lem _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [mvpoly_eq_lem_219, Int.natAbs_mul]
    _ = mvpolyCoeffSumDef_9 p * mvpolyCoeffSumDef_9 q := by rw [mvpolyCoeffSumDef_9, mvpolyCoeffSumDef_9, Finset.sum_mul_sum]

theorem aux_le_lem_8643 [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end h_step_295

namespace AuxNs6900

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : AuxNs6900 D B p) (hD : D ≤ D') (hB : B ≤ B') : AuxNs6900 D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem coeff_le_lem_30 (h : AuxNs6900 D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (coeff_le_of_mvpoly_lem_36 p m).trans h.2

theorem aux_sym_256 (D B : ℕ) : AuxNs6900 D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem aux_sym_62 (D : ℕ) : AuxNs6900 D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, mvpoly_eq_lem_219]
  rfl

theorem aux_lem_279 (D : ℕ) (c : ℤ) : AuxNs6900 D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, mvpoly_eq_lem_219]

theorem X (i : σ) : AuxNs6900 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, mvpoly_eq_lem_219]
  rfl

theorem add (hp : AuxNs6900 D B p) (hq : AuxNs6900 D' B' q) :
    AuxNs6900 (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (le_of_mvpoly_lem_136 _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem aux_sym_191 (hp : AuxNs6900 D B p) : AuxNs6900 D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [eq_of_mvpoly_lem_216]; exact hp.2⟩

theorem aux_sym_60 (hp : AuxNs6900 D B p) (hq : AuxNs6900 D' B' q) :
    AuxNs6900 (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.aux_sym_191

theorem mul (hp : AuxNs6900 D B p) (hq : AuxNs6900 D' B' q) :
    AuxNs6900 (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (le_of_mvpoly_lem_49 _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : AuxNs6900 D B p) (n : ℕ) : AuxNs6900 (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem aux_sym_39 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, AuxNs6900 D B (f i)) : AuxNs6900 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_256 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem aux_decl_100 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, AuxNs6900 D B (f i)) :
    AuxNs6900 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, AuxNs6900 D B (M i j)) :
    AuxNs6900 (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have h_step_12338 : ∀ s : Equiv.Perm n, AuxNs6900 (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (aux_lem_279 (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (aux_decl_100 Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := aux_sym_39 Finset.univ _ fun s _ => h_step_12338 s
  simpa [Fintype.card_perm] using h2

theorem card_of_mvpoly_coeff_lem_2 [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    AuxNs6900 D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc mvpolyCoeffSumDef_9 p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (aux_le_lem_8643 p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end AuxNs6900

section h_step_4113

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem sum_le_lem_122 (m : ι →₀ ℕ) : sumDef_235 T m ≤ m.sum fun _ e => e := by
  unfold sumDef_235 Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem mvpoly_le_lem_236 (E : MvPolynomial ι ℤ) :
    mvpolyDef_199 T E ≤ E.totalDegree := by
  unfold mvpolyDef_199
  exact Finset.sup_le fun m hm => (sum_le_lem_122 T m).trans (le_totalDegree hm)

theorem AuxNs6900.mvpoly_aux_4 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : AuxNs6900 D B E) (n : ι) (K : ℕ) :
    AuxNs6900 (D + K) B (mvpoly_aux_4 T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold aux_sym_5167.aux_sym_6953.mvpoly_aux_4
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - sumDef_235 T m) = K - sumDef_235 T m := rfl
    omega
  · unfold aux_sym_5167.aux_sym_6953.mvpoly_aux_4
    refine (sum_le_of_mvpoly_finset_lem _ _).trans ?_
    simp only [mvpoly_eq_lem_219]
    exact h.2

theorem AuxNs6900.mvpoly_aux_3 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : AuxNs6900 D B E) (n : ι) :
    AuxNs6900 (2 * D) B (mvpoly_aux_3 T n E) := by
  have h1 := h.mvpoly_aux_4 T n (mvpolyDef_199 T E)
  have h2 := mvpoly_le_lem_236 T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end h_step_4113

end aux_sym_5167.aux_sym_6953

