module
public import Proofs.Derivation.DerivationMvpolyLog
import Proofs.Derivation.DerivationMvpolyMatrixLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

private def optionDef_15 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def mvpolyCoeffOptionDef_3 {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (optionDef_15 N m) (P.coeff m)

private theorem eq_of_option_lem_57 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    optionDef_15 N m none = N - m none := by
  classical
  simp [optionDef_15, Finsupp.update_apply]

private theorem eq_of_option_lem_49 {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : optionDef_15 N m = optionDef_15 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [eq_of_option_lem_57] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [optionDef_15, Finsupp.update_apply] using this

private theorem sum_le_of_option_lem_3 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((optionDef_15 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [eq_of_option_lem_57]
  simp only [optionDef_15, Finsupp.some_update_none]
  omega

private theorem prod_of_option_lem_2 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((optionDef_15 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [eq_of_option_lem_57]
  simp only [optionDef_15, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem option_aeval_of_mvpoly_lem_12 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (mvpolyCoeffOptionDef_3 N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvpolyCoeffOptionDef_3, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    prod_of_option_lem_2 f hf y m ((aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_le_lem_232 P hm none).trans hP)]

private theorem coeff_eq_of_mvpoly_option_lem_5 {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (mvpolyCoeffOptionDef_3 N P).coeff (optionDef_15 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_le_lem_232 P hm' none).trans hP
  rw [mvpolyCoeffOptionDef_3, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' aux_sym_8036
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => aux_sym_8036 (eq_of_option_lem_49 (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem ne_zero_of_mvpoly_option_lem_7 {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : mvpolyCoeffOptionDef_3 N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := coeff_eq_of_mvpoly_option_lem_5 P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem aux_le_lem_5326 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := aux_le_lem_3984 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem of_mvpoly_option_lem_4 {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : aux_sym_270 X (size L) P) : aux_sym_270 X (size (L + 1)) (mvpolyCoeffOptionDef_3 (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((sum_le_of_option_lem_3 _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := aux_le_lem_5326 L
    omega
  · refine (aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    simp only [aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]
    exact hP.2.trans (Nat.pow_le_pow_right hX (aux_sym_7553 (Nat.le_succ L)))

theorem aux_lem_30563 : auxDef_10985 := by
  intro F _ 𝒢 X L f hX hf aux_sym_1515
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      aux_lem_30828 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (aux_lt_lem_477 _).ne') (mvpoly_lem_35 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (aux_sym_1515 h0), mvpolyCoeffOptionDef_3 (size L) P, ne_zero_of_mvpoly_option_lem_7 hPs.1 hP0,
      of_mvpoly_option_lem_4 hX hPs, ?_⟩
    have := option_aeval_of_mvpoly_lem_12 f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end aux_sym_5167.V.AuxNs1303
