module
public import Proofs.WittVector.WittPadicMvpoly2
public import Proofs.WittVector.WittDerivationMvpolyEq9

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {S : Type} [CommRing S]

theorem aux_lem_480 (h0 : c 0 = 1) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N, (c i : S) * 0 ^ i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp [Finset.sum_range_succ', h0]

theorem aux_ne_zero_lem_663 (n : ℕ) : p ^ n ≠ 0 := (pow_pos (Fact.out : p.Prime).pos n).ne'

theorem witt_eq_lem_27 (h0 : c 0 = 1) (n : ℕ) (ν : S) : wittFinsetCoeffDef_4 c n (0 : WittVector p S) ν = 1 := by
  simp only [wittFinsetCoeffDef_4, WittVector.zero_coeff, zero_mul]
  exact Finset.prod_eq_one fun _ _ => aux_lem_480 h0 (aux_ne_zero_lem_663 n)

theorem eq_of_witt_lem_9 (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p S) : wittFinsetCoeffDef_4 c n ξ 0 = 1 := by
  simp only [wittFinsetCoeffDef_4, zero_pow (aux_ne_zero_lem_663 _), mul_zero]
  exact Finset.prod_eq_one fun _ _ => aux_lem_480 h0 (aux_ne_zero_lem_663 n)

theorem eq_of_witt_lem_13 (h0 : c 0 = 1) {n n' : ℕ} (hn : n ≤ n') (ξ : WittVector p S) {ν : S}
    (hν : ν ^ p ^ n = 0) : wittFinsetCoeffDef_4 c n' ξ ν = wittFinsetCoeffDef_4 c n ξ ν := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have aux_sym_6589 : ∀ i, p ^ n ≤ i → ν ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold wittFinsetCoeffDef_4
  rw [← Finset.prod_range_mul_prod_Ico _ hn, Finset.prod_eq_one (s := Finset.Ico n n'), mul_one]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right hp hn),
      Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    intro i hi
    rw [mul_pow, ← pow_mul, aux_sym_6589 _ ((Finset.mem_Ico.1 hi).1.trans
      (Nat.le_mul_of_pos_left i (pow_pos hp k))), mul_zero, mul_zero]
  · intro k hk
    rw [aux_sym_6589 _ (Nat.pow_le_pow_right hp (Finset.mem_Ico.1 hk).1), mul_zero]
    exact aux_lem_480 h0 (aux_ne_zero_lem_663 n')

theorem eq_of_witt_lem_5 (hc : WittStruct2 p c) (hp : (p : S) = 0) {n : ℕ} {ν : S} (hν : ν ^ p ^ n = 0)
    (ξ : WittVector p S) : wittFinsetCoeffDef_4 c n ξ ν * wittFinsetCoeffDef_4 c n (-ξ) ν = 1 := by
  have h := hc.add S hp n ν hν ξ (-ξ)
  rwa [add_neg_cancel, witt_eq_lem_27 hc.zero, eq_comm] at h

theorem finset_coeff_eq_of_witt_lem_2 (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) {ξ : WittVector p S}
    (hξ : ∀ k ≠ j, ξ.coeff k = 0) (ν : S) :
    wittFinsetCoeffDef_4 c n ξ ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff j * ν ^ p ^ j) ^ i := by
  unfold wittFinsetCoeffDef_4
  refine Finset.prod_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => ?_
  simp only [hξ k hk, zero_mul]
  exact aux_lem_480 h0 (aux_ne_zero_lem_663 n)

variable {K : Type} [CommRing K] [Algebra K S]

theorem aux_lem_30607 (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p K) (ν : S) :
    ∃ g : Polynomial K, g.coeff 0 = 1 ∧
      wittFinsetCoeffDef_4 c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨wittFinsetCoeffDef_4 c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [wittFinsetCoeffDef_4, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, WittVector.map_coeff, Polynomial.eval_C,
      Polynomial.eval_X]
    exact eq_of_witt_lem_9 h0 n ξ
  · simp only [wittFinsetCoeffDef_4, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff,
      Polynomial.aeval_C, Polynomial.aeval_X]

theorem aux_sym_8037 {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (g : Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  refine Polynomial.induction_on' g (fun f f' hf hf' => ?_) (fun s a => ?_)
  · rw [map_add]
    exact N.add_mem hf hf'
  · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact N.smul_mem a (h s)

theorem poly_aeval_mem_of_submodule_lem {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N)
    {g : Polynomial K} (hg : g.coeff 0 = 1) : Polynomial.aeval ν g - 1 ∈ N := by
  have h' : ∀ s, ν ^ s ∈ N.comap (LinearMap.mulLeft K ν) := fun s => by
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← pow_succ'] using h s
  rw [← Polynomial.X_mul_divX_add g, hg, map_one, map_add, map_mul, Polynomial.aeval_X, map_one,
    add_sub_cancel_right]
  exact aux_sym_8037 h' g.divX

theorem witt_mem_of_submodule_lem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (z : ℤ) : wittFinsetCoeffDef_4 c n (z : WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := aux_lem_30607 h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aux_sym_8037 h g

theorem witt_mem_of_submodule_lem_2 (h0 : c 0 = 1) {N : Submodule K S} {ν : S}
    (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ) (z : ℤ) : wittFinsetCoeffDef_4 c n (z : WittVector p S) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := aux_lem_30607 h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ poly_aeval_mem_of_submodule_lem h hg0

theorem witt_finset_lem (K : Type) [CommRing K] [CharP K p] [Algebra K S] (h0 : c 0 = 1) {n j : ℕ}
    (hj : j < n) (ν : S) :
    wittFinsetCoeffDef_4 c n ((((p : ℤ) ^ j : ℤ)) : WittVector p S) ν =
      ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ν ^ p ^ j) ^ i := by
  have hz : ((((p : ℤ) ^ j : ℤ)) : WittVector p S) =
      WittVector.map (algebraMap K S) ((p : WittVector p K) ^ j) := by
    simp
  rw [hz, finset_coeff_eq_of_witt_lem_2 h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]

theorem witt_coeff_eq_lem_25 (hp : (p : S) = 0) (ξ : WittVector p S) (i k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  nontriviality S
  haveI : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  exact WittVector.iterate_frobenius_coeff ξ i k

theorem witt_eq_lem_25 (z : ℤ) (i : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z : WittVector p S) = z := by
  induction i <;> simp [Function.iterate_succ_apply', *]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
