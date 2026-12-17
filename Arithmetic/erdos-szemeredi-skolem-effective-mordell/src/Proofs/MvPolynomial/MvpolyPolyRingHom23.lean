module
public import Proofs.MvPolynomial.MvpolyPolyFinset10
public import Proofs.MvPolynomial.MvpolyFinsetSumEqZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5223
open Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72

variable {τ ι : Type} [Fintype ι]

def aux_sym_5556 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem eval_eq_of_mvpoly_ring_hom_lem_27 {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (aux_sym_5556 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [aux_sym_5556, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def auxDef_4963 (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := AuxNs302 (k * d) (k * (b + k * d + 1)) F

theorem mvpoly_lem_202 (d b : ℕ) : auxDef_4963 d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.AuxNs5083.aux_sym_413
  · exact mvpoly_lem_95 0

theorem of_mvpoly_lem_220 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : auxDef_4963 d b k X) (hF : AuxNs302 d b F) :
    auxDef_4963 d b (k + 1) (X * F) := by
  refine aux_lem_20031 (of_mvpoly_lem_353 hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem of_mvpoly_lem_337 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : auxDef_4963 d b k X) (hF : AuxNs302 d b F) (j : ℕ) :
    auxDef_4963 d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact of_mvpoly_lem_220 ih hF

omit [Fintype ι] in
theorem sum_prod_mem_of_mvpoly_lem_11 {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, AuxNs302 d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : auxDef_4963 d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_202 d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact of_mvpoly_lem_337 ih (hA a) _

theorem of_mvpoly_lem_87 {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : auxDef_4963 d b k F) (hk : k ≤ k') : auxDef_4963 d b k' F :=
  aux_lem_20031 h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem sum_mem_of_mvpoly_finset_lem_6 {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, AuxNs302 d b (T i)) : AuxNs302 d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.mvpolyCoeffSumDef_22 _ ≤ _
    refine (aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.AuxNs4289.sum_le_of_mvpoly_finset_lem_10
      aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.aux_lem_16481 s _).trans ?_
    have h_step_12338 : ∀ i ∈ s, aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.mvpolyCoeffSumDef_22 ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.mvpolyCoeffSumDef_22 ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.mvpolyCoeffSumDef_22
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum h_step_12338
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem of_mvpoly_lem_345 {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : aux_sym_388 D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, AuxNs302 d b (A l)) (hB : AuxNs302 d b B) :
    AuxNs302 (D * d) (D * (b + D * d + 1) + D) (aux_sym_5556 ρ A B D) := by
  classical
  have h_step_12338 : ∀ m ∈ ρ.support, auxDef_4963 d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := of_mvpoly_lem_337 (sum_prod_mem_of_mvpoly_lem_11 A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sum_mem_of_mvpoly_finset_lem_6 ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ h_step_12338
  exact aux_lem_20031 h le_rfl (by omega)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5223
