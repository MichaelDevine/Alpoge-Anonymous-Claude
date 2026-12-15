module

public import Proofs.WittSubspace.LocWittSubspaceNs830

@[expose] public section

open Polynomial

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc

section h_step_hyp_28126

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_coeff_le_lem_4 (c : WittVector p S) (j i : ℕ) :
    ((WittVector.verschiebung)^[j] c).coeff i = if j ≤ i then c.coeff (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [WittVector.verschiebung_coeff_zero]
    | succ i =>
      rw [WittVector.verschiebung_coeff_succ, ih]
      by_cases h : j ≤ i
      · rw [if_pos h, if_pos (by omega), Nat.add_sub_add_right]
      · rw [if_neg h, if_neg (by omega)]

theorem witt_teichmuller_coeff_eq_zero_lem_2 (t : S) (i : ℕ) :
    (WittVector.teichmuller p t).coeff i = if i = 0 then t else 0 := by
  cases i with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ i => simp [WittVector.teichmuller_coeff_pos p t (i + 1) (Nat.succ_pos i)]

theorem witt_eq_of_coeff_lem_16 {x y : WittVector p S} {j : ℕ} (h : ∀ i ≤ j, x.coeff i = y.coeff i) :
    WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y := by
  apply TruncatedWittVector.ext
  intro i
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact h i (Nat.lt_succ_iff.mp i.2)

theorem coeff_eq_of_witt_lem_102 {x y : WittVector p S} {j : ℕ}
    (h : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y) : x.coeff j = y.coeff j := by
  have h' := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h'

theorem coeff_eq_of_witt_lem_54 (g : (WittVector p S)[X]) {x y : WittVector p S} {j : ℕ}
    (h : ∀ i ≤ j, x.coeff i = y.coeff i) : (g.eval x).coeff j = (g.eval y).coeff j := by
  apply coeff_eq_of_witt_lem_102
  rw [← eval₂_at_apply, ← eval₂_at_apply, witt_eq_of_coeff_lem_16 h]

theorem witt_teichmuller_coeff_lt_lem (x : WittVector p S) (t : S) (j i : ℕ) :
    (WittVector.mk p (fun k => if k < j then x.coeff k else 0) +
        (WittVector.verschiebung)^[j] (WittVector.teichmuller p t)).coeff i =
      if i < j then x.coeff i else if i = j then t else 0 := by
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_coeff_le_lem_4, witt_teichmuller_coeff_eq_zero_lem_2, WittVector.coeff_mk]
    by_cases h : i < j
    · rw [if_pos h, if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_neg h, if_pos (by omega), zero_add]
      by_cases h' : i = j
      · rw [if_pos (by omega), if_pos h']
      · rw [if_neg (by omega), if_neg h']
  · intro k
    rw [witt_coeff_le_lem_4, WittVector.coeff_mk]
    by_cases h : k < j
    · exact Or.inr (if_neg (by omega))
    · exact Or.inl (if_neg h)

theorem witt_coeff_lt_of_prime_lem (x c : WittVector p S) (j : ℕ) :
    (x + (WittVector.verschiebung)^[j] c).coeff j = x.coeff j + c.coeff 0 := by
  set y := WittVector.mk p (fun k => if k < j then x.coeff k else 0)
  set V := (WittVector.verschiebung : WittVector p S →+ WittVector p S)
  have hx : WittVector.truncate (j + 1) x =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j))) := by
    apply witt_eq_of_coeff_lem_16
    intro i hi
    rw [witt_teichmuller_coeff_lt_lem]
    by_cases h : i < j
    · rw [if_pos h]
    · rw [if_neg h, if_pos (by omega), show i = j by omega]
  have hV : ∀ c : WittVector p S, WittVector.truncate (j + 1) (V^[j] c) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (c.coeff 0))) := by
    intro c
    apply witt_eq_of_coeff_lem_16
    intro i hi
    rw [witt_coeff_le_lem_4, witt_coeff_le_lem_4]
    by_cases h : j ≤ i
    · rw [if_pos h, if_pos h, show i - j = 0 by omega, WittVector.teichmuller_coeff_zero]
    · rw [if_neg h, if_neg h]
  have hs : WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j) +
      WittVector.teichmuller p (c.coeff 0))) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [hV, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  have matrix_linear_mem_lem_1702 : WittVector.truncate (j + 1) (x + V^[j] c) =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [map_add, hx, hV c, map_add, add_assoc, ← map_add (WittVector.truncate (j + 1)),
      ← iterate_map_add, hs, ← map_add]
  rw [coeff_eq_of_witt_lem_102 matrix_linear_mem_lem_1702, witt_teichmuller_coeff_lt_lem, if_neg (lt_irrefl j), if_pos rfl]

theorem witt_eq_lem (x w : WittVector p S) (j : ℕ) :
    (WittVector.verschiebung)^[j] x * w =
      (WittVector.verschiebung)^[j] (x * (WittVector.frobenius)^[j] w) := by
  induction j generalizing x w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, ih,
      ← Function.iterate_succ_apply (⇑WittVector.frobenius), Function.iterate_succ_apply' (⇑WittVector.verschiebung)]

theorem witt_coeff_eq_lem_40 [CharP S p] (w : WittVector p S) (j : ℕ) :
    ((WittVector.frobenius)^[j] w).coeff 0 = w.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem witt_deriv_coeff_lt_lem [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j = (g.eval (WittVector.mk p fun i => if i < j then θ.coeff i else 0)).coeff j +
      θ.coeff j * ((derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0)) ^ p ^ j := by
  set y := WittVector.mk p fun i => if i < j then θ.coeff i else 0 with hy
  set h := (WittVector.verschiebung)^[j] (WittVector.teichmuller p (θ.coeff j)) with hh
  have h1 : (g.eval θ).coeff j = (g.eval (y + h)).coeff j := by
    apply coeff_eq_of_witt_lem_54
    intro i hi
    rw [hy, hh, witt_teichmuller_coeff_lt_lem]
    by_cases hij : i < j
    · rw [if_pos hij]
    · rw [if_neg hij, if_pos (by omega), show i = j by omega]
  obtain ⟨k, hk⟩ := binomExpansion g y h
  have hV : (derivative g).eval y * h + k * h ^ 2 = (WittVector.verschiebung)^[j]
      (WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] ((derivative g).eval y) +
        WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] (h * k)) := by
    rw [iterate_map_add, ← witt_eq_lem, ← witt_eq_lem]
    ring
  have infPlaceFinPlaceDiscrDef : h.coeff 0 = 0 := by
    rw [hh, witt_coeff_le_lem_4, if_neg (by omega)]
  have hd : ((derivative g).eval y).coeff 0 = (derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0) := by
    rw [← WittVector.constantCoeff_apply, ← eval₂_at_apply, derivative_map, eval_map,
      WittVector.constantCoeff_apply, hy, WittVector.coeff_mk, if_pos hj]
  rw [h1, hk, add_assoc, hV, witt_coeff_lt_of_prime_lem, WittVector.add_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
    witt_coeff_eq_lem_40, witt_coeff_eq_lem_40, WittVector.mul_coeff_zero, infPlaceFinPlaceDiscrDef, zero_mul, hd,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, add_zero]

end h_step_hyp_28126


section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

theorem weighted_homog_prop_of_mvpoly_poly_lem_18 {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : IsWeightedHomogeneous w (∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr polynomial_rings_le_of_mvpoly_poly_lem_152)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def matrixDef_204 (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem poly_weighted_homog_eq_lem (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (matrixDef_204 p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (matrixDef_204 p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (matrixDef_204 p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [matrixDef_204]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem witt_weighted_homog_prop_lem_4 (δ n : ℕ) :
    IsWeightedHomogeneous (matrixDef_204 p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine weighted_homog_prop_of_mvpoly_poly_lem_18 p (matrixDef_204 p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := poly_weighted_homog_eq_lem p δ δ 0 n
    have h1 := poly_weighted_homog_eq_lem p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

theorem witt_weighted_homog_prop_lem (δ ε n : ℕ) :
    IsWeightedHomogeneous (matrixDef_204 p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine weighted_homog_prop_of_mvpoly_poly_lem_18 p (matrixDef_204 p δ ε) (δ + ε) (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := poly_weighted_homog_eq_lem p δ ε 0 n
    have h1 := poly_weighted_homog_eq_lem p δ ε 1 n
    rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

theorem tot_deg_le_of_mvpoly_poly_lem_124 {τ σ k : Type} [CommRing k] (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ k)
    (w : τ → ℕ) {D : ℕ} (hF : IsWeightedHomogeneous w F D) (hf : ∀ v, (f v).totalDegree ≤ w v) :
    (aeval f F).totalDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * w i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = D := by
        rw [← hF (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]

variable {p} {σ k : Type} [CommRing k]

def WittSubspaceWeightsNs8 (δ : ℕ) (x : WittVector p (MvPolynomial σ k)) : Prop := ∀ i, (x.coeff i).totalDegree ≤ δ * p ^ i

omit [Fact p.Prime] in
theorem WittSubspaceWeightsNs8.mono {δ δ' : ℕ} {x : WittVector p (MvPolynomial σ k)} (h : WittSubspaceWeightsNs8 δ x) (hδ : δ ≤ δ') :
    WittSubspaceWeightsNs8 δ' x :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hδ)

theorem WittSubspaceWeightsNs8.add {δ : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : WittSubspaceWeightsNs8 δ x) (hy : WittSubspaceWeightsNs8 δ y) :
    WittSubspaceWeightsNs8 δ (x + y) := by
  intro i
  rw [WittVector.add_coeff]
  refine tot_deg_le_of_mvpoly_poly_lem_124 _ _ (matrixDef_204 p δ δ) (witt_weighted_homog_prop_lem_4 p δ i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [matrixDef_204] using hx l
  · simpa [matrixDef_204] using hy l

theorem WittSubspaceWeightsNs8.mul {δ ε : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : WittSubspaceWeightsNs8 δ x) (hy : WittSubspaceWeightsNs8 ε y) :
    WittSubspaceWeightsNs8 (δ + ε) (x * y) := by
  intro i
  rw [WittVector.mul_coeff]
  refine tot_deg_le_of_mvpoly_poly_lem_124 _ _ (matrixDef_204 p δ ε) (witt_weighted_homog_prop_lem p δ ε i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [matrixDef_204] using hx l
  · simpa [matrixDef_204] using hy l

theorem witt_mvpoly_poly_eq_lem_10 : WittSubspaceWeightsNs8 0 (0 : WittVector p (MvPolynomial σ k)) := by
  intro i
  simp [WittVector.zero_coeff]

theorem witt_mvpoly_poly_eq_lem_24 : WittSubspaceWeightsNs8 0 (1 : WittVector p (MvPolynomial σ k)) := by
  intro i
  cases i with
  | zero => simp [WittVector.one_coeff_zero]
  | succ i => simp

theorem WittSubspaceWeightsNs8.pow {δ : ℕ} {x : WittVector p (MvPolynomial σ k)} (hx : WittSubspaceWeightsNs8 δ x) (m : ℕ) :
    WittSubspaceWeightsNs8 (m * δ) (x ^ m) := by
  induction m with
  | zero => simpa using witt_mvpoly_poly_eq_lem_24
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hx

theorem sum_mem_of_witt_mvpoly_lem_2 {ι : Type} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ k)) {δ : ℕ}
    (hx : ∀ l ∈ s, WittSubspaceWeightsNs8 δ (x l)) : WittSubspaceWeightsNs8 δ (∑ l ∈ s, x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_mvpoly_poly_eq_lem_10.mono (Nat.zero_le δ)
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (hx l (Finset.mem_insert_self l s)).add (ih fun l' hl' => hx l' (Finset.mem_insert_of_mem hl'))

end Weights


section Universal

variable (p : ℕ) [Fact p.Prime] (r n : ℕ)

noncomputable def IsWittMvpolyPolyLtPred (l : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if h : l < r ∧ i < n then MvPolynomial.X (some (some (⟨l, h.1⟩, ⟨i, h.2⟩))) else 0

noncomputable def IsWittMvpolyPolyLtPred12 : (WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)))[X] :=
  X ^ r + ∑ l ∈ Finset.range r, C (IsWittMvpolyPolyLtPred p r n l) * X ^ l

noncomputable def mvpolyPolyDef_554 : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)
  | 0 => MvPolynomial.X (some none)
  | j + 1 => -MvPolynomial.X none ^ p ^ (j + 1) *
      ((IsWittMvpolyPolyLtPred12 p r n).eval (WittVector.mk p fun i => if i < j + 1 then mvpolyPolyDef_554 i else 0)).coeff (j + 1)
termination_by j => j
decreasing_by all_goals assumption

noncomputable def IsWittMvpolyPolyLtPred4 (j : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if i < j then mvpolyPolyDef_554 p r n i else 0

theorem mvpoly_poly_coeff_eq_lem_200 (j : ℕ) :
    mvpolyPolyDef_554 p r n (j + 1) = -MvPolynomial.X none ^ p ^ (j + 1) *
      ((IsWittMvpolyPolyLtPred12 p r n).eval (IsWittMvpolyPolyLtPred4 p r n (j + 1))).coeff (j + 1) := by
  rw [mvpolyPolyDef_554, IsWittMvpolyPolyLtPred4]

theorem witt_mvpoly_poly_eq_lem_6 (l : ℕ) : WittSubspaceWeightsNs8 1 (IsWittMvpolyPolyLtPred p r n l) := by
  intro i
  rw [IsWittMvpolyPolyLtPred, WittVector.coeff_mk]
  split_ifs
  · rw [MvPolynomial.totalDegree_X, one_mul]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  · simp

theorem witt_subspace_prop_of_witt_mvpoly_lem_12 {B : ℕ} {y : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p))}
    (hy : WittSubspaceWeightsNs8 B y) : WittSubspaceWeightsNs8 (r * B + 1) ((IsWittMvpolyPolyLtPred12 p r n).eval y) := by
  rw [IsWittMvpolyPolyLtPred12, eval_add, eval_pow, eval_X, eval_finset_sum]
  refine ((hy.pow r).mono (Nat.le_succ _)).add (sum_mem_of_witt_mvpoly_lem_2 _ _ fun l hl => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X]
  refine ((witt_mvpoly_poly_eq_lem_6 p r n l).mul (hy.pow l)).mono ?_
  have := Finset.mem_range.mp hl
  have : l * B ≤ r * B := Nat.mul_le_mul_right _ this.le
  omega

theorem mvpoly_poly_tot_deg_le_lem_116 (j : ℕ) : (mvpolyPolyDef_554 p r n j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero =>
    rw [mvpolyPolyDef_554, MvPolynomial.totalDegree_X]
    simp
  | succ j =>
    set B := (2 * r + 2) ^ (j + 1) with hB
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hT : WittSubspaceWeightsNs8 B (IsWittMvpolyPolyLtPred4 p r n (j + 1)) := by
      intro i
      rw [IsWittMvpolyPolyLtPred4, WittVector.coeff_mk]
      split_ifs with hi
      · refine (ih i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp
    have hc := witt_subspace_prop_of_witt_mvpoly_lem_12 p r n hT (j + 1)
    rw [mvpoly_poly_coeff_eq_lem_200, neg_mul, MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    have h_eq_hyp_322 : r * B + 2 ≤ (2 * r + 2) * B := by nlinarith
    calc p ^ (j + 1) + (((IsWittMvpolyPolyLtPred12 p r n).eval (IsWittMvpolyPolyLtPred4 p r n (j + 1))).coeff (j + 1)).totalDegree
        ≤ p ^ (j + 1) + (r * B + 1) * p ^ (j + 1) := Nat.add_le_add_left hc _
      _ = (r * B + 2) * p ^ (j + 1) := by ring
      _ ≤ (2 * r + 2) * B * p ^ (j + 1) := Nat.mul_le_mul_right _ h_eq_hyp_322
      _ = (2 * r + 2) ^ (j + 1 + 1) * p ^ (j + 1) := by rw [hB, pow_succ]; ring

end Universal


section Lift

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem mvpoly_poly_eq_of_witt_deriv_lem {S : Type} [CommRing S] [Algebra (ZMod p) S] [CharP S p]
    (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S) (hg : g.Monic) (hr : g.natDegree = r)
    (hu : u * (derivative (g.map WittVector.constantCoeff)).eval a = 1) (ha : Θ.coeff 0 = a)
    (core_arithmetic_eq_lem_15176 : ∀ j < n, (g.eval Θ).coeff j = 0) (j : ℕ) (hj : j < n) :
    Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (mvpolyPolyDef_554 p r n j) := by
  set φ := MvPolynomial.aeval (R := ZMod p) (fun o : Option (Option (Fin r × Fin n)) =>
    o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) with hφ
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => simp [hφ, mvpolyPolyDef_554, ha]
  | succ j =>
    set y := WittVector.mk p fun i => if i < j + 1 then Θ.coeff i else 0 with hy
    have mvpoly_poly_coeff_eq_lem_106 : WittVector.map φ.toRingHom (IsWittMvpolyPolyLtPred4 p r n (j + 1)) = y := by
      apply WittVector.ext
      intro i
      rw [WittVector.map_coeff, IsWittMvpolyPolyLtPred4, WittVector.coeff_mk, hy, WittVector.coeff_mk]
      split_ifs with hi
      · exact (ih i hi (by omega)).symm
      · exact map_zero _
    have h_eq_hyp_5496 : ∀ l ∈ Finset.range r, WittVector.truncate (j + 2) (WittVector.map φ.toRingHom (IsWittMvpolyPolyLtPred p r n l)) =
        WittVector.truncate (j + 2) (g.coeff l) := by
      intro l hl
      apply witt_eq_of_coeff_lem_16
      intro i hi
      rw [WittVector.map_coeff, IsWittMvpolyPolyLtPred, WittVector.coeff_mk, dif_pos ⟨Finset.mem_range.mp hl, by omega⟩]
      simp [hφ]
    have hU : (IsWittMvpolyPolyLtPred12 p r n).map (WittVector.map φ.toRingHom) =
        X ^ r + ∑ l ∈ Finset.range r, C (WittVector.map φ.toRingHom (IsWittMvpolyPolyLtPred p r n l)) * X ^ l := by
      simp [IsWittMvpolyPolyLtPred12, Polynomial.map_sum]
    have hgs := hg.as_sum
    rw [hr] at hgs
    have matrix_linear_mem_lem_1702 : WittVector.truncate (j + 2) (((IsWittMvpolyPolyLtPred12 p r n).map (WittVector.map φ.toRingHom)).eval y) =
        WittVector.truncate (j + 2) (g.eval y) := by
      rw [hU, hgs]
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, map_add, map_pow, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [h_eq_hyp_5496 l hl]
    have hG : φ (((IsWittMvpolyPolyLtPred12 p r n).eval (IsWittMvpolyPolyLtPred4 p r n (j + 1))).coeff (j + 1)) = (g.eval y).coeff (j + 1) := by
      change φ.toRingHom _ = _
      rw [← WittVector.map_coeff, ← eval₂_at_apply, mvpoly_poly_coeff_eq_lem_106, ← eval_map]
      exact coeff_eq_of_witt_lem_102 matrix_linear_mem_lem_1702
    have h_norm_lt_hyp_26 := witt_deriv_coeff_lt_lem g Θ (j := j + 1) (Nat.succ_pos j)
    rw [core_arithmetic_eq_lem_15176 (j + 1) hj, ha] at h_norm_lt_hyp_26
    have hq : u ^ p ^ (j + 1) * ((derivative (g.map WittVector.constantCoeff)).eval a) ^ p ^ (j + 1) = 1 := by
      rw [← mul_pow, hu, one_pow]
    rw [mvpoly_poly_coeff_eq_lem_200, map_mul, map_neg, map_pow, hG]
    have hX : φ (MvPolynomial.X none) = u := by simp [hφ]
    rw [hX]
    linear_combination (-u ^ p ^ (j + 1)) * h_norm_lt_hyp_26 - Θ.coeff (j + 1) * hq

end Lift

theorem abs_eq_lem_882 : IsWittMvpolyPolyExistsPred52 := by
  intro p _ r n
  refine ⟨mvpolyPolyDef_554 p r n, mvpoly_poly_tot_deg_le_lem_116 p r n, ?_⟩
  intro S _ _ g a u Θ hg hr hu ha core_arithmetic_eq_lem_15176 j hj
  cases subsingleton_or_nontrivial S with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
    exact mvpoly_poly_eq_of_witt_deriv_lem g a u Θ hg hr hu ha core_arithmetic_eq_lem_15176 j hj

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc
