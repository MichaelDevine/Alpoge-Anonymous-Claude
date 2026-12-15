import Proofs.WittSubspace.WittSubspaceNs972WittTeichmullerEq
import Proofs.WittSubspace.WittSubspaceNs972UniversalWittSubspaceMem

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section submoduleProdDef_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem witt_subspace_le_lem_340 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (w w' :
    ℝ) :
    matrix_linear_eq_lem_7632 p K n w r * matrix_linear_eq_lem_7632 p K n w' r ≤ matrix_linear_eq_lem_7632 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, witt_subspace_mem_lem_150 hX hY, (ev K _ r).map_mul X Y⟩

private theorem witt_subspace_mem_lem_438 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) :
    (1 : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) ∈ matrix_linear_eq_lem_7632 p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, supp_iff_lem_32.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, witt_subspace_eq_zero_lem_118]

private theorem witt_subspace_mem_lem_494 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (hx : x ∈ matrix_linear_eq_lem_7632 p K n w r * IsSubmoduleAbsLePred p _ K 1
        (a * w))
    (hy : y ∈ matrix_linear_eq_lem_7632 p K n w' r * IsSubmoduleAbsLePred p _ K 1 (a * w')) :
    x * y ∈ matrix_linear_eq_lem_7632 p K n (w + w') r * IsSubmoduleAbsLePred p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (witt_subspace_le_lem_340 r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy) h

private theorem witt_subspace_mem_of_coeff_lem_20 {ι κ σ : Type} (r : ArtinGaloisNs1088 p κ
    (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι))
    (z : ArtinGaloisNs1088 p σ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (a : ℝ)
    (hz : ∀ v : ConvexMeasureNs106 fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ matrix_linear_eq_lem_7632 p K n (val_iff_lem_160 p v) r * IsSubmoduleAbsLePred p _ K 1 (a * val_iff_lem_160 p v))
    (I : CombinatoricsGraphNs4 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ matrix_linear_eq_lem_7632 p K n (deg_ne_lem p 1 I) r * IsSubmoduleAbsLePred p _ K 1 (a * deg_ne_lem p 1 I) := by
  classical
  have h1 : (1 : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) ∈ matrix_linear_eq_lem_7632 p K n 0 r * IsSubmoduleAbsLePred p _ K 1 (a * 0) := by
    rw [← mul_one (1 : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι), mul_zero]
    exact Submodule.mul_mem_mul (witt_subspace_mem_lem_438 r) (witt_subspace_mem_lem_580 le_rfl)
  have deriv_coeff_nat_deg_le_lem_6 (v : ConvexMeasureNs106 fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      matrix_linear_eq_lem_7632 p K n (k * val_iff_lem_160 p v) r * IsSubmoduleAbsLePred p _ K 1 (a * (k * val_iff_lem_160 p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact witt_subspace_mem_lem_494 r a ih (hz v)
  have key (s : Finset (ConvexMeasureNs106 fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      matrix_linear_eq_lem_7632 p K n (∑ v ∈ s, (I v : ℝ) * val_iff_lem_160 p v) r *
        IsSubmoduleAbsLePred p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * val_iff_lem_160 p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_494 r a (deriv_coeff_nat_deg_le_lem_6 v (I v)) ih
  have e : deg_ne_lem p 1 I = ∑ v ∈ I.support, (I v : ℝ) * val_iff_lem_160 p v := by
    simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem witt_subspace_le_lem_1342 {ι κ : Type} {a : ℝ} {Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι}
    (hn : 0 < n)
    {I : CombinatoricsGraphNs4 fun _ : κ => n} {x : ℕ} (hI : deg_ne_lem p 1 I ≤ x)
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - primeDef_202 p I)) ∈ IsSubmoduleAbsLePred p _ K 1 (n * a * (x - deg_ne_lem p 1 I)) := by
  have hL := witt_subspace_le_lem_750 hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine witt_subspace_mem_lem_394 (le_of_eq ?_) (abs_mem_lem_232 hQ _)
  push_cast [hL, witt_subspace_eq_lem_1880, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end submoduleProdDef_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem witt_subspace_prop_of_tot_deg_lem {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (h_step_hyp_40868 : WittSubspaceNs940.coeffDef_18 p K n (β := β) den ≠ 0) {b : ℕ} {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n
        (α ⊕ β)} (val_prod_le_lem_4 : t ≤ b)
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) (hV : WittSubspaceNs940.SubmoduleCoeffStruct4 p K n den num A) :
    WittSubspaceNs940.coeffDef_18 p K n (β := β) den ^ (n * (b - t)) * wittSubspaceDef_1024 p K n den num
        t A ∈
      WittSubspaceNs940.submoduleDef_168 p K n t b (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (wittDef_20 p K n (β := β) den).coeff 0 ∈
      IsSubmoduleAbsLePred p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using witt_subspace_prop_of_witt_mvpoly_lem_40 (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : CombinatoricsGraphNs4 (fun _ : α ⊕ β => n) → WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β) := fun I => D p K I A *
    ((wittDef_20 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - primeDef_202 p I)) *
      ev K _ (sumDef_26 p K n den num) (monomial I 1)) with hf
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : WittSubspaceNs940.coeffDef_18 p K n (β := β) den ^ (n * (b - t)) * wittSubspaceDef_1024 p K
      n den num t A =
      ∑ I ∈ primeDef_134 p (fun _ : α ⊕ β => n) t, f I := by
    rw [coeff_sum_mem_lem_54, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := witt_subspace_le_lem_750 hn (witt_subspace_iff_lem_108.1 hI).le
    have h_ne_zero_hyp_1758 := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) val_prod_le_lem_4)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - primeDef_202 p I) =
        n * (p ^ (n - 1) * b - primeDef_202 p I) := by
      zify [val_prod_le_lem_4, hL, h_ne_zero_hyp_1758]
      ring
    simp only [hf, WittSubspaceNs940.coeffDef_18, wittDef_20]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (primeDef_70 p (fun _ : α ⊕ β => n) b)
    (fun I => deg_ne_lem p 1 I < t) f
  have h_lt_hyp_1820 : (primeDef_70 p (fun _ : α ⊕ β => n) b).filter (fun I => deg_ne_lem p 1 I < t) =
      primeDef_134 p _ t := by
    ext I
    rw [Finset.mem_filter, witt_subspace_iff_lem_102, witt_subspace_iff_lem_108]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast val_prod_le_lem_4), h⟩⟩
  rw [h_lt_hyp_1820, witt_subspace_prop_of_witt_mvpoly_lem_76 den num hn h_step_hyp_40868 hA hV] at hsplit
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, witt_subspace_iff_lem_102, not_lt] at hI
  obtain ⟨h_le_hyp_2164, h_le_hyp_15188⟩ := hI
  have hm := witt_subspace_mem_of_coeff_lem_20 (WittSubspaceNs940.wittSubspaceDef_40 p K n den num)
      (sumDef_26 p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [sumDef_26]
      · simpa [val_iff_lem_160, h, mul_assoc] using
          coeff_mem_of_witt_mvpoly_lem_4 den num hden hnum l v.2) I
  have h_step_hyp_10362 : matrix_linear_eq_lem_7632 p K n (deg_ne_lem p 1 I) (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) ≤
      WittSubspaceNs940.submoduleDef_168 p K n t b (WittSubspaceNs940.wittSubspaceDef_40 p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).symm ▸ h_le_hyp_15188,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).symm ▸ h_le_hyp_2164⟩
  have hy := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_516 I hA) (witt_subspace_le_lem_1342 hn h_le_hyp_2164 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_step_hyp_10362 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := witt_subspace_le_lem_98 (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * deg_ne_lem p 1 I + ((b : ℝ) - deg_ne_lem p 1 I + n * c * (b - deg_ne_lem p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (sumDef_26 p K n den num) (monomial I 1) * (D p K I A *
      (wittDef_20 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - primeDef_202 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_394 hle (witt_subspace_mem_lem_190 hx hy)) hx

end ExplicitBounds.WittSubspaceNs972
