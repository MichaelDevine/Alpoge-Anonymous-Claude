import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

noncomputable section

namespace ExplicitBounds.WittSubspaceNs1048

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem supp_sum_mem_lem_24 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem witt_subspace_mem_lem_182 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => witt_subspace_mem_lem_182 hQ h

theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem submodule_le_lem_22 (x y : ℝ) :
    IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

theorem sum_prod_mem_lem_224 {α : Type} (S : Finset α) (f : α → CoreArithmeticNs16 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (c i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_subspace_mem_of_submodule_lem_8 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : P ∈ M * IsSubmoduleAbsLePred p dep K ω y :=
  mul_le_mul' le_rfl (witt_subspace_mem_lem_394 h) hP

theorem submodule_mem_lem_314 (M : Submodule K (CoreArithmeticNs16 K dep)) {P : CoreArithmeticNs16 K dep} (hP : P ∈ M) :
    P ∈ M * IsSubmoduleAbsLePred p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP witt_subspace_mem_lem_580

theorem witt_subspace_mem_of_submodule_lem_30 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ M * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) :
    P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (submodule_le_lem_22 x y) h1

theorem witt_subspace_mem_of_submodule_lem_4 (M : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ M * IsSubmoduleAbsLePred p dep K ω y) :
    P * Q ∈ M * IsSubmoduleAbsLePred p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact witt_subspace_mem_of_submodule_lem_30 M hQ hP

theorem witt_subspace_mem_of_submodule_lem_28 (A B : Submodule K (CoreArithmeticNs16 K dep)) {x y : ℝ} {P Q : CoreArithmeticNs16 K dep}
    (hP : P ∈ A * IsSubmoduleAbsLePred p dep K ω x) (hQ : Q ∈ B * IsSubmoduleAbsLePred p dep K ω y) :
    P * Q ∈ (A * B) * IsSubmoduleAbsLePred p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * IsSubmoduleAbsLePred p dep K ω x * (B * IsSubmoduleAbsLePred p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (submodule_le_lem_22 x y) h1

theorem card_prod_le_of_submodule_lem_2 {α : Type} (M : Submodule K (CoreArithmeticNs16 K dep))
    (A : α → Submodule K (CoreArithmeticNs16 K dep)) (y : α → CoreArithmeticNs16 K dep) {a b c e β : ℝ} (h_le_hyp_2972 : e + a ≤ β)
    (h_le_hyp_1730 : b ≤ β) (h_le_hyp_13660 : c ≤ β) (hA : ∀ i, A i ≤ IsSubmoduleAbsLePred p dep K ω e)
    (hy : ∀ i, y i ∈ A i * IsSubmoduleAbsLePred p dep K ω a ⊔ M * IsSubmoduleAbsLePred p dep K ω b)
    (hc : ∀ i, y i ∈ IsSubmoduleAbsLePred p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ IsSubmoduleAbsLePred p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * IsSubmoduleAbsLePred p dep K ω (S.card * a) ⊔
        M * IsSubmoduleAbsLePred p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 witt_subspace_mem_lem_580,
      Submodule.mem_sup_left (submodule_mem_lem_314 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨h_step_hyp_39254, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) h_step_hyp_39254).trans ((submodule_le_lem_22 _ _).trans (witt_subspace_mem_lem_394 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, core_arithmetic_le_lem_5742, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, h_step_hyp_19990⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_hyp_1960 : x1 ∈ IsSubmoduleAbsLePred p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' h_step_hyp_39254 le_rfl).trans (submodule_le_lem_22 _ _) hx1
    have e1 : y j * (x1 + core_arithmetic_le_lem_5742) = core_arithmetic_le_lem_1694 * x1 + y2 * x1 + y j * core_arithmetic_le_lem_5742 := by rw [← h_step_hyp_19990]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_28 _ _ hy1 hx1) (by push_cast; linarith)
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_30 M hy2 h_mem_hyp_1960)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2972 hn])
    · exact witt_subspace_mem_of_submodule_lem_8 _ (witt_subspace_mem_of_submodule_lem_4 M (hc j) hx2) (by push_cast; nlinarith)

private theorem witt_subspace_eq_lem_2694 (U : Fin 2 → CoreArithmeticNs16 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem witt_subspace_le_of_mvpoly_poly_lem_20 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem matrix_linear_mem_of_mvpoly_poly_lem_128 (M : Submodule K (CoreArithmeticNs16 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : CoreArithmeticNs16 K dep}
    (hu : u ∈ IsSubmoduleAbsLePred p dep K ω e) (hu' : u' ∈ IsSubmoduleAbsLePred p dep K ω e) (hd : u - u' ∈ M * IsSubmoduleAbsLePred p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * IsSubmoduleAbsLePred p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ IsSubmoduleAbsLePred p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hu i) (abs_mem_lem_232 hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using witt_subspace_mem_of_submodule_lem_30 M hd hs

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → CoreArithmeticNs16 K dep)
    (hU : ∀ i, U i ∈ IsSubmoduleAbsLePred p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ IsSubmoduleAbsLePred p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [witt_subspace_eq_lem_2694]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hU 0) _) (abs_mem_lem_232 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast witt_subspace_le_of_mvpoly_poly_lem_20 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem matrix_linear_mem_of_ideal_lem_70 (M : Submodule K (CoreArithmeticNs16 K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → CoreArithmeticNs16 K dep) (hU : ∀ i, U i ∈ IsSubmoduleAbsLePred p dep K ω e) (hU' : ∀ i, U' i ∈ IsSubmoduleAbsLePred p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * IsSubmoduleAbsLePred p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * IsSubmoduleAbsLePred p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [witt_subspace_eq_lem_2694, witt_subspace_eq_lem_2694, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast witt_subspace_le_of_mvpoly_poly_lem_20 hh hs
  refine add_mem (witt_subspace_mem_of_submodule_lem_8 M (witt_subspace_mem_of_submodule_lem_30 M
      (matrix_linear_mem_of_mvpoly_poly_lem_128 M he (hU 0) (hU' 0) (hd 0) _) (abs_mem_lem_232 (hU 1) _)) ?_)
    (witt_subspace_mem_of_submodule_lem_8 M (witt_subspace_mem_of_submodule_lem_4 M (abs_mem_lem_232 (hU' 0) _)
      (matrix_linear_mem_of_mvpoly_poly_lem_128 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem matrix_linear_mem_of_mvpoly_poly_lem_60 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoreArithmeticNs16 K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ IsSubmoduleAbsLePred p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ IsSubmoduleAbsLePred p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← IsPolyCoeffNatDegLePred6, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (sum_prod_mem_lem_224 _ _ _ fun i _ => by rw [map_pow]; exact abs_mem_lem_232 (hX i) _)

private theorem witt_subspace_mem_lem_518 {l : ι} (hl : 1 ≤ dep l) : IsPolynomialRingsExistsPred102 p dep K (X l) ∈ IsSubmoduleAbsLePred p dep K 1 1 := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, WittSubspaceNs882.witt_coeff_eq_lem_34 hl, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, WittSubspaceNs882.wittSubspaceDef_22, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem witt_subspace_mem_of_mvpoly_poly_lem_120 (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 δ := by
  simpa using matrix_linear_mem_of_mvpoly_poly_lem_60 (IsPolynomialRingsExistsPred102 p dep K) (fun l => witt_subspace_mem_lem_518 (h0 l)) hf

end ExplicitBounds.WittSubspaceNs1048

end
