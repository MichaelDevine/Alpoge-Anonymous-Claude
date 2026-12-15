module
public import Proofs.PolynomialRings.WittSubspaceNs1048IdealSuppAbs

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem ideal_le_lem_74 {c c' : ℝ} (h : c ≤ c') (Q : CoreArithmeticNs16 K dep) : IsIdealSuppAbsExistsPred p c Q ≤ IsIdealSuppAbsExistsPred p c' Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, e⟩ => Ideal.subset_span ⟨I, hI.trans h, e⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ideal_prime_eq_zero_lem_2 {c : ℝ} {I : CombinatoricsGraphNs4 dep} (h : deg_ne_lem p 1 I ≤ c) (Q : CoreArithmeticNs16 K dep) : D p K I Q ∈ IsIdealSuppAbsExistsPred p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_supp_sum_eq_zero_lem (ω : ι → ℝ) : deg_ne_lem p ω (0 : CombinatoricsGraphNs4 dep) = 0 := by simp [deg_ne_lem]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) : deg_ne_lem p 1 (Finsupp.single v k) = k * val_iff_lem_160 p v := by
  simp [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_mem_lem_512 {c : ℝ} (h : 0 ≤ c) (Q : CoreArithmeticNs16 K dep) : Q ∈ IsIdealSuppAbsExistsPred p c Q := by
  simpa [witt_subspace_eq_lem_1384] using ideal_prime_eq_zero_lem_2 (p := p) (I := (0 : CombinatoricsGraphNs4 dep)) (by simpa [prime_supp_sum_eq_zero_lem] using h) Q

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_le_lem_214 (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p 1 a := witt_subspace_le_lem_98 (fun _ => by norm_num) a

theorem witt_subspace_mem_lem_560 {I J L : CombinatoricsGraphNs4 dep} (h : absDef_436 p L = absDef_436 p I + absDef_436 p J) :
    deg_ne_lem p 1 L = deg_ne_lem p 1 I + deg_ne_lem p 1 J := by
  simp only [sum_eq_lem_1924, h, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ideal_mem_lem_28 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    D p K I (D p K J Q) ∈ IsIdealSuppAbsExistsPred p (deg_ne_lem p 1 J + deg_ne_lem p 1 I) Q := by
  rw [show D p K I (D p K J Q) = (D p K I * D p K J) Q from rfl, sum_mem_lem_2046, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  exact Ideal.mul_mem_left _ _ (ideal_prime_eq_zero_lem_2 ((witt_subspace_mem_lem_560 hL).le.trans (add_comm _ _).le) Q)

theorem witt_subspace_mem_lem_572 {c : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) (I : CombinatoricsGraphNs4 dep) :
    D p K I R ∈ IsIdealSuppAbsExistsPred p (c + deg_ne_lem p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := hx
    exact ideal_le_lem_74 (by linarith) Q (ideal_mem_lem_28 I J Q)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, sum_mem_lem_210]
    refine Ideal.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    refine Ideal.mul_mem_left _ _ (ideal_le_lem_74 ?_ Q (hx q.2))
    rw [← hq', witt_subspace_le_lem_1044]
    linarith [witt_subspace_le_lem_214 (p := p) q.1]

theorem abs_mem_lem_66 (I : CombinatoricsGraphNs4 dep) (k : ℕ) (Q : CoreArithmeticNs16 K dep) :
    (D p K I ^ k) Q ∈ IsIdealSuppAbsExistsPred p (k * deg_ne_lem p 1 I) Q := by
  induction k with
  | zero => simpa using witt_subspace_mem_lem_512 (p := p) le_rfl Q
  | succ k ih => simpa [pow_succ', add_mul] using witt_subspace_mem_lem_572 ih I

theorem witt_subspace_mem_lem_198 (I : CombinatoricsGraphNs4 dep) (k : ℕ) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ submoduleAbsDef_16 p dep K 1 (γ - k * deg_ne_lem p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [pow_succ', add_mul, sub_add_eq_sub_sub] using witt_subspace_mem_lem_86 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_le_lem_758 {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hQ
  linarith [supp_iff_lem_32.1 h a (mem_support_iff.2 ha), witt_subspace_le_lem_214 (p := p) a]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem supp_mem_lem_64 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) (c : K) :
    monomial a c ∈ submoduleAbsDef_16 p dep K ω (deg_ne_lem p ω a) := by
  intro b hb
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  rfl

section IsMatrixLinearIffPred80
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep :=
  weightedHomogeneousComponent (fun v : ConvexMeasureNs106 dep => (1 : ι → ℝ) v.1.1 * val_iff_lem_160 p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_homog_eq_lem_32 {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : ConvexMeasureNs106 dep => (1 : ι → ℝ) v.1.1 * val_iff_lem_160 p v) Q γ :=
  fun a ha => supp_iff_lem_32.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_zero_lem_228 {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) : comp p dep K γ Q = Q :=
  (weighted_homog_eq_lem_32 h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem submodule_abs_exists_lem_32 {Q : CoreArithmeticNs16 K dep} {γ δ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hδ : δ ≠ γ) :
    comp p dep K δ Q = 0 :=
  (weighted_homog_eq_lem_32 h).weightedHomogeneousComponent_ne δ hδ

theorem submodule_abs_exists_lem_50 {c γ δ : ℝ} {Q R : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (h : R ∈ IsIdealSuppAbsExistsPred p c Q)
    (B : CoreArithmeticNs16 K dep) : comp p dep K δ (R * B) ∈
      Submodule.span K
        {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ ∃ A ∈ IsSubmoduleAbsLePred p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [B.as_sum, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases eq_or_ne (D p K I Q) 0 with h0 | h0
    · simp [h0]
    have hD := witt_subspace_mem_lem_86 I hQ
    have hm := supp_mem_lem_64 (p := p) 1 a (B.coeff a)
    by_cases hδ : δ = γ - deg_ne_lem p 1 I + deg_ne_lem p 1 a
    · subst hδ
      rw [witt_subspace_eq_zero_lem_228 (witt_subspace_mem_lem_150 hD hm)]
      refine Submodule.subset_span
        ⟨I, hI, monomial a (B.coeff a), supp_iff_lem_50.2 fun a' ha' => ?_, rfl⟩
      linarith [supp_iff_lem_32.1 hm a' ha', witt_subspace_le_lem_758 h0 hD]
    · rw [submodule_abs_exists_lem_32 (witt_subspace_mem_lem_150 hD hm) hδ]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_mul, map_add] using Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx => rw [smul_eq_mul, mul_assoc, mul_left_comm]; exact hx _
end IsMatrixLinearIffPred80

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
