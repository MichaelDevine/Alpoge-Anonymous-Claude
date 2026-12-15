module
public import Proofs.MatrixLinear.WittSubspaceNs1048IdealSuppAbs

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem ideal_le_lem_74 {c c' : ℝ} (h : c ≤ c') (Q : CoreArithmeticNs16 K dep) : IsIdealSuppAbsExistsPred p c Q ≤ IsIdealSuppAbsExistsPred p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ideal_prime_eq_zero_lem_2 {c : ℝ} {I : CombinatoricsGraphNs4 dep} (h : deg_ne_lem p 1 I ≤ c) (Q : CoreArithmeticNs16 K dep) : D p K I Q ∈ IsIdealSuppAbsExistsPred p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_supp_sum_eq_zero_lem (ω : ι → ℝ) : deg_ne_lem p ω (0 : CombinatoricsGraphNs4 dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) : deg_ne_lem p 1 (Finsupp.single v k) = k * val_iff_lem_160 p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_mem_lem_512 {c : ℝ} (h : 0 ≤ c) (Q : CoreArithmeticNs16 K dep) : Q ∈ IsIdealSuppAbsExistsPred p c Q := by
  have h0 : D p K (0 : CombinatoricsGraphNs4 dep) Q ∈ IsIdealSuppAbsExistsPred p c Q := ideal_prime_eq_zero_lem_2 (by rw [prime_supp_sum_eq_zero_lem]; exact h) Q
  rwa [witt_subspace_eq_lem_1384] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_le_lem_214 (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p 1 a := witt_subspace_le_lem_98 (fun _ => zero_le_one) a

theorem witt_subspace_mem_lem_560 {I J L : CombinatoricsGraphNs4 dep} (h : absDef_436 p L = absDef_436 p I + absDef_436 p J) : deg_ne_lem p 1 L = deg_ne_lem p 1 I + deg_ne_lem p 1 J := by
  rw [sum_eq_lem_1924, sum_eq_lem_1924, sum_eq_lem_1924, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem ideal_mem_lem_28 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) : D p K I (D p K J Q) ∈ IsIdealSuppAbsExistsPred p (deg_ne_lem p 1 J + deg_ne_lem p 1 I) Q := by
  rw [← Module.End.mul_apply, sum_mem_lem_2046, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (ideal_prime_eq_zero_lem_2 (by rw [witt_subspace_mem_lem_560 hL, add_comm]) Q)

theorem witt_subspace_mem_lem_572 {c : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) (I : CombinatoricsGraphNs4 dep) :
    D p K I R ∈ IsIdealSuppAbsExistsPred p (c + deg_ne_lem p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := hx
    exact ideal_le_lem_74 (by linarith) Q (ideal_mem_lem_28 I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, sum_mem_lem_210]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (ideal_le_lem_74 ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, witt_subspace_le_lem_1044]
    linarith [witt_subspace_le_lem_214 (p := p) q.1]

theorem abs_mem_lem_66 (I : CombinatoricsGraphNs4 dep) (k : ℕ) (Q : CoreArithmeticNs16 K dep) : (D p K I ^ k) Q ∈ IsIdealSuppAbsExistsPred p (k * deg_ne_lem p 1 I) Q := by
  induction k with
  | zero => simpa using witt_subspace_mem_lem_512 le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact witt_subspace_mem_lem_572 ih I

theorem witt_subspace_mem_lem_198 (I : CombinatoricsGraphNs4 dep) (k : ℕ) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ submoduleAbsDef_16 p dep K 1 (γ - k * deg_ne_lem p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact witt_subspace_mem_lem_86 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_le_lem_758 {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← supp_iff_lem_32.1 h a ha]
  exact witt_subspace_le_lem_214 a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem supp_mem_lem_64 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) (c : K) : monomial a c ∈ submoduleAbsDef_16 p dep K ω (deg_ne_lem p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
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
theorem submodule_abs_exists_lem_32 {Q : CoreArithmeticNs16 K dep} {γ δ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (weighted_homog_eq_lem_32 h).weightedHomogeneousComponent_ne δ hδ

theorem submodule_abs_exists_lem_50 {c γ δ : ℝ} {Q R : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (h : R ∈ IsIdealSuppAbsExistsPred p c Q) (B : CoreArithmeticNs16 K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ ∃ A ∈ IsSubmoduleAbsLePred p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := witt_subspace_mem_lem_86 I hQ
      have hx := witt_subspace_mem_lem_150 hD (supp_mem_lem_64 1 a b)
      by_cases hδ : δ = γ - deg_ne_lem p 1 I + deg_ne_lem p 1 a
      · rw [← hδ] at hx
        rw [witt_subspace_eq_zero_lem_228 hx]
        refine Submodule.subset_span ⟨I, hI, _, supp_iff_lem_50.2 fun a' ha' => ?_, rfl⟩
        linarith [supp_iff_lem_32.1 (supp_mem_lem_64 (p := p) 1 a b) a' ha', witt_subspace_le_lem_758 h0 hD]
      · rw [submodule_abs_exists_lem_32 hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end IsMatrixLinearIffPred80

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
