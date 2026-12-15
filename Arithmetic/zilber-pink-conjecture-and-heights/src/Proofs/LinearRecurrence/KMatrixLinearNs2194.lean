import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466
import Proofs.MatrixLinear.LTacStep18
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.PolynomialRingsNs606 (CoreArithmeticNs2466 wt abs_exists_lem matrix_linear_prop_lem_2132 PolynomialRingsNs1070 matrix_linear_eq_lem_3254)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {A M N : CoreArithmeticNs1920 n K} {ψ : K → K} {V W I : CoreArithmeticNs2466 n K} {a b c s h u v w x y z : IsPolynomialRingsEqPred490 n K}
  {μ : K} {p q r : ℤ → Prop}

def MatrixLinearNs2194 (A M : CoreArithmeticNs1920 n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def PolynomialRingsNs64 (A : CoreArithmeticNs1920 n K) : Prop := ∀ W : CoreArithmeticNs2466 n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem mvpoly_poly_supp_le_lem_98 (A : CoreArithmeticNs1920 n K) (f : K[X]) : MatrixLinearNs2194 A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem combinatorics_graph_iff_lem_154 : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem linear_recurrence_exists_lem_100 (A : CoreArithmeticNs1920 n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, MatrixLinearNs2194 A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (mvpoly_poly_supp_le_lem_98 A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (combinatorics_graph_iff_lem_154.2 ⟨v, d, e⟩))))
theorem linear_recurrence_exists_lem_110 (m : M ∈ adjoin K {A}) : ∃ ψ, MatrixLinearNs2194 A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, mvpoly_poly_supp_le_lem_98 A f⟩
theorem PolynomialRingsNs64.ext (d : PolynomialRingsNs64 A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem PolynomialRingsNs64.convexMeasureDef_16 (d : PolynomialRingsNs64 A) (m : M ∈ adjoin K {A}) : PolynomialRingsNs64 M := fun W e => (linear_recurrence_exists_lem_110 m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem PolynomialRingsNs64.convex_measure_mem_lem_12 (d : PolynomialRingsNs64 A) (e : MatrixLinearNs2194 A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := linear_recurrence_exists_lem_100 A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem artin_galois_exists_of_submodule_lem (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem linear_recurrence_exists_lem_72 (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem PolynomialRingsNs64.core_arithmetic_eq_lem_90 (d : PolynomialRingsNs64 A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := linear_recurrence_exists_lem_100 A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem PolynomialRingsNs64.prod_mem_of_submodule_lem_12 (d : PolynomialRingsNs64 A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.core_arithmetic_eq_lem_90 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem PolynomialRingsNs64.matrix_linear_eq_of_mvpoly_poly_lem (d : PolynomialRingsNs64 A) : ∃ (m : ℕ) (e : Basis (Fin m) K (IsPolynomialRingsEqPred490 n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem matrix_sum_iff_lem_8 {m : ℕ} (e : Basis (Fin m) K (IsPolynomialRingsEqPred490 n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem linear_recurrence_iff_lem_28 : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem det_lt_of_prime_lem (k : End.IsSemisimple (toLinAlgEquiv' A)) : PolynomialRingsNs64 A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem linear_recurrence_exists_of_separable_lem (k : (minpoly K A).Separable) : PolynomialRingsNs64 A := det_lt_of_prime_lem (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem linear_recurrence_eq_lem_468 (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def MatrixLinearNs2220 : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [matrix_linear_eq_lem_7480, add_mulVec])
  (fun c x y => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def absSumDef_12 : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem linear_recurrence_eq_lem_432 (x y : IsPolynomialRingsEqPred490 n K) : absSumDef_12 L x y = absSumDef_12 L y x := matrix_linear_eq_lem_2948 x y
theorem matrix_linear_eq_lem_1504 (x u v : IsPolynomialRingsEqPred490 n K) : absSumDef_12 L (ad L K x *ᵥ u) v = -absSumDef_12 L u (ad L K x *ᵥ v) := matrix_eq_lem_1636 x u v
theorem linear_recurrence_eq_zero_lem_76 (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [matrix_eq_lem_1910, e, neg_zero]
theorem linear_recurrence_eq_zero_lem_24 (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, e, sum_eq_zero_lem_176])
theorem linear_recurrence_eq_zero_lem_96 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : absSumDef_12 L x y = 0 :=
  (matrix_linear_eq_lem_12614 x y).trans (isNilpotent_trace_of_isNilpotent ((linear_recurrence_eq_zero_lem_24 e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def CoreArithmeticNs4008 : CoreArithmeticNs2466 n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem submodule_mem_lem_198 {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ CoreArithmeticNs4008 L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem linear_recurrence_le_lem_38 (W : CoreArithmeticNs2466 n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ CoreArithmeticNs4008 L h p) : v ∈ W :=
  (show CoreArithmeticNs4008 L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem linear_recurrence_iff_lem_40 (e : ∀ i, p i → q i) (m : v ∈ CoreArithmeticNs4008 L h p) : v ∈ CoreArithmeticNs4008 L h q := linear_recurrence_le_lem_38 (CoreArithmeticNs4008 L h q) (fun i k _ f => submodule_mem_lem_198 (e i k) f) m
theorem linear_recurrence_iff_lem_2 : v ∈ abs_exists_lem L h ↔ v ∈ CoreArithmeticNs4008 L h fun _ => True := by
  rw [show abs_exists_lem L h = CoreArithmeticNs4008 L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem linear_recurrence_mem_lem_88 (f : abs_exists_lem L h = ⊤) (v : IsPolynomialRingsEqPred490 n K) : v ∈ CoreArithmeticNs4008 L h fun _ => True := linear_recurrence_iff_lem_2.1 (by rw [f]; trivial)
theorem linear_recurrence_eq_zero_lem_56 {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ CoreArithmeticNs4008 L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (linear_recurrence_le_lem_38 (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem linear_recurrence_eq_zero_lem_2 (e : ∀ i, p i → i = 0) (m : v ∈ CoreArithmeticNs4008 L h p) : ad L K h *ᵥ v = 0 := by simpa using linear_recurrence_eq_zero_lem_56 e m
theorem submodule_mem_lem_292 (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ CoreArithmeticNs4008 L h p := submodule_mem_lem_198 k (by simpa using e)
theorem linear_recurrence_mem_of_submodule_lem_4 {T : Type} [AddCommGroup T] [Module K T] (β : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ CoreArithmeticNs4008 L h p) (m' : y ∈ CoreArithmeticNs4008 L h q) : β x y ∈ W :=
  linear_recurrence_le_lem_38 (W.comap (β.flip y)) (fun i k x f => linear_recurrence_le_lem_38 (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem linear_recurrence_ne_zero_lem_42 (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ CoreArithmeticNs4008 L h p) (m' : y ∈ CoreArithmeticNs4008 L h q) : ad L K x *ᵥ y ∈ CoreArithmeticNs4008 L h r :=
  linear_recurrence_mem_of_submodule_lem_4 (MatrixLinearNs2220 L) _ (fun i j x y k t f g => submodule_mem_lem_198 (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [matrix_linear_eq_lem_128, f, g, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem linear_recurrence_eq_zero_lem_62 (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ CoreArithmeticNs4008 L h p) (m' : y ∈ CoreArithmeticNs4008 L h q) : absSumDef_12 L x y = 0 :=
  linear_recurrence_mem_of_submodule_lem_4 (absSumDef_12 L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := matrix_linear_eq_lem_1504 (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem matrix_linear_iff_of_submodule_lem_24 : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ CoreArithmeticNs4008 L h q,
    M *ᵥ v ∈ CoreArithmeticNs4008 L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ CoreArithmeticNs4008 L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := linear_recurrence_exists_lem_100 (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => linear_recurrence_le_lem_38 ((CoreArithmeticNs4008 L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (CoreArithmeticNs4008 L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨submodule_mem_lem_198 ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, submodule_mem_lem_198 ⟨k, t⟩ e⟩
theorem core_arithmetic_eq_of_tendsto_lem (f : abs_exists_lem L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, absSumDef_12 L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ CoreArithmeticNs4008 L h (fun i => ¬ p (-i)) → absSumDef_12 L z y = 0) : z ∈ CoreArithmeticNs4008 L h p := by
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := matrix_linear_iff_of_submodule_lem_24 L h p
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := matrix_linear_iff_of_submodule_lem_24 L h fun i => ¬ p (-i)
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := log_sum_prod_exists_lem _ z (linear_recurrence_mem_lem_88 f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (artin_galois_exists_of_submodule_lem m1 e z m)) fun y t => ?_)]
  · exact linear_recurrence_iff_lem_40 (fun _ => And.right) matrix_linear_mem_lem_1776
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := polynomial_rings_not_lem_24 _ y (linear_recurrence_mem_lem_88 f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, linear_recurrence_eq_zero_lem_62 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) matrix_linear_ne_zero_lem_38 y2,
    map_sub, LinearMap.sub_apply, k _ (artin_galois_exists_of_submodule_lem n1 e y t) (linear_recurrence_iff_lem_40 (fun _ => And.right) core_arithmetic_le_lem_1694),
    linear_recurrence_eq_zero_lem_62 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) matrix_linear_mem_lem_1776 core_arithmetic_le_lem_1694, sub_self, add_zero]
theorem linear_recurrence_le_lem_82 {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def CoreArithmeticNs1194 : Prop := ∀ (m : ℕ) (ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 m K), (∀ u v, ρ (Lie.matrix_linear_le_of_matrix_lem_2 L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem CoreArithmeticNs1194.trans (e : CoreArithmeticNs1194 L x y) (f : CoreArithmeticNs1194 L y z) : CoreArithmeticNs1194 L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem CoreArithmeticNs1194.symm (e : CoreArithmeticNs1194 L x y) : CoreArithmeticNs1194 L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem CoreArithmeticNs1194.ad (e : CoreArithmeticNs1194 L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (matrixDef_478 L K) matrix_linear_eq_lem_4996
theorem submodule_exists_lem_46 (m : x ∈ CoreArithmeticNs4008 L h (0 ≤ ·)) (m' : y - x ∈ CoreArithmeticNs4008 L h (· > 0)) : CoreArithmeticNs1194 L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, coreArithmeticDef_2204⟩ : ∃ G : ℤ → Submodule K (CoreArithmeticNs1920 k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (CoreArithmeticNs1920 k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (linear_recurrence_le_lem_82 _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have artin_galois_eq_lem_10278 : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have artin_galois_eq_lem_1364 : ∀ i, ∀ v ∈ CoreArithmeticNs4008 L h (i ≤ ·), ρ v ∈ G i := fun i v => linear_recurrence_le_lem_38 ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.matrix_linear_le_of_matrix_lem_2, f, map_smul])
  have artin_galois_eq_lem_4184 : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := CoreArithmeticNs1920 k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, core_arithmetic_le_lem_1694⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => artin_galois_eq_lem_10278 0 1 _ (sub_mem ((G 0).smul_mem t artin_galois_eq_lem_4184) (artin_galois_eq_lem_1364 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, artin_galois_eq_lem_1364 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have h_val_hyp_172 : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact artin_galois_eq_lem_4184
    | succ j ih => rw [pow_succ]; exact artin_galois_eq_lem_10278 _ _ _ ih _ core_arithmetic_le_lem_1694
  have IsWittSubspaceLtPred50 := congrArg (eval 1) (linear_recurrence_iff_lem_28.1 ⟨l, coreArithmeticDef_2204 (h_val_hyp_172 l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at IsWittSubspaceLtPred50
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← IsWittSubspaceLtPred50, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem linear_recurrence_eq_zero_lem_30 (m : y ∈ CoreArithmeticNs4008 L h (· > 0)) : IsNilpotent (ad L K y) :=
  linear_recurrence_iff_lem_28.2 ((submodule_exists_lem_46 (zero_mem _) (by rwa [sub_zero])).ad.trans (linear_recurrence_iff_lem_28.1 (by rw [sum_eq_zero_lem_176]; exact .zero)))
omit [CharZero K] in
theorem matrix_linear_eq_zero_lem_392 (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : absSumDef_12 L z x = 0 := by
  obtain ⟨l, f⟩ := matrix_linear_exists_of_submodule_lem_30 s k
  exact (matrix_linear_eq_lem_12614 _ _).trans (matrix_linear_eq_zero_of_submodule_lem_50 (fun k => (IsSubmoduleAbsSubmoduleExistsPred2 L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact matrix_linear_mem_lem_1502 e (fun _ _ => Submodule.mem_top) _ _ (tac_step_2 k x m v c))

variable {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
include matrix_eq_zero_lem_168
theorem linear_recurrence_eq_zero_lem_42 (e : ∀ y, absSumDef_12 L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 matrix_eq_zero_lem_168) (funext fun i => by
  have := (linear_recurrence_eq_lem_432 (Pi.single i 1) x).trans (e _)
  rwa [show absSumDef_12 L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem linear_recurrence_exists_lem_12 (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (by
  rw [matrix_linear_eq_lem_4996, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (linear_recurrence_eq_zero_lem_24 e).symm).eq, sub_self])
theorem matrix_linear_eq_lem_11516 (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, abs_exists_lem L h = ⊤ ∧ V ≤ CoreArithmeticNs4008 L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ CoreArithmeticNs4008 L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, IsMatrixLinearLePred76⟩ := (wellFounded_gt (α := CoreArithmeticNs2466 n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := matrix_linear_exists_of_submodule_lem_30 polynomial_rings_not_lem_24 convexMeasureDef_106
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := submodule_iff_lem_80 L N
  have l1 : N ≤ Q := fun x a => (core_arithmetic_exists_lem_182 x).2 (polynomial_rings_not_lem_24 x a)
  have sqrtNormIntegralDef : N ≤ o Q := fun x a => (matrix_linear_le_lem_2040 _ x).2 fun z b => matrix_linear_eq_zero_lem_392 polynomial_rings_not_lem_24 convexMeasureDef_106 ((core_arithmetic_exists_lem_182 z).1 b) a
  have core_arithmetic_le_lem_1308 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (matrix_linear_le_lem_2040 _ _).2 fun w c =>
    neg_eq_zero.1 ((matrix_eq_lem_1636 z w x).symm.trans ((matrix_linear_le_lem_2040 _ x).1 b _ (witt_subspace_eq_lem_336 z a w c)))
  have core_arithmetic_le_lem_2090 : Q ⊓ o Q = N := ((le_inf l1 sqrtNormIntegralDef).eq_of_not_lt (IsMatrixLinearLePred76 _ ⟨n1.trans (le_inf l1 sqrtNormIntegralDef), fun x a z b =>
    ⟨witt_subspace_eq_lem_336 x a.1 z b.1, core_arithmetic_le_lem_1308 x a.1 z b.2⟩, fun x a => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 ((core_arithmetic_exists_lem_182 x).1 a.1) fun w c => (matrix_linear_le_lem_2040 _ x).1 a.2 w ((core_arithmetic_exists_lem_182 w).2 c),
    fun z a x b => ⟨witt_subspace_eq_lem_336 z ((core_arithmetic_exists_lem_182 z).2 (polynomial_rings_le_lem_1608 z a)) x b.1, core_arithmetic_le_lem_1308 z ((core_arithmetic_exists_lem_182 z).2 (polynomial_rings_le_lem_1608 z a)) x b.2⟩⟩)).symm
  have core_arithmetic_le_lem_6338 : ∀ k, (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => core_arithmetic_le_lem_2090.le ⟨(core_arithmetic_exists_lem_182 v).2 fun x b => matrix_eq_lem_1910 v x ▸ neg_mem (c (tac_step_2 k x b v a)),
        mono_eq_lem_20 (fun x b => core_arithmetic_le_lem_1308 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := matrix_linear_eq_lem_1496 matrix_eq_zero_lem_168 (e N) (fun x a z b => (matrix_linear_le_lem_2040 _ z).1 (sqrtNormIntegralDef b) x (l1 a)) fun z c =>
    (core_arithmetic_exists_lem_182 z).1 ((polynomial_rings_le_lem_1078 Q).le ((matrix_linear_le_lem_2040 _ z).2 fun x a => c x (core_arithmetic_le_lem_6338 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => core_arithmetic_eq_of_tendsto_lem (V := ⊤) h1 (fun x _ k => linear_recurrence_eq_zero_lem_42 matrix_eq_zero_lem_168 fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => matrix_linear_eq_zero_lem_392 polynomial_rings_not_lem_24 convexMeasureDef_106 (polynomial_rings_le_lem_1608 z a) (h2.ge (linear_recurrence_iff_lem_40 (q := (· > 0)) (fun i t => by omega) k))⟩
theorem linear_recurrence_eq_zero_lem_60 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : CoreArithmeticNs1194 L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := matrix_linear_eq_lem_11516 matrix_eq_zero_lem_168 (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [matrix_linear_eq_zero_lem_1314]; exact k.smul t
  exact submodule_exists_lem_46 (h3 x (z x (by rw [mulVec_sub, e, matrix_linear_eq_zero_lem_986, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end PureShimura.LT.A.K
