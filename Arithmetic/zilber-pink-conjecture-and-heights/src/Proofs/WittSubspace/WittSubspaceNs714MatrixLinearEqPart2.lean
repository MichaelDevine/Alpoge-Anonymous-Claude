module

public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev matrix_linear_eq_lem_120 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) : K :=
  WittSubspaceNs1048.ev K dep ξ (monomial I 1)

def polynomial_rings_eq_lem_1228 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) : (WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V) →ₗ[K] V :=
  Finsupp.lsum K fun I => matrix_linear_eq_lem_120 ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem prime_eq_lem_82 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V) :
    polynomial_rings_eq_lem_1228 ξ x = x.sum fun I v => matrix_linear_eq_lem_120 ξ I • v := rfl

omit [Fact p.Prime] in
theorem prime_sum_ne_zero_lem (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (v : V) :
    polynomial_rings_eq_lem_1228 ξ (Finsupp.single I v) = matrix_linear_eq_lem_120 ξ I • v := by
  rw [prime_eq_lem_82, Finsupp.sum_single_index]
  exact smul_zero _

omit [Fact p.Prime] in
theorem sum_mem_lem_214 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (s : Finset (WittSubspaceNs1048.CombinatoricsGraphNs4 dep))
    (f : WittSubspaceNs1048.CombinatoricsGraphNs4 dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    polynomial_rings_eq_lem_1228 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, matrix_linear_eq_lem_120 ξ I • f I := by
  rw [prime_eq_lem_82, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1114 (φ : V →ₗ[K] V') (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K)
    (x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V) :
    φ (polynomial_rings_eq_lem_1228 ξ x) = polynomial_rings_eq_lem_1228 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [prime_eq_lem_82, prime_eq_lem_82, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem_12 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V'}
    (h : ∀ I, φ (x I) ∈ N) (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) : φ (polynomial_rings_eq_lem_1228 ξ x) ∈ N := by
  rw [prime_eq_lem_82, map_finsuppSum]
  exact Submodule.sum_mem _ fun I _ => by simp only [map_smul]; exact N.smul_mem _ (h I)

theorem witt_subspace_eq_lem_790 (x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V) :
    polynomial_rings_eq_lem_1228 (0 : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) x = x 0 := by
  classical
  rw [prime_eq_lem_82, Finsupp.sum_eq_single 0] <;>
    simp +contextual [matrix_linear_eq_lem_120, WittSubspaceNs1048.polynomial_rings_iff_lem_318, constantCoeff_monomial]

def matrix_linear_le_lem_2338 (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep) (v : V) : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h =>
    mem_support_iff.2 (left_ne_zero_of_smul h)

theorem prime_coeff_eq_lem (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep) (v : V) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    matrix_linear_le_lem_2338 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
private theorem coeff_eq_lem_284 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (c : K) :
    WittSubspaceNs1048.ev K dep ξ (monomial I c) = c * matrix_linear_eq_lem_120 ξ I := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul]

omit [Fact p.Prime] in
theorem prime_coeff_eq_lem_6 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep) (v : V) :
    polynomial_rings_eq_lem_1228 ξ (matrix_linear_le_lem_2338 Q v) = WittSubspaceNs1048.ev K dep ξ Q • v := by
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  rw [matrix_linear_le_lem_2338, sum_mem_lem_214]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_eq_lem_284, smul_smul, mul_comm]

def shift (p : ℕ) [Fact p.Prime] (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep)
    (v : V) : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V :=
  Finsupp.onFinset (WittSubspaceNs1048.core_arithmetic_eq_of_prime_lem_4 p dep K Q).support
    (fun J => matrix_linear_le_lem_2338 (monomial a 1 * WittSubspaceNs1048.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [prime_coeff_eq_lem, WittSubspaceNs1048.coeff_eq_lem_280, h0])

theorem coeff_eq_lem_938 (a J I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittSubspaceNs1048.D p K J Q).coeff I • v := rfl

theorem witt_subspace_eq_lem_1656 (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep)
    (Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep) (v : V) :
    polynomial_rings_eq_lem_1228 ξ (polynomial_rings_eq_lem_1228 ε (shift p a Q v)) = (matrix_linear_eq_lem_120 ξ a * WittSubspaceNs1048.ev K dep (ξ + ε) Q) • v := by
  rw [shift, sum_mem_lem_214, map_sum, WittSubspaceNs1048.deriv_sum_eq_of_mvpoly_poly_lem_4 ξ ε Q subset_rfl, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, prime_coeff_eq_lem_6, map_mul, smul_smul]
  simp only [matrix_linear_eq_lem_120]
  ring_nf

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1726 [DecidableEq ι] (a b : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    WittSubspaceNs1048.absDef_436 p (a + b) = WittSubspaceNs1048.absDef_436 p a + WittSubspaceNs1048.absDef_436 p b := by
  funext l
  exact map_add _ a b

theorem witt_subspace_eq_lem_784 [DecidableEq ι] {a b J I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} {v : V}
    (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittSubspaceNs1048.absDef_436 p a + WittSubspaceNs1048.absDef_436 p b =
      WittSubspaceNs1048.absDef_436 p I + WittSubspaceNs1048.absDef_436 p J := by
  rw [coeff_eq_lem_938] at h
  obtain ⟨a', ha', c, hc, rfl⟩ :=
    Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 (left_ne_zero_of_smul h)))
  obtain ⟨b', hb', hb⟩ := WittSubspaceNs1048.supp_exists_lem_6 hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hb')] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), hb, witt_subspace_eq_lem_1726, add_assoc]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem mvpoly_poly_eq_zero_lem_80 {Q : WittSubspaceNs1048.CoreArithmeticNs16 K dep}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K, WittSubspaceNs1048.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← h fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0,
    WittSubspaceNs1048.ev]
  show eval x Q = eval _ Q
  congr 2
  funext v
  simp [v.2]
  rfl

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_10 (φ : V →ₗ[K] V') {x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K, φ (polynomial_rings_eq_lem_1228 ξ x) = 0) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    φ (x I) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ => ?_
  by_cases hI : I ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
  have hP := mvpoly_poly_eq_zero_lem_80 (p := p) (Q := ∑ L ∈ x.support, monomial L (ℓ (φ (x L)))) fun ξ => by
    have := congrArg ℓ (h ξ)
    rw [prime_eq_lem_82, map_finsuppSum, map_finsuppSum, map_zero, Finsupp.sum] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun L _ => by
      rw [coeff_eq_lem_284, map_smul, map_smul, smul_eq_mul, mul_comm]
  simpa [coeff_sum, coeff_monomial, hI] using congrArg (fun P => P.coeff I) hP

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V'}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K, φ (polynomial_rings_eq_lem_1228 ξ x) ∈ N) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1
    (witt_subspace_eq_zero_lem_10 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I)

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2560 {x y : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ V}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p ι K, polynomial_rings_eq_lem_1228 ξ x = polynomial_rings_eq_lem_1228 ξ y) : x = y := by
  ext I
  have := witt_subspace_eq_zero_lem_10 (p := p) (LinearMap.id : V →ₗ[K] V) (x := x - y)
    (fun ξ => by rw [LinearMap.id_apply, map_sub, h, sub_self]) I
  rwa [LinearMap.id_apply, Finsupp.sub_apply, sub_eq_zero] at this

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
