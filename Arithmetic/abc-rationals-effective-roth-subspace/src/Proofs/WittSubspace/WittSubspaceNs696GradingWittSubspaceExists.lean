import Proofs.WittSubspace.WittSubspaceNs696WittMatrix12
import Proofs.WittSubspace.WittSubspaceNs404Matrix228
import Foundations.WittJets.WittJetPolynomialsPolyPolynomialRings952
import Foundations.WittJets.WittJetPolynomialsZmodZmod172
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs594SumExistsPred74
section

namespace ExplicitBounds.WittSubspaceNs696
open MvPolynomial WittJetPolynomials WittJetPolynomials.WittSubspacePolyNs in
private theorem witt_subspace_exists_of_witt_matrix_lem {n q c m l : ℕ} (h : CombinatoricsGraphNs594.IsSumExistsPred74 n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, IsValidWittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, PolynomialRingsNs1090 (wittSubspaceDef_654 p i) (l * T) (WittJetPolynomials.ev k (arithmeticAction (B' b) (WittJetPolynomials.threeSiteGhzOrWittVar p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 (A := WittJetPolynomials.CombinatoricsGraphNs4 n m) (C := Option (Fin q) × IsMvpolyPolyIdealExistsPred180 p n m l c T)
    (k := k) (fun a => a.wt (wittSubspaceDef_598 p)) (fun cc => core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc.2) hx0 hx1
    (by rw [sum_eq_lem_2632]; simpa [mass_2] using hx)
    (fun cc a' => matrixDef p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => witt_subspace_le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrixDef p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem u, ⟨witt_subspace_ne_zero_lem_88 hu0, supp_abs_le_lem u, ?_, fun b i => witt_subspace_prop_lem_944 (hsome b) i,
    fun b e i0 i => mvpoly_poly_prop_of_witt_lem_6 (B' b) e i0 i (core_arithmetic_prop_of_prime_zmod_lem_10 (hsome b) i),
    fun b e i0 => mvpoly_poly_sum_prop_lem_2 (hsome b) e i0⟩, fun b i => core_arithmetic_prop_of_prime_zmod_lem_10 (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_lem u) hd
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, a.wt (wittSubspaceDef_654 p i) ≤ (l + c) * T := fun i => by
    have := witt_subspace_prop_lem_944 hnone i (IsCoreArithmeticEqPred10 a) (by rwa [core_arithmetic_eq_lem_248, witt_subspace_eq_lem_1172])
    rwa [supp_exists_lem_42] at this
  rw [supp_exists_lem_42, sum_eq_lem_1808]
  calc ∑ i, a.wt (wittSubspaceDef_654 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => mvpoly_poly_ideal_exists_lem_42 i
    _ = n * ((l + c) * T) := by simp

end ExplicitBounds.WittSubspaceNs696

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem poly_weighted_homog_prop_of_mvpoly_lem {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem witt_subspace_eq_of_mvpoly_poly_lem_80 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := poly_weighted_homog_prop_of_mvpoly_lem hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem supp_subset_of_mvpoly_poly_lem_2 (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def mvpolyPolyDef_584 (w : σ → ℤ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem weighted_homog_iff_of_mvpoly_poly_lem_4 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvpolyPolyDef_584 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def wittSubspaceDef_860 (p : ℕ) {ι : Type} {dep : ι → ℕ} : ConvexMeasureNs106 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def wittMatrixDef_22 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : ConvexMeasureNs106 dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem witt_subspace_eq_of_witt_matrix_lem_18 (m N : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixDef_12 p K m N MatrixLinearNs730 = WittJetPolynomials.arithmeticAction MatrixLinearNs730 (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixDef_12, WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Matrix.map_apply, WittJetPolynomials.IsAbelianHeightsLePred24, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_prop_lem_284 (m N : ℕ) (l : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_584 K (wittSubspaceDef_860 p (dep := fun _ : Fin N => m + 1))) 1 m (threeSiteGhzOrWittVar p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), weighted_homog_iff_of_mvpoly_poly_lem_4, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem weighted_homog_coeff_prop_of_witt_matrix_lem (m N : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) :
    ((wittMatrixDef_12 p K m N MatrixLinearNs730 v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittSubspaceDef_860 p) (wittSubspaceDef_860 p v) := by
  have h := WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction (Φ := mvpolyPolyDef_584 K (wittSubspaceDef_860 p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) MatrixLinearNs730
    (fun l => witt_subspace_prop_lem_284 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [weighted_homog_iff_of_mvpoly_poly_lem_4, one_mul] at h
  rw [witt_subspace_eq_of_witt_matrix_lem_18]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_prop_lem_586 (m N : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_584 K (wittMatrixDef_22 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), weighted_homog_iff_of_mvpoly_poly_lem_4, zero_mul]
  have h := isWeightedHomogeneous_X K (wittMatrixDef_22 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [wittMatrixDef_22] using h

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_prop_lem_790 (m N : ℕ) (i : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_584 K (wittMatrixDef_22 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), weighted_homog_iff_of_mvpoly_poly_lem_4, one_mul]
  have h := isWeightedHomogeneous_X K (wittMatrixDef_22 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [wittMatrixDef_22, Fin.succ_ne_zero] using h

private theorem weighted_homog_coeff_prop_lem (m N : ℕ) (e : Fin N → ℕ) (v : ConvexMeasureNs106 fun _ : Fin N =>
    m + 1) :
    ((submoduleDef_178 p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittMatrixDef_22 p) (wittSubspaceDef_860 p v) := by
  have h := ((witt_subspace_prop_lem_586 (K := K) (p := p) m N).pow (e v.1.1)).mul (witt_subspace_prop_lem_790 m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [weighted_homog_iff_of_mvpoly_poly_lem_4, mul_zero, zero_add, one_mul] at h
  exact h

private theorem witt_subspace_eq_of_witt_matrix_lem_36 (m N : ℕ) (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : CoreArithmeticNs16 K fun _ : Fin N => m + 1) :
    ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (weightedHomogeneousComponent (wittSubspaceDef_860 p) n R) =
      weightedHomogeneousComponent (wittSubspaceDef_860 p) n (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) R) :=
  witt_subspace_eq_of_mvpoly_poly_lem_80 (weighted_homog_coeff_prop_of_witt_matrix_lem m N MatrixLinearNs730) n R

private theorem witt_subspace_eq_lem_1838 (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : CoreArithmeticNs16 K fun _ : Fin N => m
    + 1) :
    ev K _ (submoduleDef_178 p K m N e) (weightedHomogeneousComponent (wittSubspaceDef_860 p) n R) =
      weightedHomogeneousComponent (wittMatrixDef_22 p) n (ev K _ (submoduleDef_178 p K m N e) R) :=
  witt_subspace_eq_of_mvpoly_poly_lem_80 (weighted_homog_coeff_prop_lem m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem witt_subspace_eq_of_witt_matrix_lem_26 {S : Type} [CommRing S] [Algebra K S] (φ : (CoreArithmeticNs16 K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1) :
    φ (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) Q) =
      WittJetPolynomials.ev K (WittJetPolynomials.arithmeticAction MatrixLinearNs730 z) (rename (fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [witt_eq_lem_238, WittSubspaceNs404.mvpoly_poly_eq_of_prime_lem_14]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  rw [witt_subspace_eq_of_witt_matrix_lem_18]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* S)
    (WittJetPolynomials.arithmeticAction MatrixLinearNs730 (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) l)) = _
  rw [WittJetPolynomials.matrix_linear_eq_lem_50 φ MatrixLinearNs730 (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) l]
  refine WittJetPolynomials.witt_eq_of_matrix_lem MatrixLinearNs730 (fun i => WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem poly_sum_dvd_of_witt_mvpoly_lem [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (WittJetPolynomials.V N) K}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      WittJetPolynomials.ev K (WittJetPolynomials.arithmeticAction (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, matrix_linear_eq_of_mvpoly_poly_lem_444, hunit, hdvd⟩ := WittJetPolynomials.polynomial_rings_exists_of_ideal_prime_lem_4 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact matrix_linear_eq_of_mvpoly_poly_lem_444 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have h_cont_hyp_88 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_step_hyp_44304 : ∀ a, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (W a) := fun a j _ => by rw [h_cont_hyp_88, zero_mul]; exact matrix_linear_eq_of_mvpoly_poly_lem_444 _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := WittJetPolynomials.WittSubspaceNs974.sum_eq_lem_20 (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (h_step_hyp_44304 u)
    (by rw [h_cont_hyp_88, hu]) (fun i => h_step_hyp_44304 _) (fun i => hunit _ (hy i)) (fun _ => WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20) hM
  have matrix_linear_exists_lem_288 : (fun i => W (WittJetPolynomials.arithmeticAction (B' b) (fun i => u ^ e i * y i) i)) =
      WittJetPolynomials.arithmeticAction (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, WittJetPolynomials.matrix_linear_eq_lem_50]
    congr 2
    funext i
    simp
  rw [← matrix_linear_exists_lem_288, ← WittJetPolynomials.witt_eq_lem_238 φ] at key
  exact key

variable (m N) in
private def wittSubspaceDef_428 : ConvexMeasureNs106 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def polyDef_130 : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = wittSubspaceDef_428 m N then Polynomial.X else Polynomial.C (X v)

private theorem mvpoly_poly_abs_dvd_lem_2 (Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) : (polyDef_130 K m N Q).eval (X (wittSubspaceDef_428 m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [polyDef_130]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, polyDef_130, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem witt_subspace_le_of_poly_supp_lem_2 {Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ polyDef_130 K m N Q)
    {a : CombinatoricsGraphNs4 fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (wittSubspaceDef_428 m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (wittSubspaceDef_428 m N) ^ M * R.eval (X (wittSubspaceDef_428 m N)) := by
    rw [← mvpoly_poly_abs_dvd_lem_2 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (wittSubspaceDef_428 m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev WittSubspaceStruct84 : Type := FractionRing (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def polyDef_138 : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (WittSubspaceStruct84 K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) (WittSubspaceStruct84 K m
      N))).comp
    (polyDef_130 K m N)

private theorem witt_subspace_eq_lem_1246 (Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) :
    polyDef_138 K m N Q = (polyDef_130 K m N Q).map (algebraMap _ (WittSubspaceStruct84 K m N)) := rfl

private theorem witt_subspace_le_of_poly_supp_lem_4 {Q : CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ polyDef_138 K m N Q) {a : CombinatoricsGraphNs4 fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (wittSubspaceDef_428 m N) := by
  refine witt_subspace_le_of_poly_supp_lem_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (WittSubspaceStruct84 K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem poly_ne_zero_lem_4 : polyDef_138 K m N (X (wittSubspaceDef_428 m N)) = Polynomial.X := by
  rw [witt_subspace_eq_lem_1246, polyDef_130, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem witt_subspace_ne_zero_lem_116 {v : ConvexMeasureNs106 fun _ : Fin (N + 1) => m + 1} (core_arithmetic_eq_lem_15176 : v ≠ wittSubspaceDef_428 m N) :
    (polyDef_138 K m N (X v)).eval 0 ≠ 0 := by
  rw [witt_subspace_eq_lem_1246, polyDef_130, aeval_X, ite_eq_right core_arithmetic_eq_lem_15176, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem witt_coeff_eq_lem_12 {S : Type} [CommRing S] (φ : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (threeSiteGhzOrWittVar p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem sum_le_of_witt_matrix_lem [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : CombinatoricsGraphNs4 fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (submoduleDef_178 p K m N e) (ev K _ (wittMatrixDef_12 p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (wittSubspaceDef_428 m N) := by
  refine witt_subspace_le_of_poly_supp_lem_4 ?_ ha
  have h1 := witt_subspace_eq_of_witt_matrix_lem_26 ((polyDef_138 K m N).comp (ev K _ (submoduleDef_178 p K m N e)))
    (fun i => WittVector.map (polyDef_138 K m N : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →+* (WittSubspaceStruct84 K m
        N)[X]) (submoduleDef_178 p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, ideal_eq_lem_354]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (polyDef_138 K m N : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →+* (WittSubspaceStruct84 K
      m N)[X]) (submoduleDef_178 p K m N e i)) =
      fun i => WittVector.map (polyDef_138 K m N : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →+* (WittSubspaceStruct84 K m
          N)[X]) (threeSiteGhzOrWittVar p _ K 0) ^ e i *
        WittVector.map (polyDef_138 K m N : (CoreArithmeticNs16 K fun _ : Fin (N + 1) => m + 1) →+* (WittSubspaceStruct84 K m N)[X]) (threeSiteGhzOrWittVar
            p _ K i.succ) := by
    funext i
    simp only [submoduleDef_178, map_mul, map_pow]
  rw [h1, h2]
  refine poly_sum_dvd_of_witt_mvpoly_lem hP b he ?_ fun i => ?_
  · rw [witt_coeff_eq_lem_12]; exact poly_ne_zero_lem_4
  · rw [witt_coeff_eq_lem_12]
    exact witt_subspace_ne_zero_lem_116 fun h => Fin.succ_ne_zero i (congrArg (fun w : ConvexMeasureNs106 (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_eq_lem_3338 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    Finsupp.weight (wittSubspaceDef_860 p) a = (WittSubspaceNs404.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, wittSubspaceDef_860, WittSubspaceNs404.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem witt_subspace_eq_lem_2626 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    deg_ne_lem p 1 a = (Finsupp.weight (wittSubspaceDef_860 p) a : ℝ) / (p : ℝ) ^ m := by
  rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, witt_subspace_eq_lem_3338, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_eq_lem_932 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain fun v => v.1) = WittSubspaceNs404.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [WittSubspaceNs404.wt, Finsupp.weight_apply, WittJetPolynomials.sumDef_514]

private theorem supp_mem_lem_18 {K : Type} [Field K] {R : CoreArithmeticNs16 K fun _ : Fin N => m + 1}
    {a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : ConvexMeasureNs106 (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem witt_subspace_eq_lem_3264 : IsWittMatrixPrimeExistsPred8 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T MatrixLinearNs730 _ hr hb hc' hm hT
  have hA := CombinatoricsGraphNs594.combinatorics_graph_prop_lem_1168 N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := witt_subspace_exists_of_witt_matrix_lem hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K MatrixLinearNs730
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (wittSubspaceDef_860 p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (wittSubspaceDef_860 p) n₀ Q, deg_ne_lem p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (wittSubspaceDef_860 p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine supp_iff_lem_32.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [witt_subspace_eq_lem_2626, witt_subspace_eq_lem_2626, ha.2]
  · have h := hP.deg _ (supp_mem_lem_18 ha₀)
    rw [witt_subspace_eq_lem_932] at h
    rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, div_le_iff₀ hq]
    calc (WittSubspaceNs404.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [witt_subspace_eq_of_witt_matrix_lem_36]
    refine supp_iff_lem_72.2 fun a ha => ?_
    have hmem := supp_mem_lem_18 (supp_subset_of_mvpoly_poly_lem_2 _ _ _ ha)
    rw [witt_subspace_eq_of_witt_matrix_lem_26 (rename fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => v.1) (WittJetPolynomials.threeSiteGhzOrWittVar p K)
      (fun i j hj => by simp only [WittJetPolynomials.threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact rename_X _ _) (MatrixLinearNs730
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [WittSubspaceNs404.witt_subspace_eq_lem_2946, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he matrix_linear_eq_lem_4016
    rw [witt_subspace_eq_of_witt_matrix_lem_36, witt_subspace_eq_lem_1838, IsSubmoduleAbsLePred8, mem_restrictSupport_iff]
    intro a ha
    have ha' := supp_subset_of_mvpoly_poly_lem_2 _ _ _ ha
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero matrix_linear_eq_zero_lem_1390) ((matrix_linear_eq_lem_4016 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (sum_le_of_witt_matrix_lem hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (wittSubspaceDef_428 m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ExplicitBounds.WittSubspaceNs696
