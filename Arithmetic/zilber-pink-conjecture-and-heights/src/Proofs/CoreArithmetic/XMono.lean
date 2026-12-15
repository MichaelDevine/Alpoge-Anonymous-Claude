import Proofs.MatrixLinear.MatrixLinearNs1454ConvexMeasureNs860

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
variable {A : Type} [NormedCommRing A] {κ κ' h_step_hyp_61990 : Type} {r s : ℝ}
theorem mono {M : Matrix κ' κ A} (h : MatrixLinearNs1586 r M) (e : r ≤ s) : MatrixLinearNs1586 s M := fun i j => (h i j).trans e
theorem mvpoly_poly_eq_lem_20 (h : 0 ≤ r) : MatrixLinearNs1586 r (0 : Matrix κ' κ A) := fun i j => by simpa using h
theorem mvpoly_poly_eq_lem_14 {M : Matrix κ' κ A} (h : MatrixLinearNs1586 r M) : MatrixLinearNs1586 r (-M) := fun i j => by simpa using h i j
theorem map {B : Type} [NormedCommRing B] {M : Matrix κ' κ A} (f : A → B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : MatrixLinearNs1586 r M) :
    MatrixLinearNs1586 r (M.map f) := fun i j => (hf _).trans (h i j)
theorem smul {M : Matrix κ' κ A} {a : A} (ha : ‖a‖ ≤ s) (h : MatrixLinearNs1586 r M) : MatrixLinearNs1586 (s * r) (a • M) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul ha (h i j) (norm_nonneg _) ((norm_nonneg _).trans ha))
theorem mvpoly_poly_eq_lem [NormOneClass A] [DecidableEq κ] : MatrixLinearNs1586 1 (1 : Matrix κ κ A) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem det_deriv_eq_zero_lem {M : Matrix κ' κ A} (h : ∀ ε : ℝ, 0 < ε → MatrixLinearNs1586 ε M) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by simpa using h ε e i j)
theorem core_arithmetic_prop_of_matrix_tendsto_lem {M : ℕ → Matrix κ' κ A} {L : Matrix κ' κ A} {b : ℕ → ℝ} (h : Tendsto M atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 r))
    (e : ∀ᶠ n in atTop, MatrixLinearNs1586 (b n) (M n)) : MatrixLinearNs1586 r L := fun i j =>
  le_of_tendsto_of_tendsto ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).norm) hb (e.mono fun _ x => x i j)
theorem convexMeasureDef_2 [CompleteSpace A] (M : ℕ → Matrix κ' κ A) {C q : ℝ} (hq : q < 1) (h : ∀ n, MatrixLinearNs1586 (C * q ^ n) (M (n + 1) - M n)) :
    ∃ L, Tendsto M atTop (𝓝 L) := by
  have : ∀ i j, ∃ l, Tendsto (fun n => M n i j) atTop (𝓝 l) := fun i j =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq fun n => by
      rw [dist_comm, dist_eq_norm]; exact h n i j)
  choose L hL using this
  exact ⟨L, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hL i j⟩
theorem matrix_le_lem_44 {M : ℕ → Matrix κ' κ A} {L : Matrix κ' κ A} (f : A →+* A) (hf : ∀ x, ‖f x‖ = ‖x‖) (h : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun n => (M n).map f) atTop (𝓝 (L.map f)) := by
  have c : Continuous f := (AddMonoidHomClass.isometry_of_norm f hf).continuous
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (c.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j)
theorem polynomial_rings_eq_lem_2166 {C q : ℝ} (h0 : 0 ≤ q) (hq : q < 1) : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).const_mul C
variable [IsUltrametricDist A]
theorem add {M N : Matrix κ' κ A} (h : MatrixLinearNs1586 r M) (e : MatrixLinearNs1586 r N) : MatrixLinearNs1586 r (M + N) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (e i j))
theorem core_arithmetic_prop_lem_12 {M N : Matrix κ' κ A} (h : MatrixLinearNs1586 r M) (e : MatrixLinearNs1586 r N) : MatrixLinearNs1586 r (M - N) := by
  rw [sub_eq_add_neg]; exact add h (mvpoly_poly_eq_lem_14 e)
theorem IsInfPlaceFinPlaceEqPred {ι : Type} (t : Finset ι) (f : ι → A) (h0 : 0 ≤ r) (h : ∀ i ∈ t, ‖f i‖ ≤ r) : ‖∑ i ∈ t, f i‖ ≤ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem core_arithmetic_prop_lem_8 {ι : Type} (t : Finset ι) (f : ι → Matrix κ' κ A) (h0 : 0 ≤ r) (h : ∀ i ∈ t, MatrixLinearNs1586 r (f i)) : MatrixLinearNs1586 r (∑ i ∈ t, f i) :=
  fun i j => by rw [Matrix.sum_apply]; exact IsInfPlaceFinPlaceEqPred t _ h0 fun k hk => h k hk i j
theorem mul [Fintype κ'] {M : Matrix h_step_hyp_61990 κ' A} {N : Matrix κ' κ A} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : MatrixLinearNs1586 r M) (e : MatrixLinearNs1586 s N) :
    MatrixLinearNs1586 (r * s) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsInfPlaceFinPlaceEqPred _ _ (mul_nonneg hr hs) fun k _ => (norm_mul_le _ _).trans (mul_le_mul (h i k) (e k j) (norm_nonneg _) hr)
theorem matrix_le_lem_22 [Fintype κ'] {M : Matrix h_step_hyp_61990 κ' A} {N : Matrix κ' κ A} (hs : 0 ≤ s) (h : MatrixLinearNs1586 1 M) (e : MatrixLinearNs1586 s N) : MatrixLinearNs1586 s (M * N) := by
  simpa using mul zero_le_one hs h e
theorem matrix_le_lem_126 [Fintype κ'] {M : Matrix h_step_hyp_61990 κ' A} {N : Matrix κ' κ A} (hr : 0 ≤ r) (h : MatrixLinearNs1586 r M) (e : MatrixLinearNs1586 1 N) : MatrixLinearNs1586 r (M * N) := by
  simpa using mul hr zero_le_one h e
theorem sum_ne_zero_of_abs_lem [NormOneClass A] [DecidableEq κ] {M : Matrix κ κ A} (hr : r ≤ 1) (h : MatrixLinearNs1586 r (M - 1)) : MatrixLinearNs1586 1 M := by
  simpa using add (mono h hr) mvpoly_poly_eq_lem
end PureShimura.MatrixLinearNs1454.X
