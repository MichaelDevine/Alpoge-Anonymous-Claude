import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012.MatrixLinearNs1968
open ArtinGaloisNs1868.V
open scoped Classical Pointwise

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {x : CoreArithmeticNs226 K L} {u : L}
  {R : Subring K} {O : Subring L}

variable (x u) in
def D (z : L) : L := convexMeasureDef_242 x z / u

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_eventually_lem_20 (a : K) : x.ev (algebraMap K L a) = a := x.mvpoly_poly_eq_lem_994 (by simp)

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem matrix_linear_eq_zero_lem_272 (a : K) : D x u (algebraMap K L a) = 0 := by simp [D, convexMeasureDef_242, artin_galois_eventually_lem_20]

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem matrix_linear_eq_zero_lem_564 : D x u 1 = 0 := by simpa using matrix_linear_eq_zero_lem_272 (x := x) (u := u) (1 : K)

theorem matrix_linear_le_lem_1808 {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) : D x u (y + z) = D x u y + D x u z := by
  simp only [D, convexMeasureDef_242, x.matrix_linear_eq_lem_3936 hy hz, map_add]; ring

theorem sum_mem_lem_210 {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) :
    D x u (y * z) = y * D x u z + algebraMap K L (x.ev z) * D x u y := by
  simp only [D, convexMeasureDef_242, x.matrix_linear_prop_lem_644 hy hz, map_mul]; ring

theorem matrix_linear_eq_lem_13382 {y : L} (hy : x.1 y ≤ 1) : D x u (-y) = -D x u y := by
  have := matrix_linear_le_lem_1808 (u := u) hy ((x.1.map_neg y).trans_le hy)
  have z := matrix_linear_eq_zero_lem_272 (x := x) (u := u) (0 : K)
  rw [map_zero] at z
  rw [add_neg_cancel, z] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem matrix_linear_mem_lem_170 (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) {G : Set L} (hG : gen R G ≤ O) {C : Subring L}
    (hC : gen R G ≤ C) (h : ∀ z ∈ G, D x u z ∈ C) {z : L} (hz : z ∈ gen R G) : D x u z ∈ C := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, rfl⟩ | hy
    · rw [matrix_linear_eq_zero_lem_272]; exact C.zero_mem
    · exact h y hy
  | zero => have z := matrix_linear_eq_zero_lem_272 (x := x) (u := u) (0 : K); rw [map_zero] at z; rw [z]; exact C.zero_mem
  | one => rw [matrix_linear_eq_zero_lem_564]; exact C.zero_mem
  | add y z hy hz a b => rw [matrix_linear_le_lem_1808 (hO y (hG hy)).1 (hO z (hG hz)).1]; exact C.add_mem a b
  | neg y hy a => rw [matrix_linear_eq_lem_13382 (hO y (hG hy)).1]; exact C.neg_mem a
  | mul y z hy hz a b =>
    rw [sum_mem_lem_210 (hO y (hG hy)).1 (hO z (hG hz)).1]
    exact C.add_mem (C.mul_mem (hC hy) b) (C.mul_mem (hC (core_arithmetic_iff_lem_466 (hO z (hG hz)).2)) a)

theorem finrank_exists_of_submodule_lem_16 (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) : ∃ T : Finset L, 1 ∈ T ∧ s ⊆ T ∧ (∀ z ∈ T, z ∈ O) ∧
      ∀ z ∈ T, D x u z ∈ gen R (T : Set L) := by
  choose! σ h1 h2 h3 h4 using h
  obtain ⟨S, hS⟩ : ∃ S : Finset L, S = insert 1 (G ∪ s) := ⟨_, rfl⟩
  have h_mem_hyp_3486 : ∀ z ∈ S, z ∈ O := fun z hz => by
    rw [hS, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hz | hz
    exacts [O.one_mem, hG (witt_subspace_mem_lem_370 hz), hs z hz]
  obtain ⟨T, hT⟩ : ∃ T : Finset L, T = S ∪ S.image fun z => (σ (D x u z))⁻¹ := ⟨_, rfl⟩
  have ST : S ⊆ T := hT ▸ Finset.subset_union_left
  have IsMvpolyPolySubmoduleIffPred6 : G ⊆ S := fun z hz => by simp [hS, hz]
  have le : gen R (G : Set L) ≤ gen R (T : Set L) := matrix_linear_eq_lem_1564 le_rfl fun z hz => ST (IsMvpolyPolySubmoduleIffPred6 hz)
  have inv : ∀ z ∈ S, (σ (D x u z))⁻¹ ∈ T := fun z hz =>
    hT ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have a : ∀ z ∈ S, D x u z ∈ gen R (T : Set L) := fun z hz => by
    have m := hD z (h_mem_hyp_3486 z hz)
    have := Subring.mul_mem _ (witt_subspace_mem_lem_370 (R := R) (inv z hz)) (le (h4 _ m))
    rwa [inv_mul_cancel_left₀ (h2 _ m)] at this
  refine ⟨T, ST (by simp [hS]), fun z hz => ST (by simp [hS, hz]), fun z hz => ?_, fun z hz => ?_⟩ <;>
    rcases Finset.mem_union.1 (hT ▸ hz) with hz' | hz'
  · exact h_mem_hyp_3486 z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    exact h3 _ (hD y (h_mem_hyp_3486 y hy))
  · exact a z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    have m := hD y (h_mem_hyp_3486 y hy)
    have e := sum_mem_lem_210 (u := u) (hO _ (hG (h1 _ m))).1 (hO _ (h3 _ m)).1
    rw [mul_inv_cancel₀ (h2 _ m), matrix_linear_eq_zero_lem_564] at e
    have e' := eq_neg_of_add_eq_zero_left e.symm
    rw [← eq_inv_mul_iff_mul_eq₀ (h2 _ m)] at e'
    rw [e']
    exact Subring.mul_mem _ (witt_subspace_mem_lem_370 hz) (Subring.neg_mem _ (Subring.mul_mem _ (core_arithmetic_iff_lem_466 (hO _ (h3 _ m)).2)
      (matrix_linear_mem_lem_170 hO hG le (fun z hz => a z (IsMvpolyPolySubmoduleIffPred6 hz)) (h1 _ m))))

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem matrix_linear_le_lem_1692 {M : Submodule R L} (h : 1 ∈ M) : Monotone fun n : ℕ => M ^ n :=
  monotone_nat_of_le_succ fun n z hz => by
    rw [pow_succ, ← mul_one z]; exact Submodule.mul_mem_mul hz h

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem submodule_exists_lem_12 {M : Submodule R L} {a : K} (ha : a ∈ R) {z : L} (hz : z ∈ M) : algebraMap K L a * z ∈ M := by
  rw [← Algebra.smul_def]; exact M.smul_mem ⟨a, ha⟩ hz

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem fin_place_eq_of_prime_spectrum_lem {T : Set L} {M : Submodule R L} (h : 1 ∈ M) (hT : T ⊆ M) {z : L} (hz : z ∈ gen R T) :
    ∃ n : ℕ, z ∈ M ^ n := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · simpa using submodule_exists_lem_12 ha h
    · exact hT hy
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | one => exact ⟨1, by rwa [pow_one]⟩
  | add y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, Submodule.add_mem _ (matrix_linear_le_lem_1692 h (by omega) a) (matrix_linear_le_lem_1692 h (by omega) b)⟩
  | neg y _ a => exact a.imp fun _ a => Submodule.neg_mem _ a
  | mul y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, pow_add M n m ▸ Submodule.mul_mem_mul a b⟩

theorem combinatorics_graph_eq_lem_1180 (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (T : Finset L) (h1 : 1 ∈ T)
    (hT : ∀ z ∈ T, z ∈ O) (hD : ∀ z ∈ T, D x u z ∈ gen R (T : Set L)) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑T ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ SchemesCurvesNs554 u (fun i => x.ev (w i)) q w := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule R L, M = Submodule.span R (T : Set L) := ⟨_, rfl⟩
  have TM : (T : Set L) ⊆ M := hM ▸ Submodule.subset_span
  have m1 : 1 ∈ M := TM h1
  choose! N hN using fun z hz => fin_place_eq_of_prime_spectrum_lem m1 TM (hD z hz)
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ z ∈ T, D x u z ∈ M ^ (e + 1) :=
    ⟨T.sup N, fun z hz => matrix_linear_le_lem_1692 m1 ((Finset.le_sup hz).trans (Nat.le_succ _)) (hN z hz)⟩
  have key : ∀ n : ℕ, ∀ z ∈ (T : Set L) ^ n, z ∈ O ∧ D x u z ∈ M ^ (n + (e + 1)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, Set.mem_one] at hz
      rw [hz, matrix_linear_eq_zero_lem_564]
      exact ⟨O.one_mem, Submodule.zero_mem _⟩
    | succ n ih =>
      intro z hz
      rw [pow_succ'] at hz
      obtain ⟨t, ht, y, hy, rfl⟩ := hz
      obtain ⟨a, b⟩ := ih y hy
      refine ⟨O.mul_mem (hT t ht) a, ?_⟩
      rw [sum_mem_lem_210 (hO t (hT t ht)).1 (hO y a).1]
      refine Submodule.add_mem _ ?_ (submodule_exists_lem_12 (hO y a).2 (matrix_linear_le_lem_1692 m1 (by omega) (he t ht)))
      rw [show n + 1 + (e + 1) = n + (e + 1) + 1 by omega, pow_succ']
      exact Submodule.mul_mem_mul (TM ht) b
  have fin : ((T : Set L) ^ (e + 1)).Finite := by rw [← Finset.coe_pow]; exact Finset.finite_toSet _
  obtain ⟨n, w, -, hw⟩ := fin.fin_param
  have sp : M ^ (e + 1 + (e + 1)) = Submodule.span R (Set.range fun p : Fin n × Fin n => w p.1 * w p.2) := by
    rw [pow_add, hM, Submodule.span_pow, Submodule.span_mul_span, ← hw]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  have k := fun i => key _ (w i) (hw ▸ Set.mem_range_self i)
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (sp ▸ (k i).2)
  refine ⟨n, w, fun i a a' => q i (a, a'), fun z hz => ?_, fun i => (k i).1, fun i a a' => (q i (a, a')).2,
    fun i => ?_⟩
  · rw [hw, pow_succ, ← one_mul z]
    exact Set.mul_mem_mul (Set.one_mem_pow h1) hz
  · have := hq i
    rw [Fintype.sum_prod_type] at this
    have e : ∑ a, ∑ a', (q i (a, a') : K) • (w a * w a') = D x u (w i) := this
    rw [e, D, mul_div_cancel₀ _ hu, convexMeasureDef_242, add_sub_cancel]

theorem mvpolyPolyDef_368 (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ SchemesCurvesNs554 u (fun i => x.ev (w i)) q w := by
  obtain ⟨T, a, b, c, d⟩ := finrank_exists_of_submodule_lem_16 hO hD G hG h s hs
  obtain ⟨n, w, q, e, f⟩ := combinatorics_graph_eq_lem_1180 hu hO T a c d
  exact ⟨n, w, q, fun z hz => e (b hz), f⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012.MatrixLinearNs1968
