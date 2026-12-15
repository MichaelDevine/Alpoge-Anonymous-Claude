import Proofs.MatrixLinear.MatrixLinearNs1270LinearRecurrenceNs142
import Proofs.LinearRecurrence.MatrixLinearNs1270Iff44
import Proofs.MatrixLinear.MatrixLinearNs1270ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {𝒢 : Set (Matrix ι ι K)} {n n' a a' : Matrix ι ι K}
structure MatrixLinearNs1586 (𝒢 : Set (Matrix ι ι K)) (n n' : Matrix ι ι K) : Prop where
  m : n ∈ Algebra.adjoin K 𝒢
  m' : n' ∈ Algebra.adjoin K 𝒢
  i : n * n' = 1
  g : ∀ g ∈ 𝒢, n * g * n' ∈ 𝒢 ∧ n' * g * n ∈ 𝒢
theorem MatrixLinearNs1586.symm (h : MatrixLinearNs1586 𝒢 n n') : MatrixLinearNs1586 𝒢 n' n := ⟨h.m', h.m, mul_eq_one_comm.1 h.i, fun g m => (h.g g m).symm⟩
theorem MatrixLinearNs1586.mul (h : MatrixLinearNs1586 𝒢 n n') (k : MatrixLinearNs1586 𝒢 a a') : MatrixLinearNs1586 𝒢 (n * a) (a' * n') :=
  ⟨mul_mem h.m k.m, mul_mem k.m' h.m', by rw [mul_assoc, ← mul_assoc a, k.i, one_mul, h.i], fun g m => by
    simpa only [mul_assoc] using And.intro (h.g _ (k.g g m).1).1 (k.g _ (h.g g m).2).2⟩
theorem matrix_linear_eq_lem_13634 (h : a ∈ LinearRecurrenceNs142 (Algebra.adjoin K 𝒢)) (h' : a' ∈ Algebra.adjoin K 𝒢) (e : a * a' = 1) : MatrixLinearNs1586 𝒢 a a' :=
  ⟨h.1, h', e, fun g m => by
    have := h.2 g (Algebra.subset_adjoin m)
    rw [mul_assoc a', this, ← mul_assoc, mul_eq_one_comm.1 e, ← this, mul_assoc, e, mul_one, one_mul]; exact ⟨m, m⟩⟩
theorem MatrixLinearNs1586.core_arithmetic_eq_lem_154 (h : MatrixLinearNs1586 𝒢 n n') {o : Matrix ι ι K} (m : o ∈ Submonoid.closure 𝒢) : n * o * n' ∈ Submonoid.closure 𝒢 := by
  induction m using Submonoid.closure_induction with
  | mem g m => exact Submonoid.subset_closure (h.g g m).1
  | one => rw [mul_one, h.i]; exact one_mem _
  | mul x y _ _ a b => simpa only [mul_assoc, ← mul_assoc n' n, h.symm.i, one_mul] using mul_mem a b
structure CoreArithmeticNs90 (A : Subalgebra K (Matrix ι ι K)) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι K) : Prop where
  card : Fintype.card Λ ≤ Fintype.card ι
  sum : ∑ i, ε i = 1
  pm : ∀ i, MatrixLinearNs16 A (ε i)
  matrix_linear_eq_lem_5210 : Pairwise fun i j => ε i * ε j = 0
theorem MatrixMatrixStruct [CharZero K] (A : Subalgebra K (Matrix ι ι K)) : ∃ (Λ : Type) (_ : Fintype Λ) (ε : Λ → Matrix ι ι K), CoreArithmeticNs90 A ε := by
  by_cases z : (1 : Matrix ι ι K) = 0
  · exact ⟨Empty, inferInstance, nofun, by simp, by rw [z]; exact Finset.sum_of_isEmpty _, nofun, nofun⟩
  obtain ⟨Λ, _, ε, a, b, c, d⟩ := finrank_submodule_matrix_exists_lem _ 1 (one_mem (LinearRecurrenceNs142 A)) (one_mul 1) z trace_one
  exact ⟨Λ, inferInstance, ε, a, b, fun i => (c i).1, d⟩
end
variable {l : ℕ} [Fact l.Prime] {𝒢 : Set (Matrix ι ι ℚ_[l])} {n n' a a' x y e : Matrix ι ι ℚ_[l]}
theorem MatrixLinearNs1586.matrix_linear_ne_zero_of_matrix_lem_2 (h : MatrixLinearNs1586 𝒢 n n') (p : MatrixLinearNs16 (Algebra.adjoin ℚ_[l] 𝒢) e) : (n * e + (1 - e)).det ≠ 0 :=
  (schemes_curves_ne_zero_lem_90 p h.m' (by rw [h.i, one_mul])).1
theorem MatrixLinearNs1586.nu_2 (h : MatrixLinearNs1586 𝒢 n n') (k : MatrixLinearNs1586 𝒢 a a') (p : MatrixLinearNs16 (Algebra.adjoin ℚ_[l] 𝒢) e) : core_arithmetic_le_of_norm_lem_4 e (n * a) = core_arithmetic_le_of_norm_lem_4 e n + core_arithmetic_le_of_norm_lem_4 e a :=
  val_mem_lem_20 p k.m (h.matrix_linear_ne_zero_of_matrix_lem_2 p) (k.matrix_linear_ne_zero_of_matrix_lem_2 p)
theorem core_arithmetic_eq_lem_11990 {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (m : x ∈ matrixPrimeDef_6 l) : c • x ∈ matrixPrimeDef_6 l :=
  fun i j => (PadicInt.subring l).mul_mem h (m i j)
def AlgClosureLoc6 (𝒢 : Set (Matrix ι ι ℚ_[l])) : Set (Matrix ι ι ℚ_[l]) := {n | (∃ n', MatrixLinearNs1586 𝒢 n n') ∧ PolynomialRingsNs1260 n}
structure ArtinGaloisNs1516 (𝒢 : Set (Matrix ι ι ℚ_[l])) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι ℚ_[l]) : Prop where
  id : CoreArithmeticNs90 (Algebra.adjoin ℚ_[l] 𝒢) ε
  du : ∃ b b' : ι × ι → Matrix ι ι ℚ_[l], LinearRecurrenceNs14 (Algebra.adjoin ℚ_[l] 𝒢).toSubmodule b b'
  IsMvpolyPolyCardExistsPred10 : ∃ s : ℕ, ∀ o ∈ Submonoid.closure 𝒢, IsSchemesCurvesNeZeroPred10 s o
variable {Λ : Type} [Fintype Λ] {ε : Λ → Matrix ι ι ℚ_[l]} (L : ArtinGaloisNs1516 𝒢 ε)
include L
theorem ArtinGaloisNs1516.core_arithmetic_lt_lem_330 : ∃ s : ℕ, ∀ n n', MatrixLinearNs1586 𝒢 n n' → (∀ i, 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) n) → IsSchemesCurvesNeZeroPred10 s n := by
  obtain ⟨b, b', d⟩ := L.du
  obtain ⟨s₀, o⟩ := L.IsMvpolyPolyCardExistsPred10
  choose s h using fun i => log_exists_lem_10 (L.id.pm i) d (Algebra.adjoin_eq_span _ _) s₀
  refine ⟨∑ i, s i, fun n n' k v => ?_⟩
  rw [IsSchemesCurvesNeZeroPred10, ← mul_one n, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  exact sum_mem fun i m => matrix_linear_le_lem_1942 (h i n k.m n' k.m' k.i (fun a m => o _ (k.core_arithmetic_eq_lem_154 m)) (v i))
    (Int.ofNat_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) m))
theorem ArtinGaloisNs1516.polynomialRingsDef_2 (h : MatrixLinearNs1586 𝒢 n n') : PolynomialRingsNs1260 n ↔ ∀ i, 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) n := by
  refine ⟨fun k i => matrix_linear_le_of_det_lem_6 (L.id.pm i) h.m (h.matrix_linear_ne_zero_of_matrix_lem_2 (L.id.pm i)) k, fun v => L.core_arithmetic_lt_lem_330.imp fun s b k => ?_⟩
  suffices H : MatrixLinearNs1586 𝒢 (n ^ k) (n' ^ k) ∧ ∀ i, 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) (n ^ k) from b _ _ H.1 H.2
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨matrix_linear_eq_lem_13634 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [core_arithmetic_le_of_norm_lem_4]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ⟨ih.1.mul h, fun i => by rw [ih.1.nu_2 h (L.id.pm i)]; exact add_nonneg (ih.2 i) (v i)⟩
theorem ArtinGaloisNs1516.prod_eq_lem_2 : ∃ s : ℕ, ∀ x ∈ Submonoid.closure (𝒢 ∪ AlgClosureLoc6 𝒢), IsSchemesCurvesNeZeroPred10 s x := by
  obtain ⟨s, b⟩ := L.core_arithmetic_lt_lem_330
  obtain ⟨s₀, o⟩ := L.IsMvpolyPolyCardExistsPred10
  have n1 : MatrixLinearNs1586 𝒢 1 1 ∧ ∀ i, 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) 1 := ⟨matrix_linear_eq_lem_13634 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [core_arithmetic_le_of_norm_lem_4]⟩
  refine ⟨s + s₀, fun x m => ?_⟩
  obtain ⟨n, n', h, w, k, rfl⟩ : ∃ n n', (MatrixLinearNs1586 𝒢 n n' ∧ ∀ i, 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) n) ∧ ∃ w ∈ Submonoid.closure 𝒢, x = n * w := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain m | ⟨⟨n', a⟩, c⟩ := m
      exacts [⟨1, 1, n1, g, Submonoid.subset_closure m, (one_mul g).symm⟩, ⟨g, n', ⟨a, (L.polynomialRingsDef_2 a).1 c⟩, 1, one_mem _, (mul_one g).symm⟩]
    | one => exact ⟨1, 1, n1, 1, one_mem _, (one_mul 1).symm⟩
    | mul x y _ _ a c =>
      obtain ⟨n, n', h, w, k, rfl⟩ := a
      obtain ⟨u, u', h', w', k', rfl⟩ := c
      exact ⟨_, _, ⟨h.1.mul h'.1, fun i => by rw [h.1.nu_2 h'.1 (L.id.pm i)]; exact add_nonneg (h.2 i) (h'.2 i)⟩, _,
        mul_mem (h'.1.symm.core_arithmetic_eq_lem_154 k) k', by simp only [mul_assoc, ← mul_assoc u u', h'.1.i, one_mul]⟩
  exact_mod_cast matrix_linear_eq_lem_4968 (b n n' h.1 h.2) (o w k)
theorem ArtinGaloisNs1516.IsSubmoduleIffPred : ∃ f : Matrix ι ι ℚ_[l] → Fin (Fintype.card ι) → Fin (Fintype.card ι + 1), ∀ n n' u u', MatrixLinearNs1586 𝒢 n n' → MatrixLinearNs1586 𝒢 u u' →
    f n = f u → ∃ a ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢), ∃ k', a * (n * u') * k' = 1 ∧ a * (n * u') ∈ AlgClosureLoc6 𝒢 ∧ k' ∈ AlgClosureLoc6 𝒢 := by
  classical
  choose d d0 d1 _ d2 using fun i => det_card_ne_zero_lem_2 (L.id.pm i)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (L.id.card.trans_eq (Fintype.card_fin _).symm)
  have r : ∀ i (t : ℤ), 0 ≤ t % d i ∧ t % d i < d i := fun i t =>
    ⟨Int.emod_nonneg _ (by have := d0 i; omega), Int.emod_lt_of_pos _ (by have := d0 i; omega)⟩
  refine ⟨fun n => Function.extend j (fun i => ⟨(core_arithmetic_le_of_norm_lem_4 (ε i) n % d i).toNat, by have := r i (core_arithmetic_le_of_norm_lem_4 (ε i) n); have := d1 i; omega⟩) 0,
    fun n n' u u' h k e => ?_⟩
  have w := h.mul k.symm
  have : ∀ i, ∃ t : ℤ, core_arithmetic_le_of_norm_lem_4 (ε i) (n * u') = d i * t := fun i => by
    have := congrFun e (j i)
    simp only [j.injective.extend_apply, Fin.mk.injEq] at this
    rw [h.nu_2 k.symm (L.id.pm i), eq_neg_of_add_eq_zero_right (det_card_exists_lem (L.id.pm i) k.m' (by rw [k.i, one_mul])), ← sub_eq_add_neg]
    exact Int.ModEq.dvd (by have := r i (core_arithmetic_le_of_norm_lem_4 (ε i) n); have := r i (core_arithmetic_le_of_norm_lem_4 (ε i) u); unfold Int.ModEq; omega)
  choose t ht using this
  have c : ∀ c : Λ → ℚ_[l], ∑ i, c i • ε i ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢) ∧ ∀ i, (∑ i, c i • ε i) * ε i = c i • ε i := fun c =>
    ⟨sum_mem fun i _ => Subalgebra.smul_mem _ (L.id.pm i).1 _, fun i => by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ n => by rw [smul_mul_assoc, L.id.matrix_linear_eq_lem_5210 n, smul_zero]) (by simp),
        smul_mul_assoc, (L.id.pm i).2.1]⟩
  have q := (matrix_linear_eq_lem_13634 (c fun i => l ^ (-t i)).1 (c fun i => l ^ t i).1.1 (by
    rw [Finset.mul_sum, ← L.id.sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, (c _).2, smul_smul, ← zpow_add₀ convexMeasureDef_642, add_neg_cancel, _root_.zpow_zero, one_smul])).mul w
  have z : ∀ i, core_arithmetic_le_of_norm_lem_4 (ε i) ((∑ i, (l : ℚ_[l]) ^ (-t i) • ε i) * (n * u')) = 0 := fun i => by
    rw [core_arithmetic_le_of_norm_lem_4, ← (c _).1.2 _ w.m, mul_assoc, (c _).2, mul_smul_comm, ← smul_mul_assoc, ← core_arithmetic_le_of_norm_lem_4, (d2 i _ _ w.m (w.matrix_linear_ne_zero_of_matrix_lem_2 (L.id.pm i))).2, ht]
    ring
  exact ⟨_, (c _).1, _, q.i, ⟨⟨_, q⟩, (L.polynomialRingsDef_2 q).2 fun i => (z i).ge⟩, ⟨_, q.symm⟩, (L.polynomialRingsDef_2 q.symm).2 fun i => by
    have := det_card_exists_lem (L.id.pm i) q.m' (by rw [q.i, one_mul])
    rw [z, zero_add] at this; exact this.ge⟩
variable (G : ∀ ⦃x⦄, x ∈ AlgClosureLoc6 𝒢 → x ∈ matrixPrimeDef_6 l)
include G
theorem ArtinGaloisNs1516.convexMeasureDef_662 (i : Λ) (m : x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0) (v : 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) x) :
    x * ε i ∈ matrixPrimeDef_6 l := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  have k : ∀ x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → 0 ≤ core_arithmetic_le_of_norm_lem_4 (ε i) x → x * ε i + (1 - ε i) ∈ matrixPrimeDef_6 l :=
    fun x m n v => by
      have e : (x * ε i + (1 - ε i)) * ε i = x * ε i := by rw [add_mul, sub_mul, mul_assoc, p.2.1, one_mul, sub_self, add_zero]
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := p.core_arithmetic_eq_lem_90 d m fun z => p.2.2.1 (by
        rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, e, z, mul_zero])
      have o : ∀ x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢), x * ε i + (1 - ε i) ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢) := fun x m =>
        add_mem (mul_mem m p.1) (sub_mem (one_mem _) p.1)
      have q := (matrix_linear_eq_lem_13634 (o y core_arithmetic_le_lem_1694) (o x m).1 (by rw [← matrix_linear_mem_lem_334 p m.1, y2, p.2.1, add_sub_cancel])).symm
      refine G ⟨⟨_, q⟩, (L.polynomialRingsDef_2 q).2 fun j => ?_⟩
      by_cases z : i = j
      · rwa [← z, core_arithmetic_le_of_norm_lem_4, e]
      · rw [core_arithmetic_le_of_norm_lem_4, add_mul, sub_mul, mul_assoc, L.id.matrix_linear_eq_lem_5210 z]; simp
  obtain ⟨r, -, -, -, r1⟩ := det_card_ne_zero_lem_2 p
  have u : 1 ≤ ‖(1 : ℚ_[l]) - l‖ := by
    have := Padic.nonarchimedean (1 - l : ℚ_[l]) l
    rw [sub_add_cancel, norm_one, le_max_iff] at this
    exact this.resolve_right (not_le.2 Padic.norm_p_lt_one)
  have := core_arithmetic_eq_lem_11990 (c := (1 - l)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ u)) (sub_mem (k x m n v)
    (k _ (Subalgebra.smul_mem _ m _) (r1 1 x m.1 n).1 (by rw [(r1 1 x m.1 n).2]; positivity)))
  rwa [add_sub_add_right_eq_sub, _root_.zpow_one, smul_mul_assoc, show x * ε i - (l : ℚ_[l]) • (x * ε i) = (1 - l : ℚ_[l]) • (x * ε i) by
    rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le u))] at this
theorem ArtinGaloisNs1516.det_sum_exists_lem (m : x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢))
    (h : ∀ y ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢), y ∈ matrixPrimeDef_6 l → (y * x).trace ∈ PadicInt.subring l) (s : ℕ)
    (u : s = 1 ∨ ∀ i, (x * ε i + (1 - ε i)).det ≠ 0 → ∃ t : ℤ, core_arithmetic_le_of_norm_lem_4 (ε i) ((l : ℚ_[l]) ^ t • x) = 0) :
    (((Fintype.card ι).factorial * l ^ s : ℕ) : ℚ_[l]) • x ∈ matrixPrimeDef_6 l := by
  obtain ⟨b, b', d⟩ := L.du
  rw [← mul_one x, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  by_cases z : x * ε i = 0
  · rw [z, smul_zero]; exact zero_mem _
  have p := L.id.pm i
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := p.core_arithmetic_eq_lem_90 d m z
  obtain ⟨r, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := det_card_ne_zero_lem_2 p
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := schemes_curves_ne_zero_lem_90 p m.1 e
  have v := det_card_exists_lem p m.1 e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, t * r + core_arithmetic_le_of_norm_lem_4 (ε i) x ≤ 0 ∧ 0 ≤ (t + s) * r + core_arithmetic_le_of_norm_lem_4 (ε i) x := by
    obtain rfl | u := u
    · have a := Int.ediv_mul_le (-core_arithmetic_le_of_norm_lem_4 (ε i) x) (show (r : ℤ) ≠ 0 by omega)
      have b := Int.lt_ediv_add_one_mul_self (-core_arithmetic_le_of_norm_lem_4 (ε i) x) (show (0 : ℤ) < r by omega)
      exact ⟨_, by linarith, by push_cast; linarith⟩
    · obtain ⟨t, a⟩ := u i polynomial_rings_not_lem_24
      rw [(matrix_linear_le_lem_238 t x m.1 polynomial_rings_not_lem_24).2] at a
      exact ⟨t, a.le, by nlinarith [Int.natCast_nonneg (s * r)]⟩
  have k := h _ (mul_mem (Subalgebra.smul_mem _ core_arithmetic_le_lem_1694 _) p.1) (L.convexMeasureDef_662 G i (Subalgebra.smul_mem _ core_arithmetic_le_lem_1694 _) (matrix_linear_le_lem_238 (-t) y core_arithmetic_le_lem_1694.1 n1).1
    (by rw [(matrix_linear_le_lem_238 (-t) y core_arithmetic_le_lem_1694.1 n1).2]; linarith))
  rw [mul_assoc, ← p.1.2 x m.1, smul_mul_assoc, ← mul_assoc, e, trace_smul, r2, smul_eq_mul] at k
  obtain ⟨j, f⟩ := Nat.dvd_factorial abelianHeightsDef_526 r1
  convert core_arithmetic_eq_lem_11990 (mul_mem k (natCast_mem _ j)) (L.convexMeasureDef_662 G i (Subalgebra.smul_mem _ m _) (matrix_linear_le_lem_238 (t + s) x m.1 polynomial_rings_not_lem_24).1
    ((matrix_linear_le_lem_238 (t + s) x m.1 polynomial_rings_not_lem_24).2 ▸ t2)) using 1
  rw [smul_mul_assoc, smul_smul, f, zpow_add₀ convexMeasureDef_642, _root_.zpow_neg, _root_.zpow_natCast]
  congr 1; have := zpow_ne_zero t (convexMeasureDef_642 (l := l)); push_cast; field_simp
theorem ArtinGaloisNs1516.polynomial_rings_eq_zero_of_inj_lem_4 (P : BinaryPolynomial.CoreArithmeticNs226 l) (i : Λ) (m : x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0)
    (h : ∀ a ∈ spectrum ℂ (x.map P.j), a ≠ 0 → ∃ t : ℤ, P.O.valuation a = P.O.valuation (l : ℂ) ^ t) :
    ∃ t : ℤ, core_arithmetic_le_of_norm_lem_4 (ε i) ((l : ℚ_[l]) ^ t • x) = 0 := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  obtain ⟨r, abelianHeightsDef_526, -, -, matrix_linear_le_lem_238⟩ := det_card_ne_zero_lem_2 p
  let f : Matrix ι ι ℚ_[l] →+* Matrix ι ι ℂ := P.j.mapMatrix
  have sp : ∀ {M : Matrix ι ι ℂ} {a : ℂ} {w}, w ≠ 0 → M *ᵥ w = a • w → a ∈ spectrum ℂ M := fun polynomial_rings_lt_lem_158 e => by
    rw [← spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, polynomial_rings_lt_lem_158⟩).mem_spectrum
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := cont_eq_of_mvpoly_poly_lem_28 (Z := f '' LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢)) (A := f (ε i)) (a := 1) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, b.2 A a.1, map_mul]) ⟨_, p.1, rfl⟩ (by
      obtain ⟨k, o⟩ : ∃ k, f (ε i) *ᵥ Pi.single k 1 ≠ 0 := by
        by_contra! z
        exact p.2.2.1 (Matrix.map_injective P.j.injective (show f _ = f 0 from ext_of_mulVec_single fun k => by
          rw [z, map_zero, zero_mulVec]))
      exact sp o (by rw [mulVec_mulVec, ← map_mul, p.2.1, one_smul]))
  have polynomial_rings_eq_lem_1228 : P.O.valuation (l : ℂ) < 1 := by
    rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
      P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.2 convexMeasureDef_642)).2 Padic.norm_p_lt_one
  have v0 : P.O.valuation (l : ℂ) ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  have fs : ∀ (t : ℤ) M, f ((l : ℚ_[l]) ^ t • M) = (l : ℂ) ^ t • f M := fun t M => by ext; simp [f]
  have key : ∀ x ∈ LinearRecurrenceNs142 (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → ∀ a : ℂ, f x *ᵥ w = a • w →
      P.O.valuation a = 1 → core_arithmetic_le_of_norm_lem_4 (ε i) x ≤ 0 := fun x m n a e v => by_contra fun c => by
    have k : ∀ k : ℕ, (x ^ k * ε i + (1 - ε i)).det ≠ 0 ∧ core_arithmetic_le_of_norm_lem_4 (ε i) (x ^ k) = k * core_arithmetic_le_of_norm_lem_4 (ε i) x ∧ f (x ^ k) *ᵥ w = a ^ k • w :=
      fun k => by
        induction k with
        | zero => simp [core_arithmetic_le_of_norm_lem_4]
        | succ k ih =>
          rw [pow_succ, val_mem_lem_20 p m.1 ih.1 n, matrix_linear_mem_lem_334 p m.1, det_mul, map_mul, ← mulVec_mulVec, e, mulVec_smul, ih.2.2, ih.2.1,
            smul_smul, pow_succ']
          exact ⟨mul_ne_zero ih.1 n, by push_cast; ring, rfl⟩
    have g := matrix_linear_le_lem_238 (-1) _ (pow_mem m r).1 (k r).1
    have g := L.convexMeasureDef_662 G i (Subalgebra.smul_mem _ (pow_mem m r) _) g.1 (by rw [g.2, (k r).2.1]; nlinarith)
    have e' : f ((l : ℚ_[l]) ^ (-1 : ℤ) • x ^ r * ε i) *ᵥ w = ((l : ℂ)⁻¹ * a ^ r) • w := by
      rw [map_mul, ← mulVec_mulVec, abelianHeightsDef_260, one_smul, fs, smul_mulVec, (k r).2.2, smul_smul, _root_.zpow_neg_one]
    obtain ⟨s, s0⟩ := Function.ne_iff.1 polynomial_rings_lt_lem_158
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => P.O.valuation (w j)) ⟨s, Finset.mem_univ _⟩
    have : P.O.valuation ((l : ℂ)⁻¹ * a ^ r * w j) ≤ P.O.valuation (w j) := (congrArg _ (congrFun e' j)).ge.trans
      (P.O.valuation.map_sum_le fun u _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((P.O.valuation_le_one_iff _).2 ((P.int _).2 (g j u)))).trans (hj u (Finset.mem_univ _)))
    rw [map_mul, map_mul, map_pow, v, one_pow, mul_one, map_inv₀, mul_le_iff_le_one_left
      (((Valuation.pos_iff _).2 s0).trans_le (hj s (Finset.mem_univ _))), inv_le_one₀ (zero_lt_iff.2 v0)] at this
    exact this.not_gt polynomial_rings_eq_lem_1228
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := p.core_arithmetic_eq_lem_90 d m fun z => p.2.2.1 (by
    rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, z, zero_add, sub_mul, p.2.1, one_mul, sub_self, mul_zero])
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := complexAnalyticDef_38 _ ⟨x, m, rfl⟩
  obtain ⟨c, mvpoly_poly_eq_lem_1066⟩ := complexAnalyticDef_38 _ ⟨y, core_arithmetic_le_lem_1694, rfl⟩
  have ac : a * c = 1 := smul_left_injective ℂ polynomial_rings_lt_lem_158 (by
    change _ • w = _ • w; rw [← abelianHeightsDef_260, ← y2, map_mul, ← mulVec_mulVec, matrix_linear_eq_lem_13958, mulVec_smul, mvpoly_poly_eq_lem_1066, smul_smul])
  obtain ⟨t, ht⟩ := h a (sp polynomial_rings_lt_lem_158 matrix_linear_eq_lem_13958) (left_ne_zero_of_mul_eq_one ac)
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  have witt_subspace_eq_lem_336 := matrix_linear_le_lem_238 (-t) x m.1 n
  have core_arithmetic_exists_lem_182 := matrix_linear_le_lem_238 t y core_arithmetic_le_lem_1694.1 (schemes_curves_ne_zero_lem_90 p m.1 e).1
  have linear_recurrence_eq_lem_486 := key _ (Subalgebra.smul_mem _ m _) witt_subspace_eq_lem_336.1 _ (by rw [fs, smul_mulVec, matrix_linear_eq_lem_13958, smul_smul])
    (by rw [map_mul, map_zpow₀, ht, ← zpow_add₀ v0, neg_add_cancel, _root_.zpow_zero])
  have linear_recurrence_eq_lem_500 := key _ (Subalgebra.smul_mem _ core_arithmetic_le_lem_1694 _) core_arithmetic_exists_lem_182.1 _ (by rw [fs, smul_mulVec, mvpoly_poly_eq_lem_1066, smul_smul])
    (by rw [map_mul, map_zpow₀, ← ht, ← map_mul, ac, map_one])
  exact ⟨-t, by linarith [witt_subspace_eq_lem_336.2, core_arithmetic_exists_lem_182.2, det_card_exists_lem p m.1 e]⟩

end PureShimura.MatrixLinearNs1270
