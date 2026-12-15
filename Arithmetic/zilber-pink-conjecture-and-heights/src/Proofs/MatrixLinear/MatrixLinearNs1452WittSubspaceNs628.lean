import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1998
import Proofs.ArtinGalois.MMatrixLinearEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

inductive WittSubspaceNs628 {V : Type} [AddCommGroup V] (M : Set V) : ℕ → V → Prop
  | zero (k) : WittSubspaceNs628 M k 0
  | add {k x y} : x ∈ M ∨ -x ∈ M → WittSubspaceNs628 M k y → WittSubspaceNs628 M (k + 1) (x + y)
section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {M : Set V} {M' : Set V'} {k k' : ℕ} {x y : V}
theorem WittSubspaceNs628.le (a : WittSubspaceNs628 M k x) : ∀ {k'}, k ≤ k' → WittSubspaceNs628 M k' x := by
  induction a with
  | zero => exact fun _ => .zero _
  | add u _ ih => exact fun {k'} e => Nat.sub_add_cancel (le_of_add_le_right e) ▸ .add u (ih (by omega))
theorem WittSubspaceNs628.mvpoly_poly_eq_lem (u : x ∈ M) : WittSubspaceNs628 M 1 x := add_zero x ▸ .add (.inl u) (.zero 0)
theorem WittSubspaceNs628.sum_eq_lem_52 (a : WittSubspaceNs628 M k x) (b : WittSubspaceNs628 M k' y) : WittSubspaceNs628 M (k' + k) (x + y) := by
  induction a with
  | zero => exact (zero_add y).symm ▸ b.le le_self_add
  | add u _ ih => exact (add_assoc _ _ y).symm ▸ .add u ih
theorem WittSubspaceNs628.mvpoly_poly_eq_lem_14 (a : WittSubspaceNs628 M k x) : WittSubspaceNs628 M k (-x) := by
  induction a with
  | zero => exact (neg_zero : -(0 : V) = 0).symm ▸ .zero _
  | add u _ ih => rw [neg_add]; exact .add (by simpa using u.symm) ih
theorem WittSubspaceNs628.map (T : V →+ V') (t : ∀ x ∈ M, WittSubspaceNs628 M' k' (T x)) (a : WittSubspaceNs628 M k x) : WittSubspaceNs628 M' (k * k') (T x) := by
  induction a with
  | zero => exact (map_zero T).symm ▸ .zero _
  | add u _ ih => rw [map_add, add_one_mul]; exact (u.elim (t _) fun v => by simpa using (t _ v).mvpoly_poly_eq_lem_14).sum_eq_lem_52 ih
theorem WittSubspaceNs628.IsSchemesCurvesNeZeroPred10 (u : x ∈ M) (z : ℤ) : WittSubspaceNs628 M z.natAbs (z • x) := by
  have : ∀ n : ℕ, WittSubspaceNs628 M n (n • x) := fun n => n.rec ((zero_smul ℕ x).symm ▸ .zero _) fun n ih => succ_nsmul' x n ▸ .add (.inl u) ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [by simpa using this n, by simpa using (this n).mvpoly_poly_eq_lem_14]
theorem WittSubspaceNs628.int {c : ℂ} (a : WittSubspaceNs628 {1} k c) : ∃ z : ℤ, z.natAbs ≤ k ∧ c = z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add u _ ih =>
    obtain ⟨z, p, rfl⟩ := ih
    exact u.elim (fun u => ⟨1 + z, by omega, by simp [show _ = (1 : ℂ) from u]⟩) fun u =>
      ⟨-1 + z, by omega, by simp [neg_eq_iff_eq_neg.1 (show _ = (1 : ℂ) from u)]⟩
end
variable {N l R j : ℕ} {H : ArtinGaloisNs1828 N l} {e f : Fin l → IsPolynomialRingsEqPred490 N ℂ} {ε : ℤˣ} {x y : IsPolynomialRingsEqPred490 N ℂ} {M : Set (IsPolynomialRingsEqPred490 N ℂ)}
variable (H e) in
inductive CoreArithmeticNs2062 : ℕ → IsPolynomialRingsEqPred490 N ℂ → Prop
  | one (k) : CoreArithmeticNs2062 0 (e k)
  | matrix_linear_le_of_matrix_lem_2 (k) {j x} : CoreArithmeticNs2062 j x → CoreArithmeticNs2062 (j + 1) (B H.L (e k) x)
variable (H) in
def CoreArithmeticNs1612 : Set (IsPolynomialRingsEqPred490 N ℂ) := {h | ∃ ν, (∀ k, (ν k).natAbs ≤ 2) ∧ MatrixLinearNs44 H ν h}
variable (H e) in
def MatrixLinearNs898 : Set (IsPolynomialRingsEqPred490 N ℂ) := CoreArithmeticNs1612 H ∪ {x | ∃ j, CoreArithmeticNs2062 H e j x}
variable (H ε e f) in
structure CoreArithmeticNs3620 : Prop where
  σ : Std H
  he : ∀ k ν h, MatrixLinearNs44 H ν h → B H.L h (e k) = (ε * ν k : ℤ) • e k
  coreArithmeticDef_570 : ∀ i j, B H.L (f j) (e i) ∈ CoreArithmeticNs1612 H
  gen : ∀ a, 0 < ε * H.wt a ⬝ᵥ 1 → ∃ k, ∃ c : ℂ, c ≠ 0 ∧ (e k = c • artin_galois_le_lem_2990 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧
    B H.L (e k) (artin_galois_le_lem_2990 j) = c • artin_galois_le_lem_2990 a)
theorem abs_mem_lem_358 {C} (t : ∀ k, ∀ y ∈ M, WittSubspaceNs628 M C (B H.L (e k) y)) (m : CoreArithmeticNs2062 H e j x) : ∀ y ∈ M, WittSubspaceNs628 M ((2 * C) ^ (j + 1)) (B H.L x y) := by
  induction m with
  | one k => exact fun y u => (t k y u).le (by rw [pow_one]; omega)
  | matrix_linear_le_of_matrix_lem_2 k _ ih =>
    intro y u
    rw [← sub_eq_iff_eq_add.2 (IsDerivExistsPred14 _ _ _), sub_eq_add_neg]
    exact (((ih y u).map (B H.L _).toAddMonoidHom (t k)).sum_eq_lem_52 ((t k y u).map (B H.L _).toAddMonoidHom ih).mvpoly_poly_eq_lem_14).le (le_of_eq (by ring))
namespace CoreArithmeticNs3620
variable (g : CoreArithmeticNs3620 H e f ε)
include g
theorem wt (m : CoreArithmeticNs2062 H e j x) {ν h} (c : MatrixLinearNs44 H ν h) : ∃ z : ℤ, B H.L h x = (ε * z : ℤ) • x ∧ (ν = 1 → z = j + 1) ∧
    ((∀ k, (ν k).natAbs ≤ 2) → z.natAbs ≤ 2 * (j + 1)) := by
  induction m with
  | one k => exact ⟨_, g.he k ν h c, fun u => by simp [u], fun u => u k⟩
  | matrix_linear_le_of_matrix_lem_2 k _ ih =>
    obtain ⟨z, a, b, d⟩ := ih
    exact ⟨ν k + z, by rw [IsDerivExistsPred14, g.he k ν h c, a, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_add, add_smul],
      fun u => by rw [b u, u]; push_cast; exact add_comm _ _, fun u => by have := u k; have := d u; omega⟩
theorem ht (m : CoreArithmeticNs2062 H e j x) {a} (z : x a ≠ 0) : H.wt a ⬝ᵥ 1 = ε * (j + 1) := by
  obtain ⟨h, c⟩ := matrix_linear_exists_lem_16 g.σ 1
  obtain ⟨z', p, q, -⟩ := g.wt m c
  have := congrFun p a
  rw [matrix_linear_mem_lem_36 c.1, c.2, q rfl, Pi.smul_apply, zsmul_eq_mul] at this
  exact Int.cast_injective (mul_right_cancel₀ z this)
theorem mvpolyPolySuppDef (m : CoreArithmeticNs2062 H e j x) : x = 0 ∨ j + 1 < N := or_iff_not_imp_left.2 fun z => by
  obtain ⟨a, u⟩ := Function.ne_iff.1 z
  have := (val_iff_lem_104 g.σ a).1
  rw [g.ht m u, Int.natAbs_mul, Int.units_natAbs] at this
  omega
theorem up (k) : ∀ y ∈ MatrixLinearNs898 H e, WittSubspaceNs628 (MatrixLinearNs898 H e) 2 (B H.L (e k) y) := by
  rintro y (⟨ν, a, c⟩ | ⟨j, m⟩)
  · rw [det_sum_eq_of_matrix_lem, g.he k ν y c]
    exact (WittSubspaceNs628.IsSchemesCurvesNeZeroPred10 (.inr ⟨_, .one k⟩) _).mvpoly_poly_eq_lem_14.le (by simpa [Int.natAbs_mul] using a k)
  · exact (WittSubspaceNs628.mvpoly_poly_eq_lem (.inr ⟨_, .matrix_linear_le_of_matrix_lem_2 k m⟩)).le one_le_two
theorem mvpolyPolyDef_574 (m : CoreArithmeticNs2062 H e j x) (u : y ∈ CoreArithmeticNs1612 H) : WittSubspaceNs628 (MatrixLinearNs898 H e) (2 * (j + 1)) (B H.L y x) := by
  obtain ⟨ν, a, c⟩ := u
  obtain ⟨z, p, -, q⟩ := g.wt m c
  exact p ▸ (WittSubspaceNs628.IsSchemesCurvesNeZeroPred10 (.inr ⟨_, m⟩) _).le (by simpa [Int.natAbs_mul] using q a)
theorem deriv_norm_integral_le_lem_2 (k) (m : CoreArithmeticNs2062 H e j x) : WittSubspaceNs628 (MatrixLinearNs898 H e) (4 ^ j) (B H.L (f k) x) := by
  induction m with
  | one i => exact .mvpoly_poly_eq_lem (.inl (g.coreArithmeticDef_570 i k))
  | @matrix_linear_le_of_matrix_lem_2 i j _ m ih =>
    have := Nat.lt_pow_self (n := j) (by omega : 1 < 4)
    exact IsDerivExistsPred14 (f k) _ _ ▸ ((g.mvpolyPolyDef_574 m (g.coreArithmeticDef_570 i k)).sum_eq_lem_52 (ih.map (B H.L _).toAddMonoidHom (g.up i))).le (by omega)
theorem poly_eq_lem_2 (n : ℕ) : ∀ a, ε * H.wt a ⬝ᵥ 1 = n + 1 → ∃ c : ℂ, c ≠ 0 ∧ CoreArithmeticNs2062 H e n (c • artin_galois_le_lem_2990 a) := by
  induction n with
  | zero =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, q, r, -⟩⟩ := g.gen a (by omega)
    exacts [⟨c, p, q ▸ .one k⟩, (mul_ne_zero ε.ne_zero (MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) g.σ j q trivial) (by omega)).elim]
  | succ n ih =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, -, r, q⟩⟩ := g.gen a (by omega)
    · rw [g.ht (.one k) (a := a) (by simpa [q] using p), ← mul_assoc, ← Units.val_mul, Int.units_mul_self] at u
      simp at u; omega
    · obtain ⟨d, s, t⟩ := ih j (by omega)
      exact ⟨d * c, mul_ne_zero s p, by simpa only [map_smul, q, smul_smul] using t.matrix_linear_le_of_matrix_lem_2 k⟩
theorem polynomial_rings_le_of_nat_deg_lem {ε'} (g' : CoreArithmeticNs3620 H f e ε') (hM : M = MatrixLinearNs898 H e ∪ MatrixLinearNs898 H f) (m : CoreArithmeticNs2062 H e j x) : ∀ y ∈ M, WittSubspaceNs628 M ((2 * 4 ^ N) ^ N) (B H.L x y) := by
  have s : ∀ {M' k x}, M' ⊆ M → WittSubspaceNs628 M' k x → WittSubspaceNs628 M k x := fun a b => (b.map (.id _) fun x u => .mvpoly_poly_eq_lem (a u)).le (Nat.mul_one _).le
  rcases g.mvpolyPolySuppDef m with rfl | p
  · exact fun y _ => by simpa using WittSubspaceNs628.zero _
  have q := Nat.lt_pow_self (n := N) (by omega : 1 < 4)
  refine fun y u => (abs_mem_lem_358 (C := 4 ^ N) (fun k y u => ?_) m y u).le (Nat.pow_le_pow_right (by omega) p.le)
  rcases hM ▸ u with u | u | ⟨i, u⟩
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y u)).le (by omega)
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y (.inl u))).le (by omega)
  · rcases g'.mvpolyPolySuppDef u with rfl | r
    exacts [by simpa using WittSubspaceNs628.zero _, (s (hM ▸ Set.subset_union_right) (g'.deriv_norm_integral_le_lem_2 k u)).le (Nat.pow_le_pow_right (by omega) (by omega))]
end CoreArithmeticNs3620
theorem matrix_linear_exists_lem_90 {i j} (a) : B H.L (artin_galois_le_lem_2990 i) (artin_galois_le_lem_2990 j) a = H.L.c i a j := by simp [artin_galois_eq_lem_5694, deriv_coeff_nat_deg_eq_lem_10]
theorem matrix_linear_exists_lem_1490 {i i' m ν a} (c : MatrixLinearNs510 H i i' m ν) (p : 0 < H.wt a ⬝ᵥ ν) {d : ℂ} (d0 : d ≠ 0) (u : ε * H.wt i ⬝ᵥ 1 = 1) : ∃ c : ℂ, c ≠ 0 ∧
    (d • artin_galois_le_lem_2990 i = c • artin_galois_le_lem_2990 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧ B H.L (d • artin_galois_le_lem_2990 i) (artin_galois_le_lem_2990 j) = c • artin_galois_le_lem_2990 a) := by
  obtain ⟨j, q⟩ := MatrixLinearNs2.ideal_prime_eq_zero_lem c p
  have w := H.matrixLinearDef_1292 _ _ _ q
  by_cases z : H.wt j = 0
  · exact ⟨d, d0, .inl (by rw [H.one i a (by rw [w, z, add_zero]) c.polynomial_rings_prop_lem_12])⟩
  refine ⟨d * H.L.c i a j, mul_ne_zero d0 (Int.cast_ne_zero.2 q), .inr ⟨j, z, by rw [w, add_dotProduct, mul_add, u, add_comm], funext fun t => ?_⟩⟩
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, matrix_linear_exists_lem_90]
  by_cases v : t = a
  · simp [v]
  · simp [v, not_not.1 fun r : H.L.c i t j ≠ 0 => v (H.one a t (w.trans (H.matrixLinearDef_1292 _ _ _ r).symm) (MatrixLinearNs2.matrix_linear_exists_lem_420 p.ne')).symm]
theorem complex_analytic_eq_lem_98 (σ : Std H) {b : Fin l → Fin N} (hb : ∀ k, H.wt (b k) = Pi.single k 1) : ∃ f, CoreArithmeticNs3620 H (artin_galois_le_lem_2990 ∘ b) f 1 ∧ CoreArithmeticNs3620 H f (artin_galois_le_lem_2990 ∘ b) (-1) := by
  choose o m V c using fun k => σ.matrix_linear_exists_lem_1036 (i := b k) (by simp [hb])
  have m0 : ∀ k, ((m k : ℂ) / 2)⁻¹ ≠ 0 := fun k => inv_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (c k).ne) two_ne_zero)
  have matrix_linear_eq_lem_8260 : ∀ y ∈ CoreArithmeticNs1612 H, -y ∈ CoreArithmeticNs1612 H := fun y ⟨ν, a, u⟩ =>
    ⟨-ν, by simpa using a, neg_mem u.1, fun i => by rw [map_neg, u.2, dotProduct_neg, Int.cast_neg]⟩
  have coreArithmeticDef_570 : ∀ i j, B H.L (artin_galois_le_lem_2990 (b j)) (((m i : ℂ) / 2)⁻¹ • artin_galois_le_lem_2990 (o i)) ∈ CoreArithmeticNs1612 H := fun i j => by
    rw [map_smul]
    by_cases u : j = i
    · obtain ⟨h, v⟩ := matrix_linear_exists_lem_16 σ (V i)
      rw [u, matrix_eq_lem_1752 σ (c i) v, inv_smul_smul₀ (mt inv_eq_zero.2 (m0 i))]
      exact ⟨_, fun k => by have := (c i).IsMvpolyPolyCardExistsPred10 (b k); rw [hb, single_one_dotProduct] at this; omega, v⟩
    rw [show B H.L (artin_galois_le_lem_2990 (b j)) (artin_galois_le_lem_2990 (o i)) = 0 from funext fun a => (matrix_linear_exists_lem_90 a).trans (Int.cast_eq_zero.2 (by_contra fun r => by
      have w := H.matrixLinearDef_1292 _ _ _ r
      rw [(c i).mvpoly_poly_eq_lem_14, hb, hb] at w
      rcases σ.base.2 a with t | t
      exacts [by simpa [w, u, Ne.symm u] using t i, by simpa [w, u, Ne.symm u] using t j])), smul_zero]
    exact ⟨0, by simp, zero_mem _, by simp⟩
  have core_arithmetic_eq_lem_10620 : ∀ a, 0 < H.wt a ⬝ᵥ 1 → ∃ k, 0 < H.wt a ⬝ᵥ V k := fun a p => by
    by_contra! q
    obtain ⟨_, _, ν, d⟩ := σ.matrix_linear_exists_lem_1036 (MatrixLinearNs2.matrix_linear_exists_lem_420 p.ne')
    have z := (σ.base.2 a).resolve_right fun t => p.not_ge (Finset.sum_nonpos fun k _ => by simpa using t k)
    refine (d.two ▸ two_pos : 0 < H.wt a ⬝ᵥ ν).not_ge (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (z k) ?_)
    have f1 := d.sum_eq_lem_1672 (V k)
    have f2 := (c k).sum_eq_lem_1672 ν
    rw [hb, single_one_dotProduct, Finset.sum_congr rfl fun a _ => mul_comm _ _, f1] at f2
    exact nonpos_of_mul_nonpos_right (f2 ▸ mul_nonpos_of_nonneg_of_nonpos d.nat_deg_exists_lem_2.le (q k)) (c k).nat_deg_exists_lem_2
  refine ⟨fun k => ((m k : ℂ) / 2)⁻¹ • artin_galois_le_lem_2990 (o k), ⟨σ, fun k ν h u => by simp [matrix_eq_lem_1394 u.1, u.2, hb, Int.cast_smul_eq_zsmul],
    fun i j => det_sum_eq_of_matrix_lem _ _ ▸ matrix_linear_eq_lem_8260 _ (coreArithmeticDef_570 j i), fun a p => (core_arithmetic_eq_lem_10620 a (by simpa using p)).imp fun k q => by
      simpa only [one_smul, Function.comp_apply] using matrix_linear_exists_lem_1490 (ε := 1) (c k) q one_ne_zero (by simp [hb])⟩, ⟨σ, fun k ν h u => by
        rw [map_smul, matrix_eq_lem_1394 u.1, u.2, (c k).mvpoly_poly_eq_lem_14, hb, smul_comm, Int.cast_smul_eq_zsmul]; simp, coreArithmeticDef_570, fun a p => ?_⟩⟩
  obtain ⟨a', u⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 σ a
  exact (core_arithmetic_eq_lem_10620 a' (by simpa [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 u] using p)).imp fun k q => matrix_linear_exists_lem_1490 (c k).symm (by rwa [dotProduct_neg, ← MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 u]) (m0 k) (by
    simp [(c k).mvpoly_poly_eq_lem_14, hb])
theorem MatrixLinearStruct10 (σ : Std H) : ∃ (x : Fin N → IsPolynomialRingsEqPred490 N ℂ) (ψ : Fin N → IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ℂ) (v : Fin N → ℤ) (u : Fin N → Fin N → Fin N → ℤ),
    (∀ a, x a ∈ submoduleDef_222 H ℂ {H.wt a} ∧ v a ≠ 0 ∧ MatrixLinearNs1892 ((2 * 4 ^ N) ^ N) 3 (v a) ∧ ∀ j, ψ a (x j) = if a = j then v a else 0) ∧
      ∀ i a j, MatrixLinearNs1892 ((2 * 4 ^ N) ^ N) 3 (u i a j) ∧ ψ a (B H.L (x i) (x j)) = u i a j := by
  choose b hb using σ.base.1
  obtain ⟨f, g, g'⟩ := complex_analytic_eq_lem_98 σ hb
  obtain ⟨M, hM⟩ : ∃ M, M = MatrixLinearNs898 H (artin_galois_le_lem_2990 ∘ b) ∪ MatrixLinearNs898 H f := ⟨_, rfl⟩
  have K0 : 0 < (2 * 4 ^ N) ^ N := by positivity
  have mvpolyPolyDef_182 : ∀ x ∈ M, x ∈ CoreArithmeticNs1612 H ∨ ∀ y ∈ M, WittSubspaceNs628 M ((2 * 4 ^ N) ^ N) (B H.L x y) := fun x u => by
    rcases hM ▸ u with (u | ⟨i, u⟩) | u | ⟨i, u⟩
    exacts [.inl u, .inr (g.polynomial_rings_le_of_nat_deg_lem g' hM u), .inl u, .inr (g'.polynomial_rings_le_of_nat_deg_lem g (hM.trans (Set.union_comm _ _)) u)]
  generalize (2 * 4 ^ N) ^ N = K at *
  have op : ∀ y ∈ M, ∀ {k x}, WittSubspaceNs628 M k x → WittSubspaceNs628 M (k * K) (B H.L x y) := fun y v _ _ => WittSubspaceNs628.map ((B H.L).flip y).toAddMonoidHom fun x u =>
    (mvpolyPolyDef_182 x u).elim (fun ⟨_, _, p⟩ => (mvpolyPolyDef_182 y v).elim (fun ⟨_, _, q⟩ => (matrix_linear_eq_zero_lem_94 σ p.1 q.1).symm ▸ .zero _ : _ → WittSubspaceNs628 M K (B H.L x y))
      fun q => det_sum_eq_of_matrix_lem x y ▸ (q x u).mvpoly_poly_eq_lem_14) (· y v)
  have it : ∀ κ {k y}, WittSubspaceNs628 M k y → ∃ z : ℤ, z.natAbs ≤ k * K ∧ polynomial_rings_exists_lem_10 H (b κ) y = z := fun κ k y a => by
    simpa [artin_galois_eq_lem_5694, mvpoly_poly_iff_lem_172] using ((op (artin_galois_le_lem_2990 (b κ)) (hM ▸ .inl (.inr ⟨_, .one κ⟩)) a).map (Pi.evalAddMonoidHom _ (b κ)) (M' := {1}) (k' := 1)
      fun x u => by
        by_cases z : x (b κ) = 0
        · exact show WittSubspaceNs628 _ _ (x (b κ)) by rw [z]; exact .zero _
        rcases hM ▸ u with (⟨_, _, u⟩ | ⟨i, u⟩) | ⟨_, _, u⟩ | ⟨i, u⟩
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g.ht u z
          cases u with
          | one k => exact .mvpoly_poly_eq_lem (by by_cases r : b κ = b k <;> simp_all)
          | matrix_linear_le_of_matrix_lem_2 => simp [hb] at this; omega
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g'.ht u z
          simp [hb] at this; omega).int
  let q := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans σ.rank)
  have : ∀ a, ∃ x ∈ M, (∀ z : H.wt a = 0, MatrixLinearNs44 H (Pi.single (q ⟨a, z⟩) 1) x) ∧ (H.wt a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ x = c • artin_galois_le_lem_2990 a) := fun a => by
    by_cases z : H.wt a = 0
    · obtain ⟨h, c⟩ := matrix_linear_exists_lem_16 σ (Pi.single (q ⟨a, z⟩) 1)
      exact ⟨h, hM ▸ .inl (.inl ⟨_, fun k => by rw [Pi.single_apply]; split_ifs <;> simp, c⟩), fun _ => c, fun u => (u z).elim⟩
    rcases (MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) σ a z trivial).lt_or_gt with p | p
    · obtain ⟨c, s, t⟩ := g'.poly_eq_lem_2 ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_neg, Units.val_one]; omega)
      exact ⟨_, hM ▸ .inr (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
    · obtain ⟨c, s, t⟩ := g.poly_eq_lem_2 ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_one]; omega)
      exact ⟨_, hM ▸ .inl (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
  choose x xM x0 x1 using this
  have xs : ∀ a, x a ∈ submoduleDef_222 H ℂ {H.wt a} := fun a => (em (H.wt a = 0)).elim (fun z i r => (x0 a z).1 i (z ▸ r)) fun z =>
    let ⟨_, _, t⟩ := x1 a z; t ▸ Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_206 rfl)
  have a0 : ∀ i {w y}, y ∈ submoduleDef_222 H ℂ {w} → w ≠ 0 → polynomial_rings_exists_lem_10 H i y = 0 := fun i w y u z => submodule_eq_zero_lem_20 u i i (by simpa using z.symm)
  have : ∀ a, ∃ ψ : IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ℂ, ψ (x a) ≠ 0 ∧ (∀ j, a ≠ j → ψ (x j) = 0) ∧ ∀ y, WittSubspaceNs628 M K y → ∃ z : ℤ, MatrixLinearNs1892 K 3 z ∧ ψ y = z := fun a => by
    by_cases z : H.wt a = 0
    · refine ⟨polynomial_rings_exists_lem_10 H (b (q ⟨a, z⟩)), by simp [(x0 a z).2, hb], fun j u => (em (H.wt j = 0)).elim (fun r => ?_) (a0 _ (xs j)), fun y u =>
        (it _ u).imp fun z r => ⟨r.1.trans ((sq K).ge.trans (Nat.pow_le_pow_right K0 (by omega))), r.2⟩⟩
      simp [(x0 j r).2, hb, u]
    obtain ⟨o, m, ν, c⟩ := σ.matrix_linear_exists_lem_1036 z
    obtain ⟨κ, r⟩ := Function.ne_iff.1 (show ν ≠ 0 from fun r => by simpa [r] using c.two)
    refine ⟨polynomial_rings_exists_lem_10 H (b κ) ∘ₗ (B H.L).flip (x o), ?_, fun j u => a0 _ (matrix_linear_exists_lem_472 (S'' := {H.wt j + H.wt o}) (submodule_eq_zero_lem_20 (xs j)) (xs o) (by
      rintro _ rfl _ rfl; rfl)) fun t => u (H.one _ _ (add_right_cancel (c.matrix_linear_eq_lem_3368.trans t.symm)) z), fun y u =>
        (it κ (op _ (xM o) u)).imp fun z r => ⟨r.1.trans (pow_three' K).ge, r.2⟩⟩
    obtain ⟨h, w⟩ := matrix_linear_exists_lem_16 σ ν
    obtain ⟨c1, s1, t1⟩ := x1 a z
    obtain ⟨c2, s2, t2⟩ := x1 o c.matrix_linear_ne_zero_lem_6
    simpa [t1, t2, matrix_eq_lem_1752 σ c w, w.2, hb, s1, s2, c.ne] using r
  choose ψ p1 p2 core_arithmetic_ne_zero_lem_70 using this
  choose v v1 v2 using fun a => core_arithmetic_ne_zero_lem_70 a _ ((WittSubspaceNs628.mvpoly_poly_eq_lem (xM a)).le K0)
  choose u u1 using fun i a j => core_arithmetic_ne_zero_lem_70 a _ (one_mul K ▸ op _ (xM j) (.mvpoly_poly_eq_lem (xM i)))
  refine ⟨x, ψ, v, u, fun a => ⟨xs a, fun z => p1 a (by simp [v2, z]), v1 a, fun j => ?_⟩, u1⟩
  split_ifs with r
  exacts [r ▸ v2 a, (p2 a j r).trans Int.cast_zero.symm]
theorem mvpoly_poly_deriv_eq_lem_24 (σ : Std H) (s : N ≤ R) (h : 99 ≤ R) : ∃ H' : ArtinGaloisNs1828 N l, H'.wt = H.wt ∧ Std H' ∧ Sc (CombinatoricsGraphNs618 R 4) H'.L ∧ ∃ β : CoreArithmeticNs1920 N ℂ, IsUnit β ∧
    β ∈ PolynomialRingsNs1658 H ℂ {0} ∧ ∀ x, β * ad H'.L ℂ x = ad H.L ℂ (β *ᵥ x) * β := by
  obtain ⟨x, ψ, v, u, p, q⟩ := MatrixLinearStruct10 σ
  have CoreArithmeticNs646 : ((∏ a, v a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (p a).2.1)
  obtain ⟨β, hβ⟩ : ∃ β : CoreArithmeticNs1920 N ℂ, ∀ a, βᵀ a = ((∏ a, v a : ℤ) : ℂ) • x a := ⟨(of fun a => _)ᵀ, fun _ => rfl⟩
  have ev : ∀ a y, ψ a (β *ᵥ y) = (∏ a, v a : ℤ) * v a * y a := fun a y => by
    rw [← vecMul_transpose, vecMul_eq_sum]
    simp only [map_sum, map_smul, row, hβ, (p a).2.2.2, smul_eq_mul]
    simp [mul_comm]
  have v0 : ∀ a, ((∏ a, v a : ℤ) * v a : ℂ) ≠ 0 := fun a => mul_ne_zero CoreArithmeticNs646 (Int.cast_ne_zero.2 (p a).2.1)
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun y z t => funext fun a => mul_left_cancel₀ (v0 a) (by rw [← ev, ← ev, t])
  have sh : β ∈ PolynomialRingsNs1658 H ℂ {0} := fun i j t => (congrFun (hβ j) i).trans (mul_eq_zero_of_right _ ((p j).1 i fun r => t (sub_eq_zero.2 r)))
  obtain ⟨L, e, hm⟩ := CoreArithmeticNs1734.M.artin_galois_eq_of_matrix_lem_34 (L := H.L) un (c := fun i => of fun a j => u i a j * ∏ t ∈ Finset.univ.erase a, v t) fun i =>
    Matrix.ext fun a j => by
      obtain ⟨y, t⟩ := mulVec_surjective_iff_isUnit.2 un (B H.L (βᵀ i) (βᵀ j))
      refine Eq.trans (congrFun (congrArg β.mulVec (funext fun k => mul_left_cancel₀ (v0 k) ?_)) a) (congrFun t a)
      rw [← ev k y, t, hβ, hβ, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, (q i k j).2]
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, ← Finset.mul_prod_erase _ v (Finset.mem_univ k), smul_eq_mul, Int.cast_mul]
      ring
  obtain ⟨β', core_arithmetic_le_lem_4728⟩ := un.exists_right_inv
  have E : ∀ i, (Int.castRingHom ℂ).mapMatrix (L.c i) = β' * (ad H.L ℂ (βᵀ i) * β) := fun i => by
    rw [← CoreArithmeticNs1734.M.matrix_exists_lem_136, show βᵀ i = β *ᵥ Pi.single i 1 from (mulVec_single_one β i).symm, ← hm, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, one_mul]
  have xs : ∀ i, βᵀ i ∈ submoduleDef_222 H ℂ {H.wt i} := fun i => hβ i ▸ Submodule.smul_mem _ _ (p i).1
  have h_step_hyp_1910 : β' ∈ PolynomialRingsNs1658 H ℂ {0} := fun i j t => MatrixLinearNs2.CombinatoricsGraphNs4.core_arithmetic_eq_lem_90 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) core_arithmetic_le_lem_4728 i j (sub_ne_zero.1 t)
  refine ⟨⟨L, H.wt, fun i j k t => by_contra fun r => t (Int.cast_eq_zero.1 ((congrFun₂ (E i) k j).trans (matrix_abs_lt_lem_56 (S'' := {H.wt i}) h_step_hyp_1910
    (matrix_abs_lt_lem_56 (S'' := {H.wt i}) (submodule_eq_zero_lem_20 (xs i)) sh (by simp)) (by simp) k j fun o => r (sub_eq_iff_eq_add.1 o)))), H.one, fun i j t =>
      Submodule.mem_span_singleton.2 ⟨L.c i j j, funext fun a => ?_⟩⟩, rfl, ⟨fun z => ?_, fun i t => CoreArithmeticNs1734.M.core_arithmetic_lt_lem_20 ?_, σ.base, σ.rank⟩,
    ⟨s.trans (core_arithmetic_le_lem_5336 h), fun i a j => ?_⟩, β, un, sh, hm⟩
  · have c : βᵀ i ∈ IsMatrixLinearExistsPred476 H := fun a r => xs i a (t ▸ r)
    have := congrFun₂ (E i) a j
    rw [matrix_mem_lem_184 c, ← matrix_linear_eq_lem_10736.2 fun a b r => matrix_linear_eq_zero_lem_194 σ c (sub_eq_zero.1 (not_not.1 (mt (sh a b) r))).symm, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, one_mul] at this
    by_cases r : a = j
    · simp [r, CoreArithmeticNs1734.M.matrix_exists_lem_136]
    · simp [r, CoreArithmeticNs1734.M.matrix_exists_lem_136, show L.c i a j = 0 from Int.cast_eq_zero.1 (this.trans (diagonal_apply_ne _ r))]
  · have := congrArg det (CoreArithmeticNs1734.M.artin_galois_eq_lem_6246 un hm)
    rw [det_mul, det_mul, det_transpose, show matrix_linear_mem_lem_2370 L ℂ = (Rat.castHom ℂ).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) from Matrix.ext fun _ _ => by simp [matrix_linear_mem_lem_2370],
      ← RingHom.map_det, show (matrix_linear_mem_lem_2370 L ℚ).det = 0 from z, map_zero] at this
    have d := ((isUnit_iff_isUnit_det _).1 un).ne_zero
    exact mul_ne_zero (mul_ne_zero d (det_le_lem_16 σ)) d this.symm
  · have c : βᵀ i = β i i • artin_galois_le_lem_2990 i := funext fun a => (em (a = i)).elim (fun r => by simp [r]) fun r => by
      simpa [r] using xs i a fun o => r (H.one i a (Eq.symm o) t).symm
    have := (SemiconjBy.pow_right (hm (Pi.single i 1)) 3).eq
    rw [mulVec_single_one, show β.col i = _ from c, matrix_linear_eq_zero_lem_1314, smul_pow, (convexMeasureDef_464 σ).1.convexMeasureDef_696 i t, smul_zero, zero_mul, un.mul_right_eq_zero,
      CoreArithmeticNs1734.M.matrix_exists_lem_136] at this
    rw [map_pow, map_zero, ← this, CoreArithmeticNs1734.M.matrix_exists_lem_136]; rfl
  · have K : (2 * 4 ^ N) ^ N ≤ CombinatoricsGraphNs618 R 2 ^ 2 := by
      rw [CombinatoricsGraphNs618, ← pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)).trans (pow_succ' R N).ge) N).trans
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have c : (Finset.univ.erase a).card ≤ R := (Finset.card_le_univ _).trans (by simpa using s)
    rw [Int.abs_eq_natAbs, Int.ofNat_le, show L.c i a j = _ from congrFun₂ (congrFun e i) a j]
    exact le_trans ((q i a j).1.mul (mvpoly_poly_matrix_le_lem_10 fun t => (p t).2.2.1)) ((Nat.pow_le_pow_left K _).trans ((pow_mul _ _ _).ge.trans
      (matrix_linear_le_lem_1564 (e := 2) h (by nlinarith))))

end PureShimuraBounds.MatrixLinearNs1452
