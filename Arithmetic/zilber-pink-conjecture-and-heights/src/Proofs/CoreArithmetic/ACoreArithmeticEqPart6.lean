import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.MatrixLinear.PureShimuraPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix Finset Polynomial PureShimura.L
variable {n c : ℕ} {L : MatrixMatrixSumStruct n} {F F' : Type} [Field F] [Field F'] {A κ Y Z : CoreArithmeticNs1920 n F}
theorem core_arithmetic_eq_lem_20736 {R : Type} [CommRing R] [Algebra R F] {b : F} (h : A * Y = b • Y) (P : R[X]) : aeval A P * Y = aeval b P • Y := by
  have k : ∀ m : ℕ, A ^ m * Y = b ^ m • Y := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add, map_add, add_mul, a, b, add_smul]
  | monomial m a => rw [aeval_monomial, aeval_monomial, mul_assoc, k, ← Algebra.smul_def, ← Algebra.smul_def, smul_assoc]
theorem core_arithmetic_lt_lem_234 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {b : F} (l : ∀ i j, v (A i j) < v b)
    (h : A * Y = b • Y) : Y = 0 := Matrix.ext fun i j => by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨a, m⟩ := Finite.exists_max fun a => v (Y a j)
  by_contra z
  have p : 0 < v (Y a j) := (v.pos_iff.2 z).trans_le (m i)
  have := v.map_sum_lt (s := univ) (f := fun k => A a k * Y k j) (mul_pos (zero_le'.trans_lt (l i j)) p).ne' fun k _ =>
    (map_mul v _ _).trans_lt ((mul_le_mul_of_nonneg_left (m k) zero_le').trans_lt (mul_lt_mul_of_pos_right (l a k) p))
  rw [← mul_apply, h, ← map_mul] at this
  exact lt_irrefl _ this
def ArtinGaloisNs846 (S : Subring F) (A : CoreArithmeticNs1920 n F) : Prop := ∀ i j, A i j ∈ S
theorem ArtinGaloisNs846.mul {S : Subring F} (h : ArtinGaloisNs846 S A) (h' : ArtinGaloisNs846 S Y) : ArtinGaloisNs846 S (A * Y) := fun i j =>
  mul_apply (M := A) ▸ sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem ArtinGaloisNs846.mvpoly_poly_supp_le_lem_98 {S : Subring F} (h : ArtinGaloisNs846 S A) (P : ℤ[X]) : ArtinGaloisNs846 S (aeval A P) := fun i j => by
  rw [show A = S.subtype.mapMatrix.toIntAlgHom (of fun i j => ⟨_, h i j⟩) from rfl, aeval_algHom_apply]
  exact Subtype.prop _
theorem matrix_eq_lem_1566 {S : Subring F} {x : IsPolynomialRingsEqPred490 n F} (h : ∀ a, x a ∈ S) : ArtinGaloisNs846 S (ad L F x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun a _ => mul_mem (h a) (intCast_mem S _)
structure PolynomialRingsNs1156 {ι : Type} (A : CoreArithmeticNs1920 n F) (S : Finset ι) (l : ι → F) (E : ι → CoreArithmeticNs1920 n F) : Prop where
  inj : Function.Injective l
  sum : ∑ i ∈ S, E i = 1
  le : ∀ i, A * E i = l i • E i
  sum_le_lem_556 : ∀ i, E i * A = l i • E i
namespace PolynomialRingsNs1156
variable {ι : Type} {S : Finset ι} {l : ι → F} {E : ι → CoreArithmeticNs1920 n F} (H : PolynomialRingsNs1156 A S l E) {i j : ι}
include H
theorem matrix_linear_eq_zero_lem_1342 (k : κ * A = A * κ) (ne : i ≠ j) : E i * κ * E j = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (H.inj.ne ne))
  rw [sub_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← H.sum_le_lem_556, ← mul_smul_comm, ← H.le, mul_assoc _ A, ← k, ← mul_assoc, ← mul_assoc,
    sub_self]
theorem ext (h : ∀ i ∈ S, Y * E i = Z * E i) : Y = Z := by
  rw [← mul_one Y, ← mul_one Z, ← H.sum, mul_sum, mul_sum, sum_congr rfl h]
theorem matrix_linear_mem_lem_14 (k : κ * A = A * κ) (i) : κ * E i = E i * κ := by
  rw [← one_mul (κ * _), ← mul_one (_ * κ), ← H.sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | z
  · rw [mul_assoc]
  · rw [← mul_assoc, H.matrix_linear_eq_zero_lem_1342 k z, H.matrix_linear_eq_zero_lem_1342 k z.symm]
theorem combinatorics_graph_ne_zero_of_sum_lem (ne : i ≠ j) : E i * E j = 0 := by simpa using H.matrix_linear_eq_zero_lem_1342 (κ := 1) (by simp) ne
theorem core_arithmetic_eq_zero_lem_8 (m : i ∉ S) : E i = 0 := H.ext fun j u => by rw [H.combinatorics_graph_ne_zero_of_sum_lem (ne_of_mem_of_not_mem u m).symm, zero_mul]
theorem finrank_submodule_matrix_exists_lem (i) : E i * E i = E i := by
  conv_rhs => rw [← mul_one (E i), ← H.sum, mul_sum]
  exact (sum_eq_single i (fun j _ z => H.combinatorics_graph_ne_zero_of_sum_lem z.symm) fun m => by rw [H.core_arithmetic_eq_zero_lem_8 m, zero_mul]).symm
end PolynomialRingsNs1156
abbrev I (c : ℕ) : Finset ℤ := Icc (-(c : ℤ)) c
theorem core_arithmetic_ne_lem_176 : 0 ∈ I c := mem_Icc.2 ⟨by omega, by omega⟩
theorem core_arithmetic_dvd_lem_180 {i j : ℤ} (a : i ∈ I c) (b : j ∈ I c) (ne : i ≠ j) : i - j ∣ ((2 * c).factorial : ℕ) := by
  rw [mem_Icc] at a b
  exact Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
structure CoreArithmeticNs1612 (L : MatrixMatrixSumStruct n) (c : ℕ) (h : IsPolynomialRingsEqPred490 n F) (E : ℤ → CoreArithmeticNs1920 n F) : Prop extends PolynomialRingsNs1156 (ad L F h) (I c) Int.cast E where
  rk : ∀ i ≠ 0, ∀ a b a' b', E i a b * E i a' b' = E i a b' * E i a' b
  matrixLinearDef_184 : ∀ a, ad L F ((E 0)ᵀ a) * E 0 = 0
variable [CharZero F] [CharZero F'] {h h' x : IsPolynomialRingsEqPred490 n F} {E E' : ℤ → CoreArithmeticNs1920 n F} {i : ℤ}
theorem matrix_iff_lem_146 (f : F →+* F') : CoreArithmeticNs1612 L c (f ∘ h) (fun i => f.mapMatrix (E i)) ↔ CoreArithmeticNs1612 L c h E := by
  have a : ∀ x, ad L F' (f ∘ x) = f.mapMatrix (ad L F x) := fun x => by ext; simp [ad, Matrix.sum_apply]
  have j : Function.Injective (f.mapMatrix : CoreArithmeticNs1920 n F → _) := Matrix.map_injective f.injective
  have s : ∀ (i : ℤ) (Y : CoreArithmeticNs1920 n F), f.mapMatrix ((i : F) • Y) = (i : F') • f.mapMatrix Y := fun i Y => by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  refine ⟨fun H => ⟨⟨Int.cast_injective, j ?_, fun i => j ?_, fun i => j ?_⟩, fun i z a b a' b' => f.injective ?_, fun b => j ?_⟩,
    fun H => ⟨⟨Int.cast_injective, ?_, fun i => ?_, fun i => ?_⟩, fun i z a b a' b' => ?_, fun b => ?_⟩⟩
  · rw [map_sum, H.sum, map_one]
  · rw [map_mul, ← a, s, H.le]
  · rw [map_mul, ← a, s, H.sum_le_lem_556]
  · rw [map_mul, map_mul]; exact H.rk i z a b a' b'
  · rw [map_mul, ← a, map_zero]; exact H.matrixLinearDef_184 b
  · rw [← map_sum, H.sum, map_one]
  · rw [a, ← map_mul, H.le, s]
  · rw [a, ← map_mul, H.sum_le_lem_556, s]
  · exact (map_mul f _ _).symm.trans ((congrArg f (H.rk i z a b a' b')).trans (map_mul f _ _))
  · exact (congrArg (· * _) (a ((E 0)ᵀ b))).trans (by rw [← map_mul, H.matrixLinearDef_184, map_zero])
namespace CoreArithmeticNs1612
variable (H : CoreArithmeticNs1612 L c h E)
include H
theorem sum_ne_zero_lem_32 (x : IsPolynomialRingsEqPred490 n F) : ad L F (E 0 *ᵥ x) * E 0 = 0 := by
  rw [show E 0 *ᵥ x = ∑ a, x a • (E 0)ᵀ a from funext fun i => by simp [mulVec, dotProduct, mul_comm, Finset.sum_apply], sum_mem_lem_2116, sum_mul]
  exact sum_eq_zero fun a _ => by rw [matrix_linear_eq_zero_lem_1314, smul_mul_assoc, H.matrixLinearDef_184, smul_zero]
theorem polynomial_rings_exists_lem (e : ∀ i ≠ 0, E i *ᵥ x = 0) : E 0 *ᵥ x = x := by
  conv_rhs => rw [← one_mulVec x, ← H.sum, sum_mulVec]
  exact (sum_eq_single_of_mem 0 core_arithmetic_ne_lem_176 fun j _ z => e j z).symm
theorem self : E 0 *ᵥ h = h := H.polynomial_rings_exists_lem fun i z => (smul_eq_zero.1 (show (i : F) • E i *ᵥ h = 0 by
  rw [← smul_mulVec, ← H.sum_le_lem_556, ← mulVec_mulVec, show ad L F h *ᵥ h = 0 from funext fun a => CharZero.eq_neg_self_iff.1
    (congrFun (matrix_eq_lem_1910 h h) a), mulVec_zero])).resolve_left (Int.cast_ne_zero.2 z)
theorem cen (x : IsPolynomialRingsEqPred490 n F) : ad L F (E 0 *ᵥ x) * ad L F h = ad L F h * ad L F (E 0 *ᵥ x) := by
  rw [← sub_eq_zero, ← matrix_linear_eq_lem_4996, ← H.self, mulVec_mulVec, H.sum_ne_zero_lem_32, zero_mulVec, sum_eq_zero_lem_176]
theorem matrix_eq_lem_1402 (k : κ * ad L F h = ad L F h * κ) (z : i ≠ 0) : κ * E i = (E i * κ).trace • E i := by
  rw [← H.finrank_submodule_matrix_exists_lem i, ← mul_assoc, H.matrix_linear_mem_lem_14 k, H.finrank_submodule_matrix_exists_lem]
  ext a d
  simp only [mul_apply, trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by linear_combination κ b' b * H.rk i z a b' b d
theorem suppCoeffDef (z : i ≠ 0) : ∃ u v, E i = vecMulVec u v := by
  by_cases e : ∃ a b, E i a b ≠ 0
  · obtain ⟨a, b, e⟩ := e
    exact ⟨fun a' => E i a' b / E i a b, E i a, Matrix.ext fun a' b' => by
      rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff e, H.rk i z]⟩
  · exact ⟨0, 0, Matrix.ext fun a b => by simpa using not_not.1 (not_exists.1 (not_exists.1 e a) b)⟩
theorem IsConvexMeasureLtPred44 (H' : CoreArithmeticNs1612 L c h' E') (e : E' 0 = E 0) (i) : ∃ u ∈ I c, ad L F h' * E i = (u : F) • E i := by
  have s := H'.self
  rw [e] at s
  rcases eq_or_ne i 0 with rfl | z
  · exact ⟨0, core_arithmetic_ne_lem_176, by rw [← s, H.sum_ne_zero_lem_32, Int.cast_zero, zero_smul]⟩
  by_cases o : E i = 0
  · exact ⟨0, core_arithmetic_ne_lem_176, by rw [o, mul_zero, smul_zero]⟩
  have t := H.matrix_eq_lem_1402 (H.cen h') z
  rw [s] at t
  obtain ⟨j, m, w⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j ∈ I c, E' j * E i ≠ 0 by rwa [← sum_mul, H'.sum, one_mul])
  refine ⟨j, m, t.trans (congrArg (· • _) (smul_left_injective F w ?_))⟩
  change _ • _ = _ • _
  rw [← mul_smul_comm, ← t, ← mul_assoc, H'.sum_le_lem_556, smul_mul_assoc]
theorem conj {g g' : CoreArithmeticNs1920 n F} (a : MatrixLinearNs2814 L g) (e : g' * g = 1) : CoreArithmeticNs1612 L c (g *ᵥ h) fun i => g * E i * g' := by
  have e' := mul_eq_one_comm.1 e
  have k : ∀ x, ad L F (g *ᵥ x) = g * ad L F x * g' := fun x => by rw [a, mul_assoc, e', mul_one]
  have m : ∀ Y Z, g * Y * g' * (g * Z * g') = g * (Y * Z) * g' := fun Y Z => by
    rw [mul_assoc g Z, ← mul_assoc, mul_assoc _ g', e, mul_one, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨⟨H.inj, by rw [← sum_mul, ← mul_sum, H.sum, mul_one, e'], fun i => by rw [k, m, H.le, mul_smul_comm, smul_mul_assoc],
    fun i => by rw [k, m, H.sum_le_lem_556, mul_smul_comm, smul_mul_assoc]⟩, fun i z a b a' b' => ?_, fun b => ?_⟩
  · obtain ⟨u, v, t⟩ := H.suppCoeffDef z
    simp only [t, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]
    ring
  · rw [show (g * E 0 * g')ᵀ b = g *ᵥ E 0 *ᵥ g'ᵀ b by rw [mulVec_mulVec]; rfl, k, m, H.sum_ne_zero_lem_32, mul_zero, zero_mul]
theorem sum_prop_of_coeff_lem : aeval (ad L F h) (∏ i ∈ I c, (X - C i : ℤ[X])) = 0 := H.ext fun i m => by
  rw [core_arithmetic_eq_lem_20736 (H.le i), map_prod, prod_eq_zero m (by simp), zero_smul, zero_mul]
theorem convex_measure_mem_lem_12 {S : Subring F} (u : ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → (k : F)⁻¹ ∈ S) (a : ∀ a, h a ∈ S) (i) : ArtinGaloisNs846 S (E i) := by
  by_cases m : i ∈ I c
  swap
  · exact fun a b => by rw [H.core_arithmetic_eq_zero_lem_8 m]; exact zero_mem _
  have : E i = (∏ j ∈ (I c).erase i, ((i - j : ℤ) : F)⁻¹) • aeval (ad L F h) (∏ j ∈ (I c).erase i, (X - C j : ℤ[X])) :=
    H.ext fun j m' => by
      rw [smul_mul_assoc, core_arithmetic_eq_lem_20736 (H.le j), map_prod, smul_smul]
      rcases eq_or_ne j i with rfl | z
      · rw [H.finrank_submodule_matrix_exists_lem, ← prod_mul_distrib, prod_eq_one fun k o => ?_, one_smul]
        simpa using inv_mul_cancel₀ (sub_ne_zero.2 (H.inj.ne (ne_of_mem_erase o).symm))
      · rw [H.combinatorics_graph_ne_zero_of_sum_lem z.symm, prod_eq_zero (f := fun k => aeval _ _) (mem_erase.2 ⟨z, m'⟩) (by simp), mul_zero, zero_smul]
  rw [this]
  exact fun a' b => mul_mem (prod_mem fun j o => u _ (core_arithmetic_dvd_lem_180 m (mem_of_mem_erase o) (ne_of_mem_erase o).symm)) ((matrix_eq_lem_1566 a).mvpoly_poly_supp_le_lem_98 _ a' b)
section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem artin_galois_le_lem_1308 (k : κ * ad L F h = ad L F h * κ) (z : i ≠ 0) (a : ArtinGaloisNs846 v.integer κ) : v (E i * κ).trace ≤ 1 := not_lt.1 fun l => by
  rw [core_arithmetic_lt_lem_234 v (fun a' b => lt_of_le_of_lt (a a' b) l) (H.matrix_eq_lem_1402 k z), zero_mul, trace_zero, map_zero] at l
  exact not_lt_zero' l
theorem int (d : v ((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) = 1) (a : ArtinGaloisNs846 v.integer (E 0)) (b) : h b ∈ v.integer := by
  have k : ∀ b, (matrix_linear_mem_lem_2370 L F *ᵥ h) b ∈ v.integer := fun b => by
    have o : ∀ i ≠ 0, (E i *ᵥ Pi.single b 1) ⬝ᵥ matrix_linear_mem_lem_2370 L F *ᵥ h = 0 := fun i z => (smul_eq_zero.1 (by
      rw [← smul_dotProduct, ← smul_mulVec, ← H.le, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996, sub_mul, trace_sub, trace_mul_cycle,
        trace_mul_cycle, sub_self])).resolve_left (Int.cast_ne_zero.2 z : (i : F) ≠ 0)
    rw [← single_one_dotProduct b (matrix_linear_mem_lem_2370 L F *ᵥ h), ← one_mulVec (Pi.single b 1), ← H.sum, sum_mulVec, sum_dotProduct,
      sum_eq_single_of_mem 0 core_arithmetic_ne_lem_176 fun j _ z => o j z, matrix_linear_eq_lem_12614, trace_mul_comm, ← one_mul (ad L F h), ← H.sum, sum_mul, sum_mul, trace_sum]
    refine sum_mem fun i _ => ?_
    rw [H.sum_le_lem_556, smul_mul_assoc, trace_smul]
    rcases eq_or_ne i 0 with rfl | z
    · rw [Int.cast_zero, zero_smul]; exact zero_mem _
    exact mul_mem (intCast_mem _ _) (H.artin_galois_le_lem_1308 v (H.cen _) z (matrix_eq_lem_1566 fun a' => by rw [mulVec_single_one]; exact a a' b))
  have e := congrArg (fun M => ((Int.castRingHom F).mapMatrix M *ᵥ h) b) (adjugate_mul (matrix_linear_mem_lem_2370 L ℤ))
  simp only [map_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, ← mulVec_mulVec, Pi.smul_apply] at e
  have : ((matrix_linear_mem_lem_2370 L ℤ).det • h b) ∈ v.integer := by
    rw [← e, mulVec, dotProduct]
    exact sum_mem fun j _ => mul_mem (intCast_mem v.integer (adjugate (matrix_linear_mem_lem_2370 L ℤ) b j)) (k j)
  rwa [Valuation.mem_integer_iff, zsmul_eq_mul, map_mul, d, one_mul] at this
theorem convex_measure_eq_lem_4656 (H' : CoreArithmeticNs1612 L c h' E') (e : E' 0 = E 0) (u : ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → v k = 1)
    (l : ∀ a, v (h' a - h a) < 1) : ad L F h' = ad L F h := H.ext fun i m => by
  obtain ⟨j, m', t⟩ := H.IsConvexMeasureLtPred44 H' e i
  rcases eq_or_ne j i with rfl | z
  · rw [t, H.le]
  rw [core_arithmetic_lt_lem_234 v (A := ad L F (h' - h)) (b := (j - i : ℤ)) (Y := E i) (fun a b => ?_) (by
    rw [matrix_linear_eq_lem_7996, sub_mul, t, H.le, Int.cast_sub, sub_smul]), mul_zero, mul_zero]
  rw [u _ (core_arithmetic_dvd_lem_180 m' m z), ad, Matrix.sum_apply]
  exact v.map_sum_lt one_ne_zero fun k _ => (map_mul v _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le' (l k) (intCast_mem v.integer _))
theorem tensor_liouville_prop_lem_2 {κ' : CoreArithmeticNs1920 n F} (k : κ * ad L F h = ad L F h * κ) (e : κ' * κ = 1) (a : ArtinGaloisNs846 v.integer κ) (a' : ArtinGaloisNs846 v.integer κ')
    (z : κ * E 0 = E 0) : ∃ u : ℤ → F, u 0 = 1 ∧ ∀ i, v (u i) = 1 ∧ κ * E i = u i • E i := by
  have : ∀ i, ∃ u : F, (i = 0 → u = 1) ∧ v u = 1 ∧ κ * E i = u • E i := fun i => by
    rcases eq_or_ne i 0 with rfl | z'
    · exact ⟨1, fun _ => rfl, map_one v, by rw [z, one_smul]⟩
    by_cases o : E i = 0
    · exact ⟨1, fun _ => rfl, map_one v, by rw [o, mul_zero, smul_zero]⟩
    have t := H.matrix_eq_lem_1402 k z'
    refine ⟨_, fun y => absurd y z', (H.artin_galois_le_lem_1308 v k z' a).antisymm (not_lt.1 fun l => o (core_arithmetic_lt_lem_234 v
      (A := (E i * κ).trace • κ') (b := 1) (fun b b' => ?_) ?_)), t⟩
    · rw [map_one]
      exact (map_mul v _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le' l (a' b b'))
    · rw [smul_mul_assoc, ← mul_smul_comm, ← t, ← mul_assoc, e, one_mul, one_smul]
  choose u h0 h1 using this
  exact ⟨u, h0 0 rfl, h1⟩
end
theorem matrix_eq_lem_1490 {g : CoreArithmeticNs1920 n F} {s : ℤ → F} (e : ∀ i, g * E i = s i • E i) (s0 : s 0 = 1) (inj : Function.Injective s)
    (ne : ∀ i ≠ 0, ∀ m, 0 < m → s i ^ m ≠ 1) : (∀ m, 0 < m → ∀ a b, g ^ m *ᵥ a = a → g ^ m *ᵥ b = b → ad L F a *ᵥ b = 0) ∧
      (g - 1).rank ≤ (minpoly F g).natDegree - 1 := by
  classical
  have k : Commute g (ad L F h) := H.ext fun i _ => by
    rw [mul_assoc, mul_assoc, H.le, e, mul_smul_comm, mul_smul_comm, H.le, e, smul_comm]
  have f : ∀ m, 0 < m → ∀ a, g ^ m *ᵥ a = a → E 0 *ᵥ a = a := fun m m0 a t => H.polynomial_rings_exists_lem fun i z => by
    have := core_arithmetic_eq_lem_20736 (e i) (X ^ m : ℤ[X])
    rw [map_pow, map_pow, aeval_X, aeval_X, H.matrix_linear_mem_lem_14 (k.pow_left m)] at this
    refine (smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (ne i z m m0))
    rw [sub_smul, ← smul_mulVec, ← this, ← mulVec_mulVec, t, one_smul, sub_self]
  refine ⟨fun m m0 a b u v => by rw [← f m m0 a u, ← f m m0 b v, mulVec_mulVec, H.sum_ne_zero_lem_32, zero_mulVec], ?_⟩
  let T := (I c).filter fun i => E i ≠ 0
  have r : (g - 1).rank ≤ (T.erase 0).card := by
    choose! u w t using fun i (z : i ≠ 0) => H.suppCoeffDef z
    rw [show g - 1 = ∑ i ∈ I c, (g - 1) * E i by rw [← mul_sum, H.sum, mul_one],
      ← sum_subset ((erase_subset 0 T).trans (filter_subset _ _)) fun i m o => ?_,
      show ∑ i ∈ T.erase 0, (g - 1) * E i = (of fun a (i : T.erase 0) => (s i - 1) * u i a) * of fun (i : T.erase 0) b => w i b from ?_]
    · exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe _))
    · ext a b
      rw [mul_apply, Matrix.sum_apply, ← sum_coe_sort]
      exact sum_congr rfl fun i _ => by
        rw [sub_mul, e, one_mul, t i (ne_of_mem_erase i.2)]; simp [vecMulVec_apply]; ring
    · rcases eq_or_ne i 0 with rfl | z
      · rw [sub_mul, e, s0, one_smul, one_mul, sub_self]
      · rw [not_not.1 fun y => o (mem_erase.2 ⟨z, mem_filter.2 ⟨m, y⟩⟩), mul_zero]
  have d : T.card ≤ (minpoly F g).natDegree := by
    rw [← card_image_of_injective T inj]
    refine card_le_degree_of_subset_roots fun b m => ?_
    obtain ⟨i, m', rfl⟩ := mem_image.1 (show b ∈ image s T from m)
    have := core_arithmetic_eq_lem_20736 (e i) (minpoly F g)
    rw [minpoly.aeval, zero_mul, coe_aeval_eq_eval] at this
    exact (mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral g))).2
      ((smul_eq_zero.1 this.symm).resolve_right (mem_filter.1 m').2)
  by_cases z : 0 ∈ T
  · rw [card_erase_of_mem z] at r
    omega
  have o : h = 0 := by rw [← H.self, not_not.1 fun y => z (mem_filter.2 ⟨core_arithmetic_ne_lem_176, y⟩), zero_mulVec]
  rw [eq_empty_of_forall_notMem (s := T.erase 0) fun i m => (mem_filter.1 (mem_of_mem_erase m)).2 ((smul_eq_zero.1 (by
    rw [← H.le, o, sum_eq_zero_lem_176, zero_mul])).resolve_left (Int.cast_ne_zero.2 (ne_of_mem_erase m) : (i : F) ≠ 0))] at r
  exact r.trans (Nat.zero_le _)
end CoreArithmeticNs1612

end PureShimura.CoreArithmeticNs1734.A
