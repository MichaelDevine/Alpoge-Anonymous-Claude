import Proofs.ArtinGalois.ArtinGaloisNs678FinPlaceIdeal
import Proofs.MatrixLinear.AbMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Finset
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (core_arithmetic_eq_lem_218)
open PolynomialRingsNs606 (ArtinGaloisNs2372 matrixDef_514 matrix_linear_eq_lem_11738 coreArithmeticDef_62)
open CoreArithmeticNs2568 (CoreArithmeticInjNs2 MatrixLinearNs1452 PolynomialRingsNs2040 convexMeasureDef_662 submoduleZmodDef_2)
open CoreArithmeticNs2568.Ab (MatrixLinearNs1216)
open A (norm_iff_lem_82 norm_le_lem_68 norm_le_lem_690 matrix_le_lem_102 core_arithmetic_mem_lem_4 det_norm_iff_lem)
open ArtinGaloisNs678 (sum_eq_lem_1310 norm_le_lem_902 norm_le_lem_736 tensor_liouville_eq_lem_620)
section
variable {n l : ℕ} [Fact l.Prime] {u x : PolynomialRingsNs2040 n l} {α β : MatrixLinearNs1452 n} {q M : ℕ}
variable (n l) in
def MatrixLinearNs770 : Subgroup (PolynomialRingsNs2040 n l) := (core_arithmetic_mem_lem_4 n l).toSubmonoid.units
theorem IsCoreArithmeticLePred110 : x ∈ MatrixLinearNs770 n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def MatrixLinearNs1492 (u : PolynomialRingsNs2040 n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem sum_ne_zero_of_abs_lem (h : ‖x.1 - 1‖ < 1) : x ∈ MatrixLinearNs770 n l := let ⟨_, a, b, c⟩ := core_arithmetic_prop_lem_1014 h; IsCoreArithmeticLePred110.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem prime_norm_le_lem_22 (h : MatrixLinearNs1492 u) {X : CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem core_arithmetic_mem_of_norm_lem_2 (h : MatrixLinearNs1492 u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ MatrixLinearNs770 n l := sum_ne_zero_of_abs_lem (by
  have := (prime_norm_le_lem_22 h ((e.trans (norm_le_lem_902 d)).trans_eq (pow_succ _ _))).trans_lt matrixDef_4
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem coreArithmeticDef_26 {y : PolynomialRingsNs2040 n l} (h : x ∈ MatrixLinearNs770 n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (matrixLinearDef_216 (IsCoreArithmeticLePred110.1 h).2 _).trans e
theorem norm_le_lem_256 {y : PolynomialRingsNs2040 n l} (h : x ∈ MatrixLinearNs770 n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (norm_sum_eq_lem_28 (IsCoreArithmeticLePred110.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem norm_eq_lem_214 (c : ℕ) (X : CoreArithmeticNs1920 n ℚ) : ‖(core_arithmetic_eq_lem_218 ((c : ℚ) • X) : CoreArithmeticNs1920 n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(core_arithmetic_eq_lem_218 X : CoreArithmeticNs1920 n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (coeff_deg_sum_mem_lem ℚ_[l]) _ _)
theorem norm_le_lem_516 (α : MatrixLinearNs1452 n) (X : CoreArithmeticNs1920 n ℚ) : core_arithmetic_eq_lem_218 (α⁻¹.1 * X * α.1) = (convexMeasureDef_662 l α)⁻¹.1 * core_arithmetic_eq_lem_218 X * (convexMeasureDef_662 l α).1 :=
  (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (convexMeasureDef_662 l α).1) (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) α⁻¹.1 X))
theorem euclid_norm_eq_lem_8 {A : CoreArithmeticNs1920 n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • matrixMatrixDef_106 A) (d : ¬ l ∣ q) : ‖(convexMeasureDef_662 l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := norm_eq_lem_214 (l := l) q (α.1 - 1)
  rw [e, norm_eq_lem_214, ArtinGaloisNs678.fin_place_ideal_val_le_lem_4 d, one_mul] at this
  rw [show (convexMeasureDef_662 l α).1 - 1 = core_arithmetic_eq_lem_218 (α.1 - 1) from ((map_sub (coeff_deg_sum_mem_lem ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (sum_eq_lem_1310 A)
theorem core_arithmetic_mem_lem_640 (h : CoreArithmeticNs3878 q α.1) (d : ¬ l ∣ q) : convexMeasureDef_662 l α ∈ MatrixLinearNs770 n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := sum_eq_lem_1310 (l := l) A
  have b' := sum_eq_lem_1310 (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, norm_eq_lem_214, ArtinGaloisNs678.fin_place_ideal_val_le_lem_4 d, one_mul] at a' b'
  exact IsCoreArithmeticLePred110.2 ⟨a', b'⟩
theorem matrix_linear_eq_lem_7024 (h : CoreArithmeticNs3878 q α.1) (h' : CoreArithmeticNs3878 M β.1) : CoreArithmeticNs3878 (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : CoreArithmeticNs1920 n ℤ, matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := map_mul (IsAbsPropPred2 ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem matrix_exists_of_norm_lem {X : CoreArithmeticNs1920 n ℚ} (h : ∀ l : CoreArithmeticInjNs2, ‖(core_arithmetic_eq_lem_218 X : CoreArithmeticNs1920 n ℚ_[l])‖ ≤ 1) : ∃ A, matrixMatrixDef_106 A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (CoreArithmeticNs2568.CombinatoricsGraphNs184.prime_coprime_eq_lem_6 ((norm_le_lem_1184 zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem matrix_linear_eq_of_matrix_lem_356 {p : ℕ} {w : ℕ → matrixLinearDef_768 n} {W W' : CoreArithmeticNs1920 n ℚ_[l]} (h : PolynomialRingsNs402 p w W) (h' : PolynomialRingsNs402 p w W') (pp : p.Prime) (core_arithmetic_ne_zero_lem_70 : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (matrixLinearDef_60 (l := l) 1 e).exists
    have lv := ArtinGaloisNs678.norm_abs_le_lem_8 pp core_arithmetic_ne_zero_lem_70 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w (3 * l ^ j)).1))]
    exact ((matrix_le_lem_102 ((norm_iff_lem_82 (norm_nonneg _)).1 (h _ lv)) ((norm_iff_lem_82 (norm_nonneg _)).1 (h' _ lv))).trans (norm_le_lem_902 (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem core_arithmetic_eq_of_prime_lem_4 {l : CoreArithmeticInjNs2} {T : Finset CoreArithmeticInjNs2} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (MatrixLinearNs1452 n)) (u : ∀ l : CoreArithmeticInjNs2, PolynomialRingsNs2040 n l) (T : Finset CoreArithmeticInjNs2)
theorem core_arithmetic_exists_of_log_surj_lem (h : ∀ l ∈ T, MatrixLinearNs1492 (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * convexMeasureDef_662 l α ∈ MatrixLinearNs770 n l ∧
      ∀ l' : CoreArithmeticInjNs2, l' ≠ l → convexMeasureDef_662 l' α ∈ MatrixLinearNs770 n l' ∧ ‖(convexMeasureDef_662 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * convexMeasureDef_662 l g ∈ MatrixLinearNs770 n l) ∧ (l ∉ T → convexMeasureDef_662 l g ∈ MatrixLinearNs770 n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (core_arithmetic_eq_of_prime_lem_4 m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (core_arithmetic_mem_of_norm_lem_2 (h a b).1 (dvd_prod_of_mem (fun a : CoreArithmeticInjNs2 => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem ideal_mem_of_mvpoly_poly_lem (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * convexMeasureDef_662 l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * convexMeasureDef_662 a s * u a ∈ MatrixLinearNs770 n a) (J : Finset CoreArithmeticInjNs2) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * convexMeasureDef_662 l t * u l ∈ MatrixLinearNs770 n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * convexMeasureDef_662 l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * convexMeasureDef_662 a (s * t) * u a = (u a)⁻¹ * convexMeasureDef_662 a s * u a * ((u a)⁻¹ * convexMeasureDef_662 a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (witt_subspace_eq_lem_2272 a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (norm_le_lem_256 ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (coreArithmeticDef_26 (witt_subspace_eq_lem_2272 a b fun e => m (e ▸ c)) k)
end PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
