import Proofs.MatrixLinear.CoreArithmeticNs2980MatrixLinearEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2980CoreArithmeticLt
import Proofs.LinearRecurrence.ArtinGaloisNs300Spec
import Proofs.ArtinGalois.TensorLiouvilleNs180ArtinGaloisNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix Polynomial
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
open TensorLiouvilleNs180 (IsMvpolyPolyCoeffNeZeroPred artin_galois_ne_zero_lem_834)
variable {p n : ℕ} {δ : CoreArithmeticNs1920 n ℚ}
theorem linear_recurrence_eq_lem_506 {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem abs_exists_lem (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (TensorLiouvilleNs180.combinatorics_graph_eq_of_matrix_sum_lem ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := linear_recurrence_eq_lem_506 i
  exact ⟨k, map_intCast _ _⟩
theorem matrix_eq_lem_1586 (P : ℚ[X]) : aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ) (P.map (algebraMap ℚ ℂ)) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev ArtinGaloisNs2632 (δ : CoreArithmeticNs1920 n ℚ) := (artin_galois_ne_zero_lem_834 δ).toFinset
theorem submodule_iff_lem_122 {b : ℂ} : b ∈ ArtinGaloisNs2632 δ ↔ b ∈ IsMvpolyPolyCoeffNeZeroPred δ := Set.Finite.mem_toFinset _
theorem artin_galois_eq_lem_6386 {x : ArtinGaloisNs2632 δ → ℂ} (h : PureShimura.CoreArithmeticNs2980.Eqv x) : ∃ P : ℚ[X], ∀ b : ArtinGaloisNs2632 δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := TensorLiouvilleNs180.artin_galois_eq_lem_492 (minpoly ℚ δ) (fun a => if m : a ∈ ArtinGaloisNs2632 δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (submodule_iff_lem_122.2 m), dif_pos (submodule_iff_lem_122.2 (TensorLiouvilleNs180.zmodZmodDef_8 σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (submodule_iff_lem_122.1 b.2)).trans (dif_pos b.2)⟩
theorem matrix_linear_eq_of_submodule_lem_42 (h : TensorLiouvilleNs180.CoreArithmeticNs816 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : ArtinGaloisNs2632 δ → V), Function.Injective l ∧
    ∀ a b d : ArtinGaloisNs2632 δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := TensorLiouvilleNs180.tot_deg_le_lem_108 Nat.prime_three
  have k := fun b : ArtinGaloisNs2632 δ => TensorLiouvilleNs180.ArtinGaloisNs300.sum_ne_zero_of_abs_lem v o h (submodule_iff_lem_122.1 b.2)
  haveI : IsMulTorsionFree (TensorLiouvilleNs180.ArtinGaloisNs300.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (TensorLiouvilleNs180.ArtinGaloisNs300.matrix_linear_eq_zero_of_norm_lem_2 v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : ArtinGaloisNs2632 δ → Additive (TensorLiouvilleNs180.ArtinGaloisNs300.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using TensorLiouvilleNs180.ArtinGaloisNs300.val_iff_lem_340 v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def IsLinearRecurrenceMemPred12 (δ : CoreArithmeticNs1920 n ℚ) : Submonoid (CoreArithmeticNs1920 n ℚ) := (⨅ b : ArtinGaloisNs2632 δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem coreArithmeticDef_1360 {P : ℚ[X]} {F : ℕ} (h : ∀ b : ArtinGaloisNs2632 δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ IsLinearRecurrenceMemPred12 δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem polynomialRingsDef_1188 (P : ℂ[X]) (h : ∀ b ∈ ArtinGaloisNs2632 δ, P.eval b = 0) : aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (TensorLiouvilleNs180.ArtinGaloisNs300.prime_exists_lem_40 s fun b m => h b (submodule_iff_lem_122.2 m)) (by
    rw [matrix_eq_lem_1586, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem tensor_liouville_prop_lem_2 {x : ArtinGaloisNs2632 δ → ℂ} (h : PureShimura.CoreArithmeticNs2980.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : ArtinGaloisNs2632 δ, aeval b.1 P = x b) :
    ∃ (u : (CoreArithmeticNs1920 n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : ArtinGaloisNs2632 δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := artin_galois_eq_lem_6386 (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((matrix_eq_lem_1586 _).symm.trans (polynomialRingsDef_1188 s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : CoreArithmeticNs1920 n ℚ), (minpoly ℚ δ).Separable → TensorLiouvilleNs180.CoreArithmeticNs816 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ ArtinGaloisNs2632 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (CoreArithmeticNs1920 n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, TensorLiouvilleNs180.IsLinearRecurrenceNeZeroPred2 (IsMvpolyPolyCoeffNeZeroPred δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ IsLinearRecurrenceMemPred12 δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ IsLinearRecurrenceMemPred12 δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F i * F j → CoreArithmeticNs816 q 1 (artin_galois_le_lem_2710 p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F → ∀ o ∈ IsLinearRecurrenceMemPred12 δ, CoreArithmeticNs816 q 1 ((Δ : PolynomialRingsNs402 p) • matrix_linear_prop_lem_860 p o) := by
  obtain ⟨c, lin_indep_exists_lem⟩ := PureShimura.CoreArithmeticNs2980.lin_indep_exists_lem abs_exists_lem n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s matrix_linear_eq_lem_12938 m0 constantZero IsValProdExistsPred h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, sqrtNormIntegralDef⟩ := matrix_linear_eq_of_submodule_lem_42 matrix_linear_eq_lem_12938
  have matrixDef_284 : (ArtinGaloisNs2632 δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ ArtinGaloisNs2632 δ) => submodule_iff_lem_122.2 (TensorLiouvilleNs180.zmodZmodDef_8 σ (submodule_iff_lem_122.1 m))
  obtain ⟨θ, F, f⟩ := lin_indep_exists_lem _ m V l matrixDef_284 hR m0 h l1 sqrtNormIntegralDef
  have matrix_linear_ne_zero_lem_38 : ∀ i, 2 ≤ Q * (i + 1) := fun i => IsValProdExistsPred.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 linear_recurrence_iff_lem_14 matrix_linear_eq_zero_lem_944 using fun i => f _ (matrix_linear_ne_zero_lem_38 i)
  choose P hP using fun i => artin_galois_eq_lem_6386 (linear_recurrence_eq_lem_836 i)
  choose x P' x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 using fun i => tensor_liouville_prop_lem_2 s (linear_recurrence_eq_lem_836 i) (fun b => (linear_recurrence_iff_lem_14 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, norm_sum_eq_lem_28, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : primeDef_186 p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → CoreArithmeticNs816 q 1 (artin_galois_le_lem_2710 p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (matrix_linear_eq_zero_lem_944 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨matrix_linear_ne_zero_lem_38 i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := PureShimura.CoreArithmeticNs2980.mvpoly_poly_val_le_lem (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t core_arithmetic_eq_lem_17954 l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, submodule_iff_lem_122.2 m⟩).trans_ne (linear_recurrence_iff_lem_14 i _).1, fun b m' m'' =>
        (hP i ⟨_, submodule_iff_lem_122.2 m''⟩).trans ((linear_recurrence_eq_lem_360 i ⟨a, submodule_iff_lem_122.2 m⟩ ⟨b, submodule_iff_lem_122.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ coreArithmeticDef_1360 fun b => ((linear_recurrence_iff_lem_14 i b).2 _ (.inl (hP i b))).1, core_arithmetic_le_lem_5742 i ▸ coreArithmeticDef_1360 fun b => ((linear_recurrence_iff_lem_14 i b).2 _ (.inr (core_arithmetic_le_lem_5916 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun norm_sum_eq_lem_28 => no ⟨i, core_arithmetic_eq_lem_17954 a, j, core_arithmetic_eq_lem_17954 b, norm_sum_eq_lem_28, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have PolynomialRingsNs1210 : 2 ≤ Q * B * m := IsValProdExistsPred.trans ((Nat.le_mul_of_pos_right _ constantZero).trans (Nat.le_mul_of_pos_right _ m0))
  have IsMvpolyPolyCardExistsPred10 : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i polynomial_rings_eq_lem => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self PolynomialRingsNs1210).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 polynomial_rings_eq_lem
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at PolynomialRingsNs1210 IsMvpolyPolyCardExistsPred10
  have MatrixLinearNs1718 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans PolynomialRingsNs1210
  have e : ∀ b : ArtinGaloisNs2632 δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, core_arithmetic_le_lem_5916, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := PureShimura.CoreArithmeticNs2980.matrix_linear_eq_lem_10600 hR abs_exists_lem (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ MatrixLinearNs1718) matrixDef_284 (polynomialRingsDef_1188 s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [TensorLiouvilleNs180.mvpoly_poly_supp_le_lem_98, e]) (fun a b k => by_contra fun ne => norm_sum_eq_lem_28 ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (linear_recurrence_iff_lem_14 i a).1; have := (linear_recurrence_iff_lem_14 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (linear_recurrence_iff_lem_14 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (linear_recurrence_iff_lem_14 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul mvpoly_poly_eq_lem_1986, mul_le_mul (a2.trans (by exact_mod_cast IsMvpolyPolyCardExistsPred10 i polynomial_rings_eq_lem)) (polynomial_rings_eq_lem_4406.trans (by exact_mod_cast IsMvpolyPolyCardExistsPred10 j matrix_linear_mem_of_norm_lem_8)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((linear_recurrence_eq_lem_228 i).trans (IsMvpolyPolyCardExistsPred10 i polynomial_rings_eq_lem)) ((linear_recurrence_eq_lem_228 j).trans (IsMvpolyPolyCardExistsPred10 j matrix_linear_mem_of_norm_lem_8))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ PolynomialRingsNs1210) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := core_arithmetic_ne_zero_lem_692 {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, core_arithmetic_le_lem_5742, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, matrixMatrixDef_106, Matrix.map_apply, Rat.cast_intCast] at this
    rw [matrix_eq_lem_1586, map_smul, CoreArithmeticNs3762.coeff_deg_sum_mem_lem, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z IsConvexMeasureExistsPred82 using fun u v => linear_recurrence_eq_lem_506 (a := Δ * ((d ^ (ArtinGaloisNs2632 δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [matrix_eq_lem_1586, CoreArithmeticNs3762.coeff_deg_sum_mem_lem, Matrix.map_apply]; push_cast; ring)
  exact core_arithmetic_eq_lem_12336 (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext IsConvexMeasureExistsPred82⟩
theorem abs_eq_lem_1044 {η : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (matrix_linear_eq_lem_12938 : TensorLiouvilleNs180.CoreArithmeticNs816 3 δ 1) (linear_recurrence_eq_lem_96 : 0 < f) (h : Commute η (matrix_linear_prop_lem_860 p δ ^ f))
    {x : CoreArithmeticNs1920 n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (matrix_linear_prop_lem_860 p x) := by
  have k : Commute η (matrix_linear_prop_lem_860 p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : CoreArithmeticNs1920 n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * matrix_linear_prop_lem_860 p y) a b q = (matrix_linear_prop_lem_860 p y * η) a b q := fun y => by
      simp [Q, mul_apply, matrix_linear_prop_lem_860, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ TensorLiouvilleNs180.ArtinGaloisNs300.IsAbsExistsPred14 n f δ _ Q linear_recurrence_eq_lem_96 s matrix_linear_eq_lem_12938 (fun j => (this _).2 (by
      rw [matrix_eq_lem_2774, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show matrix_linear_prop_lem_860 p (algebraMap _ _ r) = algebraMap _ _ (coeff_sum_mem_lem_80 p r) from diagonal_map (map_zero (coeff_sum_mem_lem_80 p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [matrix_eq_lem_796, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact matrix_eq_lem_1392 x y ▸ a.mul_right b
theorem linear_recurrence_eq_lem_888 (card_le_of_mvpoly_poly_lem_20 : IsPrimePrimeExistsPred fun e c => ArtinGaloisNs2926 e c) (red : IsArtinGaloisExistsPred504) (sum_eq_lem_2258 : IsCoprimeMemPred4) (aut : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsLinearRecurrenceLePred8 := fun r₀ c₁ abelianHeightsDef_526 _ D C g₀ IsCoreArithmeticExistsPred526 => by
  obtain ⟨c2, -, red⟩ := red D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, card_le_of_mvpoly_poly_lem_20⟩ := card_le_of_mvpoly_poly_lem_20 D C g₀ IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, matrix_linear_le_lem_2338⟩ := small D.n
  refine ⟨c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + 3 + c₁ + (1 + combinatoricsGraphDef_634 + c₁) * (combinatoricsGraphDef_290 + (combinatoricsGraphDef_290 + 1) * combinatoricsGraphDef_290), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk IsSubmoduleAbsExistsPred58 abs_exists_lem_148 => ?_⟩
  have h3 : 3 < p := by omega
  replace sum_eq_lem_2258 := (sum_eq_lem_2258 p e eg (by omega)).2
  replace card_le_of_mvpoly_poly_lem_20 := card_le_of_mvpoly_poly_lem_20 p e eg (by omega)
  obtain ⟨linear_recurrence_eq_lem_96, -, hδ, h_step_hyp_28828, ⟨N, -, h_step_hyp_24560⟩, ⟨-, -, A, -, dA, -⟩, h_step_hyp_32790, fr⟩ := abs_exists_lem_148.frob
  have core_arithmetic_le_lem_1308 : ∀ M, 0 < M → M.Coprime p → ConvexMeasureSitesNs p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.matrix_linear_eq_lem_12938 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.convexMeasureDef_2 hp.out (fun M => matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W (3 * M)).1)) fun M M' a b c => matrix_norm_iff_of_prime_lem hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ (core_arithmetic_le_lem_1308 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (core_arithmetic_le_lem_1308 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.core_arithmetic_mem_lem_744 h3 fun M a b => ⟨_, (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ (core_arithmetic_le_lem_1308 M a b)).1, lw M a b⟩
  replace lw : ∀ M, ConvexMeasureSitesNs p M → IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W M).1)) w := fun M l => norm_le_lem_270.2 fun q =>
    (norm_le_lem_270.1 (matrix_norm_iff_of_prime_lem hp.out ((abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M l).2 _ (core_arithmetic_le_lem_1308 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (norm_le_lem_270.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, matrix_linear_iff_lem_906⟩ := (sum_eq_lem_2258 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (sum_eq_lem_2258 _ bs.2.2.2.1.1).1.1
  have abs_lt_lem_58 := core_arithmetic_eq_lem_12590 wK
  have matrix_linear_eq_lem_12938 : TensorLiouvilleNs180.CoreArithmeticNs816 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := abs_exists_lem_148.one 0
    obtain ⟨-, -, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z IsConvexMeasureExistsPred82 using fun i j => dvd_sub (abelianHeightsDef_260 i j) (complexAnalyticDef_38 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (IsConvexMeasureExistsPred82 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [matrix_eq_lem_1324, ← mul_smul_comm]
    refine ((core_arithmetic_le_lem_90 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (matrixMatrixDef_106 V⁻¹.1 * ·) (show matrixMatrixDef_106 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize matrixMatrixDef_106 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [matrixMatrixDef_106, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x abs_exists_lem_148.tor.1.1 δ hδ.1 h_step_hyp_24560.2.1 (submodule_eq_zero_lem_42 abs_exists_lem_148.tor.1.2.2 h_step_hyp_28828)
  have fr : w.1 * matrix_linear_prop_lem_860 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := matrix_eq_of_prime_lem_26 hp.out h3 fun M l => norm_le_lem_270.2 fun q => by
    have i := core_arithmetic_eq_lem_12336 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 hp.out (fr M l)) q
    rw [matrix_eq_lem_1392, matrix_eq_lem_1324, matrix_eq_lem_1392, matrix_eq_lem_1064, matrix_eq_lem_2774, matrix_eq_lem_2774] at k
    rw [Nat.cast_one, one_smul, matrix_eq_lem_2774] at i
    have a := norm_le_lem_270.1 (lw M l) q
    exact ((a.symm.matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).1 i).trans k).trans (((norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 M l.1 l.2.2) q).computable_eq_lem
      (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) IsSubmoduleAbsExistsPred58.int _).matrix_det_eq_zero_lem_2 a (norm_nonneg _) ((core_arithmetic_eq_lem_18032 _).pow _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).1)
  have cm : ∀ y : (CoreArithmeticNs1920 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ PolynomialRingsNs988 e γ 1 η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p y) := fun y m η c =>
    Units.ext (abs_eq_lem_1044 s matrix_linear_eq_lem_12938 linear_recurrence_eq_lem_96 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have mvpolyPolyDef_720 : (1 : U D.n p).1 ∈ MatrixLinearNs806 D p ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.core_arithmetic_mem_lem_922 K.matrix_linear_exists_lem_464, (core_arithmetic_eq_lem_14808 (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have tensorPower : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, tensorPower (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_step_hyp_32790⟩, fun N₁ g lv hg dg complexAnalyticDef_138 => (Set.encard_le_encard ?_).trans
    ((abelian_heights_le_lem_94 card_le_of_mvpoly_poly_lem_20 matrix_linear_iff_lem_906 abs_lt_lem_58 bs mvpolyPolyDef_720 (abs_lt_lem_58.pow 0) IsSubmoduleAbsExistsPred58 lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg complexAnalyticDef_138).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact tensorPower (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ ArtinGaloisNs2632 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (submodule_iff_lem_122.1 m), by
    have := TensorLiouvilleNs180.card_prop_lem_78 (P := (p : ℚ) ^ c₁ • X) (submodule_iff_lem_122.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := TensorLiouvilleNs180.den s
  replace matrix_linear_le_lem_2338 := fun Q IsValProdExistsPred => matrix_linear_le_lem_2338 p _ ((1 * p) ^ combinatoricsGraphDef_634) Q δ s matrix_linear_eq_lem_12938 (pow_pos hp.out.pos c₁) (by positivity) IsValProdExistsPred iR fun t y F a l => by
    obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, k⟩ := core_arithmetic_dvd_of_card_lem card_le_of_mvpoly_poly_lem_20 matrix_linear_iff_lem_906 abs_lt_lem_58 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, mvpolyPolyDef_720, matrix_linear_iff_lem_906, ((core_arithmetic_eq_lem_8622 (α := 1) (artin_galois_eq_lem_7850 (K.matrix_iff_lem_14 n0))).mul abs_lt_lem_58).convexMeasureDef_16
      (by rw [map_one, one_mul]), fun q => (core_arithmetic_iff_lem_510.1 ((abs_lt_lem_58.core_arithmetic_eq_lem_90.mul (core_arithmetic_eq_lem_12590 bs.2.2.2.1)).mul abs_lt_lem_58) q).1, (abs_lt_lem_58.core_arithmetic_eq_lem_90.mul abs_lt_lem_58).convexMeasureDef_16 (by rw [mul_one])⟩ (IsLinearRecurrenceMemPred12 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, submodule_iff_lem_122.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, fun q a => (by group : w⁻¹ * (w * artin_galois_le_lem_2710 p ((y i)⁻¹ * y j) * w⁻¹) * w = artin_galois_le_lem_2710 p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_le_lem_2338 p (by omega)
  obtain ⟨F', Δ', -, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := matrix_linear_le_lem_2338 (p * F) (by nlinarith)
  have k : ∀ o ∈ IsLinearRecurrenceMemPred12 δ, ∃ j, ∀ i, ∃ A, matrixMatrixDef_106 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := polynomial_rings_prop_of_abs_lem_30 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [matrix_eq_lem_796 0, map_zero, matrix_iff_lem_102, Nat.cast_mul]
      refine matrix_linear_iff_lem_100.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((schemes_curves_iff_lem_200 a3).2 (core_arithmetic_le_lem_4402 q (fun c' => q.1.2.not_dvd_one (mvpoly_poly_eq_lem_1986.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (norm_le_lem_1184 q _))
      · rw [mul_comm, mul_smul]
        exact ((schemes_curves_iff_lem_200 polynomial_rings_eq_lem_3516).2 (polynomial_rings_le_lem_1056 q c o m)).mono ((mul_one _).trans_le (norm_le_lem_1184 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrix_eq_lem_2158 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := tensor_liouville_prop_lem_2 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, linear_recurrence_eq_lem_486⟩ := k _ (coreArithmeticDef_1360 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', linear_recurrence_eq_lem_500⟩ := k _ (coreArithmeticDef_1360 (P := P') fun b => by
    rw [h_val_hyp_172, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (submodule_iff_lem_122.2 (TensorLiouvilleNs180.zmodZmodDef_8 starRingAut (submodule_iff_lem_122.1 b.2)))).2)
  obtain ⟨A, linear_recurrence_eq_lem_486⟩ := linear_recurrence_eq_lem_486 j'
  obtain ⟨B, linear_recurrence_eq_lem_500⟩ := linear_recurrence_eq_lem_500 j
  rw [← y2, coe_units_inv, core_arithmetic_le_lem_1694, add_comm] at linear_recurrence_eq_lem_500
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine ⟨Δ * Δ', ?_, _, by positivity, h_step_hyp_24560.2.1, A, B, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
  rw [show p * F * (1 * p) ^ combinatoricsGraphDef_634 * p ^ c₁ = F * p ^ (1 + combinatoricsGraphDef_634 + c₁) by ring] at polynomial_rings_exists_lem_690
  rw [show p * (1 * p) ^ combinatoricsGraphDef_634 * p ^ c₁ = p ^ (1 + combinatoricsGraphDef_634 + c₁) by ring] at a2 polynomial_rings_le_lem_1128
  refine (Nat.mul_le_mul polynomial_rings_le_lem_1128 (polynomial_rings_exists_lem_690.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (combinatoricsGraphDef_290 + 1), ← pow_add, ← pow_mul]
  exact tensorPower (by omega)
variable (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (rat : MvpolyPolyAnalyticStruct4) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (sum_le_of_card_lem_18 : IsCardExistsPred116) (sum_eq_lem_2258 : IsCoprimeMemPred4)
include matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 grp red rat coeff_nat_deg_sum_iff_lem sum_le_of_card_lem_18 sum_eq_lem_2258
theorem linear_recurrence_eq_lem_804 (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (matrix_linear_eq_of_det_lem : IsFinrankNatDegExistsPred4) : IsCoprimeEqZeroPred2 :=
  matrix_linear_eq_lem_2480 (card_le_of_mvpoly_poly_lem_20 grp red rat sum_le_of_card_lem_18 (core_arithmetic_eq_lem_1532 grp red rat coeff_nat_deg_sum_iff_lem) (genus matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560)) grp red sum_eq_lem_2258 sum_iff_lem_44 (core_arithmetic_eq_lem_12704 matrix_linear_eq_of_det_lem)
theorem linear_recurrence_eq_lem_88 (aut : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsLinearRecurrenceLePred8 := linear_recurrence_eq_lem_888 (card_le_of_mvpoly_poly_lem_20 grp red rat sum_le_of_card_lem_18 (core_arithmetic_eq_lem_1532 grp red rat coeff_nat_deg_sum_iff_lem) (genus matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560)) red sum_eq_lem_2258 aut

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
