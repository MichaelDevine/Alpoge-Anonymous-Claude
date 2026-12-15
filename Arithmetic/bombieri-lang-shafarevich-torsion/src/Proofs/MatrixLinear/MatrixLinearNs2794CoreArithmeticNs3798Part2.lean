import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MatrixLinearNs2794SumLt88Part2
import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq
set_option autoImplicit false

namespace MatrixLinearNs2554.M.MatrixLinearNs2794
end MatrixLinearNs2554.M.MatrixLinearNs2794
namespace CoreArithmeticNs1970.M.MatrixLinearNs2794
open MatrixLinearNs2554 MatrixLinearNs2554.M.MatrixLinearNs2794
variable [MatrixLinearNs16]
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm PolynomialRingsNs1172.C.PolynomialRingsNs568
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
open Fintype (card)
noncomputable section
def CoreArithmeticNs3798 (k j : ℕ) (U : ℝ) (a : PolynomialRingsStruct12) : Prop := ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def IsMatrixLinearLePred (N d : ℕ) : (WittSubspaceNs304 N d → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] ArtinGaloisNs1316 N ArtinGaloisStruct462 :=
  ⟨⟨matrixLinearDef_1116, fun a b => by simp [matrixLinearDef_1116, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [matrixLinearDef_1116, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : PolynomialRingsStruct12} {ι : Type} [Fintype ι]
theorem matrix_linear_le_lem_2338 {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (core_arithmetic_le_lem_6122 i k)
theorem CoreArithmeticNs124 : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (matrix_linear_le_lem_2338 (by norm_num))
theorem matrix_linear_le_lem_4 (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (WittSubspaceNs304 N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (tensorLiouvilleDef_134 3 20 (Le.pow (Le.add (.coreArithmeticDef_56 h') .abelian_heights_le_lem_14) (Le.add (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14)))
theorem coreArithmeticDef_62 (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (tensorLiouvilleDef_134 1 (i + 1) (Le.mul (.coreArithmeticDef_56 (tensorLiouvilleDef_134 1 0 (Le.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)) .abelian_heights_le_lem_14))) (.coreArithmeticDef_56 h')))
theorem matrix_linear_eq_lem_5474 (fr : MvpolyPolyCoeffStruct60) (w : Fin (N + 1) → PolynomialRingsStruct12) (u : WittSubspaceNs304 N d → PolynomialRingsStruct12) :
    eval (fun i => (w i : ArtinGaloisStruct462)) (matrixLinearDef_1116 fun μ => (u μ : ArtinGaloisStruct462)) = (eval w (matrixLinearDef_1116 u) : PolynomialRingsStruct12) :=
  (congrArg (eval _) (((fr PolynomialRingsStruct12 N d).1 u).2 ArtinGaloisStruct462 (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).symm).trans (map_eval (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem mvpoly_poly_eq_lem : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ CoreArithmeticNs124) u1
theorem up {j' : ℕ} (h : CoreArithmeticNs3798 k j U a) (l : j ≤ j') : CoreArithmeticNs3798 k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ CoreArithmeticNs124 l) (zero_le_one.trans u1))
theorem matrix_linear_le_lem_32 {c : ℕ} (l : c ≤ T 37 k) (h : ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : CoreArithmeticNs3798 k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (mvpoly_poly_eq_lem u1)))
theorem lo (h : ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, a] ≤ U) : CoreArithmeticNs3798 k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ CoreArithmeticNs124))
variable (ev : MvpolyPolyStruct214)
include ev
theorem mvpoly_poly_le_lem_104 (p : Prop) [Decidable p] : CoreArithmeticNs3798 k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem matrix_linear_prop_of_mvpoly_poly_lem_276 {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → PolynomialRingsStruct12} (l : card ι ≤ T 26 k) (b : Bounded2 g R) (l' : g ≤ T 26 k)
    (h : ∀ i, CoreArithmeticNs3798 k j U (c i)) : CoreArithmeticNs3798 k (j + 1) U (aeval c R) := matrix_linear_le_lem_32 u1 (core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 le_rfl)) (ev.1 ι _ R c _ l (mvpoly_poly_eq_lem_512 l' b) (mvpoly_poly_eq_lem u1) h)
theorem matrix_linear_eq_lem_1150 {c d : PolynomialRingsStruct12} (p : CoreArithmeticNs3798 k j U a) (q : CoreArithmeticNs3798 k j U b) (r : CoreArithmeticNs3798 k j U c) (s : CoreArithmeticNs3798 k j U d) : CoreArithmeticNs3798 k (j + 1) U (a * b - c * d) := by
  simpa using matrix_linear_prop_of_mvpoly_poly_lem_276 u1 ev (c := ![a, b, c, d]) (matrix_linear_le_lem_2338 (by simp)) (polynomial_rings_eq_lem_5084 (polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 0) (mvpoly_poly_eq_lem_1942 1)) (polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 2) (mvpoly_poly_eq_lem_1942 3))) (matrix_linear_le_lem_2338 (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem sum_eq_lem_42 {a b : ι → PolynomialRingsStruct12} (l : card ι ≤ T 24 k) (p : ∀ i, CoreArithmeticNs3798 k j U (a i)) (q : ∀ i, CoreArithmeticNs3798 k j U (b i)) : CoreArithmeticNs3798 k (j + 1) U (∑ i, a i * b i) := by
  simpa using matrix_linear_prop_of_mvpoly_poly_lem_276 u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (tensorLiouvilleDef_134 1 24 (Le.add (.coreArithmeticDef_56 l) (.coreArithmeticDef_56 l))))
    (sum_prod_prop_of_mvpoly_poly_lem_4 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (mvpoly_poly_eq_lem_1942 _)).1
    (tensorLiouvilleDef_134 1 24 (Le.add .abelian_heights_le_lem_14 (.coreArithmeticDef_56 l))) (Sum.rec p q)
theorem prod_eq_lem_2 {w : ι → PolynomialRingsStruct12} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, CoreArithmeticNs3798 k j U (w i)) :
    CoreArithmeticNs3798 k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using matrix_linear_prop_of_mvpoly_poly_lem_276 u1 ev (core_arithmetic_le_lem_1264 l) (sum_prod_prop_of_mvpoly_poly_lem_4 fun i => mvpoly_poly_eq_lem_512 ((mul_one _).trans_le (m i)) (polynomial_rings_eq_lem_4458 (mvpoly_poly_eq_lem_1942 i) (μ i))).2
    (tensorLiouvilleDef_134 1 24 (Le.mul (.coreArithmeticDef_56 l) (.coreArithmeticDef_56 l'))) p
theorem matrix_linear_prop_lem_1060 {w : Fin (N + 1) → PolynomialRingsStruct12} {u : WittSubspaceNs304 N d → PolynomialRingsStruct12} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, CoreArithmeticNs3798 k j U (u i)) (q : ∀ i, CoreArithmeticNs3798 k j U (w i)) :
    CoreArithmeticNs3798 k (j + 2) U (eval w (matrixLinearDef_1116 u)) := by
  simp only [matrixLinearDef_1116, map_sum, smul_eval]
  refine sum_eq_lem_42 u1 ev (core_arithmetic_le_lem_1264 (matrix_linear_le_lem_4 h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold ArtinGaloisNs2890.mvpolyPolySumDef_62
  split_ifs
  · simpa using prod_eq_lem_2 u1 ev ((Fintype.card_fin _).trans_le (tensorLiouvilleDef_134 1 20 (Le.add (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14))) (core_arithmetic_le_lem_1264 h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using mvpoly_poly_le_lem_104 u1 ev False
variable (li : SumStruct4) {D : PolynomialRingsNs2078 M κ δ} {Y : Set (MatrixLinearStruct196 M)} (deriv_norm_integral_le_lem_2 : D.CoreArithmeticNs3878 G Y) (polynomial_rings_eq_lem_1622 : ∀ x ∈ Y, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x)
include li deriv_norm_integral_le_lem_2 polynomial_rings_eq_lem_1622
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] ArtinGaloisNs1316 M ArtinGaloisStruct462) (h_le_hyp_10430 : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (core_arithmetic_eq_lem_15176 : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → PolynomialRingsStruct12), (∀ i, CoreArithmeticNs3798 k 0 U (u i)) → ∃ v : PolynomialRingsStruct12, CoreArithmeticNs3798 k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → ArtinGaloisStruct462} (h : ∀ r, Φ r u ∈ D.I)
include l h_le_hyp_10430 hh core_arithmetic_eq_lem_15176 h
theorem matrix_linear_ne_zero_lem_22 {V : Type} [AddCommGroup V] [Module ArtinGaloisStruct462 V] (φ : (ι → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] V) (z : φ u ≠ 0) : ∃ u' : ι → PolynomialRingsStruct12,
    (∀ i, CoreArithmeticNs3798 k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 core_arithmetic_eq_lem_15176 using core_arithmetic_eq_lem_15176
  choose v v1 v2 using fun (a : Y × γ) i => core_arithmetic_eq_lem_15176 a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => mvpoly_poly_le_lem_104 u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : PolynomialRingsStruct12 → ArtinGaloisStruct462), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := li _ ι V v φ u _ (mvpoly_poly_eq_lem u1) v1 (fun a => by rw [← e, TensorLiouvilleTellNs.ArtinGaloisNs2186.ev (polynomial_rings_eq_lem_1622 _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => matrix_linear_le_lem_32 u1 (core_arithmetic_le_lem_6424 l) (p1 i), fun r => by_contra fun n => ?_, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩
  obtain ⟨x, m, q⟩ := deriv_norm_integral_le_lem_2 _ ⟨n, _, h_le_hyp_10430, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) (p2 (⟨x, m⟩, r)))))
theorem matrix_linear_eq_zero_lem_996 {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → PolynomialRingsStruct12,
    (∀ i, CoreArithmeticNs3798 k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := matrix_linear_ne_zero_lem_22 u1 ev li deriv_norm_integral_le_lem_2 polynomial_rings_eq_lem_1622 l Φ h_le_hyp_10430 hh core_arithmetic_eq_lem_15176 h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => matrix_linear_le_lem_32 u1 (c := 2) (matrix_linear_le_lem_2338 (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => core_arithmetic_ne_zero_lem_70 (congrArg Subtype.val z), fun i o => by simp [matrix_linear_le_lem_512 i o]⟩
  rw [show (fun i => ((u' i / u' μ : PolynomialRingsStruct12) : ArtinGaloisStruct462)) = (u' μ : ArtinGaloisStruct462)⁻¹ • fun i => (u' i : ArtinGaloisStruct462) from _root_.funext fun i =>
    (map_div₀ (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem matrix_linear_prop_lem_1924 (fr : MvpolyPolyCoeffStruct60) (l : M ≤ k) (l1 : N ≤ T 20 k) (sqrtNormIntegralDef : d ≤ T 20 k) (π : ArtinGaloisNs1316 N ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] ArtinGaloisNs1316 M ArtinGaloisStruct462)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462} {z : ℕ} (IsConvexMeasureExistsPred82 : ∀ i, (Z i).IsHomogeneous z)
    (h_le_hyp_10430 : d + z ≤ G) (core_arithmetic_eq_lem_15176 : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → PolynomialRingsStruct12) (q : Fin (M + 1) → PolynomialRingsStruct12) (c : ArtinGaloisStruct462), c ≠ 0 ∧ (∀ i, CoreArithmeticNs3798 k 2 U (w i)) ∧
      CoreArithmeticNs3500 U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : ArtinGaloisStruct462)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → WittSubspaceNs304 N d → ArtinGaloisStruct462} (h : ∀ g, π (matrixLinearDef_1116 (a (r g))) * Z (s g) - π (matrixLinearDef_1116 (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (matrixLinearDef_1116 (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × WittSubspaceNs304 N d → PolynomialRingsStruct12, (∀ i, CoreArithmeticNs3798 k 6 U (a' i)) ∧ (∀ g, π (matrixLinearDef_1116 fun μ => a' (r g, μ)) * Z (s g) -
      π (matrixLinearDef_1116 fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (matrixLinearDef_1116 fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × WittSubspaceNs304 N d → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] ArtinGaloisNs1316 M ArtinGaloisStruct462 := π.toLinearMap ∘ₗ IsMatrixLinearLePred N d ∘ₗ LinearMap.funLeft ArtinGaloisStruct462 ArtinGaloisStruct462 (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr ArtinGaloisStruct462 N d).1 _).1
  refine (matrix_linear_ne_zero_lem_22 u1 ev li deriv_norm_integral_le_lem_2 polynomial_rings_eq_lem_1622 (j := 5) (core_arithmetic_le_lem_1264 (coreArithmeticDef_62 l (matrix_linear_le_lem_4 l1 sqrtNormIntegralDef))) (fun g => LinearMap.mulRight ArtinGaloisStruct462 (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight ArtinGaloisStruct462 (Z (r g)) ∘ₗ L (s g)) h_le_hyp_10430 (fun g u => ((hL _ u).mul (IsConvexMeasureExistsPred82 _)).sub ((hL _ u).mul (IsConvexMeasureExistsPred82 _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ ArtinGaloisStruct462 D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := core_arithmetic_eq_lem_15176 x m
  have t := fun (u : Fin (M + 1) × WittSubspaceNs304 N d → PolynomialRingsStruct12) (p : ∀ i, CoreArithmeticNs3798 k 0 U (u i)) i => matrix_linear_prop_lem_1060 u1 ev l1 sqrtNormIntegralDef (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, matrix_linear_eq_lem_1150 u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (matrixLinearDef_1116 fun μ => (u (r g, μ) : ArtinGaloisStruct462)) * _ - π (matrixLinearDef_1116 fun μ => (u (s g, μ) : ArtinGaloisStruct462)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, matrix_linear_eq_lem_5474 fr, matrix_linear_eq_lem_5474 fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem matrix_linear_prop_of_sum_lem_86 (fr : MvpolyPolyCoeffStruct60) (l : M ≤ k) (l1 : δ ≤ T 20 k) (sqrtNormIntegralDef : d ≤ T 20 k) (h_le_hyp_10430 : d + δ ≤ G)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ Y, ∃ p : Fin (M + 1) → PolynomialRingsStruct12, CoreArithmeticNs3500 U p ∧ x = fun i => (p i : ArtinGaloisStruct462)) {f : Fin (M + 1) × WittSubspaceNs304 M δ → PolynomialRingsStruct12} (c1 : ∀ i, CoreArithmeticNs3798 k 6 U (f i))
    {c : ArtinGaloisStruct462} (c0 : c ≠ 0) (hc : ∀ i, (matrixLinearDef_1116 fun μ => (f (i, μ) : ArtinGaloisStruct462)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × WittSubspaceNs304 M d → PolynomialRingsStruct12, (∀ q, CoreArithmeticNs3798 k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (matrixLinearDef_1116 fun μ => (g' (l, μ) : ArtinGaloisStruct462)) * matrixLinearDef_1116 (fun μ => (f (l, μ) : ArtinGaloisStruct462)) ∈ D.I := by
  have hf := fun N d u => ((fr ArtinGaloisStruct462 N d).1 u).1
  choose γ hγ using fun l => (fr ArtinGaloisStruct462 M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × WittSubspaceNs304 M d) → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (matrixLinearDef_1116 fun μ => u (some (l, μ))) * matrixLinearDef_1116 (fun μ => (f (l, μ) : ArtinGaloisStruct462)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight ArtinGaloisStruct462 _ ∘ₗ IsMatrixLinearLePred M d ∘ₗ LinearMap.funLeft ArtinGaloisStruct462 ArtinGaloisStruct462 fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (matrix_linear_eq_zero_lem_996 u1 ev li deriv_norm_integral_le_lem_2 polynomial_rings_eq_lem_1622 (j := 10) (Fintype.card_option.trans_le (tensorLiouvilleDef_134 1 24 (Le.add (.coreArithmeticDef_56 (coreArithmeticDef_62 l (matrix_linear_le_lem_4 (core_arithmetic_le_lem_5026 20) sqrtNormIntegralDef)))
    .abelian_heights_le_lem_14))) (fun _ : Unit => Φ) h_le_hyp_10430 (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := core_arithmetic_eq_lem_15176 x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, matrix_linear_eq_lem_1150 u1 ev (up u1 (q none) (Nat.zero_le _)) (prod_eq_lem_2 u1 ev (w := fun _ : Unit => p i) (matrix_linear_le_lem_2338 (by simp))
      (tensorLiouvilleDef_134 1 20 (Le.add (.coreArithmeticDef_56 sqrtNormIntegralDef) (.coreArithmeticDef_56 l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (sum_eq_lem_42 u1 ev ((Fintype.card_fin _).trans_le
        (tensorLiouvilleDef_134 1 0 (Le.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)) .abelian_heights_le_lem_14))) (fun l => matrix_linear_prop_lem_1060 u1 ev (core_arithmetic_le_lem_5026 20) sqrtNormIntegralDef (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => matrix_linear_prop_lem_1060 u1 ev (core_arithmetic_le_lem_5026 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (mvpoly_poly_le_lem_104 u1 ev True), ?_⟩⟩
    simp [e, matrix_linear_eq_lem_5474 fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem matrix_linear_prop_of_sum_lem_110 (fr : MvpolyPolyCoeffStruct60) {κ d : ℕ} {u u' : WittSubspaceNs304 (κ + 1) d → ArtinGaloisStruct462} {μ : WittSubspaceNs304 (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : polynomialRingsDef_188 (matrixLinearDef_1116 u) ∣ polynomialRingsDef_188 (matrixLinearDef_1116 u')) : Associated (polynomialRingsDef_188 (matrixLinearDef_1116 u)) (polynomialRingsDef_188 (matrixLinearDef_1116 u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr ArtinGaloisStruct462 κ d).2.2.2
  have z : polynomialRingsDef_188 (matrixLinearDef_1116 u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (polynomialRingsDef_188 (matrixLinearDef_1116 u')).totalDegree ≤ (polynomialRingsDef_188 (matrixLinearDef_1116 u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem matrix_linear_eq_lem_14106 (par : MatrixLinearNs1244) (matrix_linear_eq_lem_3490 : IsSubmoduleExistsPred104) (pt : ArtinGaloisNs26) (li : SumStruct4) (ev : MvpolyPolyStruct214) (fr : MvpolyPolyCoeffStruct60) : IsPolynomialRingsExistsPred314 := fun M κ δ D k G ok h_step_hyp_8276 U u1 low => by
  obtain ⟨d, IsHasSumEqPred, e, n, u, a, μ, nd, p, μ1, μ2, h_eq_hyp_5406⟩ := par M κ δ D k G ok
  obtain ⟨t, idealDef_134, C₀, ce⟩ := matrix_linear_eq_lem_3490 M κ δ D k G ok
  have deriv_norm_integral_le_lem_2 := pt M κ δ D k G ok ((core_arithmetic_le_lem_3080 40 k).trans h_step_hyp_8276) U low
  have le := ok.le
  have MatrixLinearNs2044 : M ≤ k := by omega
  have h_le_hyp_2324 : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have convexMeasureDef_642 : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (tensorLiouvilleDef_134 1 0 (Le.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)) .abelian_heights_le_lem_14))
  have l1 : κ + 1 ≤ T 20 k := tensorLiouvilleDef_134 1 0 (Le.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)) .abelian_heights_le_lem_14)
  have MvpolyPolyCardStruct14 : M ≤ T 20 k := core_arithmetic_le_lem_5026 20
  have h_le_hyp_11828 : δ ≤ T 20 k := core_arithmetic_le_lem_5026 20
  have lt : t ≤ T 20 k := core_arithmetic_le_lem_1264 idealDef_134
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (tensorLiouvilleDef_134 1 20 (Le.add (.coreArithmeticDef_56 h) (.coreArithmeticDef_56 h'))).trans h_step_hyp_8276
  have hf := fun N d u => ((fr ArtinGaloisStruct462 N d).1 u).1
  have nn : ∀ i, CoreArithmeticNs3798 k 1 U (n i) := fun i => matrix_linear_le_lem_32 u1 (core_arithmetic_le_lem_1264 ((nd i).trans IsHasSumEqPred))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (mvpoly_poly_eq_lem u1)))
  have hw : ∀ p : Fin (M + 1) → PolynomialRingsStruct12, CoreArithmeticNs3500 U p → ∃ w : Fin (κ + 1 + 1) → PolynomialRingsStruct12, (∀ i, CoreArithmeticNs3798 k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : ArtinGaloisStruct462)) (idealSumDef e (fun i => (n i : ArtinGaloisStruct462)) P) = eval (fun i => (w i : ArtinGaloisStruct462)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), sum_eq_lem_42 u1 ev (core_arithmetic_le_lem_1264 convexMeasureDef_642) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (sum_eq_lem_302 _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_zero_lem_996 u1 ev li deriv_norm_integral_le_lem_2 (fun _ => And.left) (j := 4) (core_arithmetic_le_lem_1264 (matrix_linear_le_lem_4 l1 IsHasSumEqPred))
    (fun _ : Unit => (idealSumDef e fun i => (n i : ArtinGaloisStruct462)).toLinearMap ∘ₗ IsMatrixLinearLePred _ d) (d := d) (g IsHasSumEqPred (Nat.zero_le _)) (fun _ u => sum_lt_lem_88 _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, matrix_linear_prop_lem_1060 u1 ev l1 IsHasSumEqPred
      (fun i => up u1 (q i) zero_le_two) abelianHeightsDef_260, by rw [one_mul, r]; exact (complexAnalyticDef_38 _).trans (matrix_linear_eq_lem_5474 fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) h_eq_hyp_5406
  have as := matrix_linear_prop_of_sum_lem_110 fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [polynomial_rings_le_lem_1128 i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_prop_lem_1924 u1 ev li deriv_norm_integral_le_lem_2 (fun _ => And.left) fr MatrixLinearNs2044 l1 IsHasSumEqPred _ (fun _ => sum_lt_lem_88 _ _) (isHomogeneous_X ArtinGaloisStruct462)
    (g IsHasSumEqPred (matrix_linear_le_lem_2338 (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, abelianHeightsDef_260, h, r ▸ complexAnalyticDef_38, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr ArtinGaloisStruct462 M δ).2.1 _ (D.artin_galois_eq_lem_1890 i)
  have artinGaloisDef_144 : D.F (e 0) ∉ D.I := fun m => polynomial_rings_eq_of_ideal_lem e p.ind (TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_2 D.prime D.hom D.artin_galois_eq_lem_1890 (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_prop_lem_1924 u1 ev li deriv_norm_integral_le_lem_2 (fun _ => And.left) fr MatrixLinearNs2044 MvpolyPolyCardStruct14 h_le_hyp_11828 (AlgHom.id _ _) (fun _ => id) D.artin_galois_eq_lem_1890 (g h_le_hyp_11828 h_le_hyp_11828)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := TensorLiouvilleTellNs.poly_eq_lem_2 D.prime D.hom D.artin_galois_eq_lem_1890 (F' := fun i => matrixLinearDef_1116 fun μ => (f' (i, μ) : ArtinGaloisStruct462)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) artinGaloisDef_144
  have c0 : c ≠ 0 := fun z => matrix_linear_eq_lem_12938 (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => matrix_linear_prop_of_sum_lem_86 u1 ev li deriv_norm_integral_le_lem_2 (fun _ => And.left) fr MatrixLinearNs2044 h_le_hyp_11828 lt (g lt h_le_hyp_11828)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : PolynomialRingsStruct12)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, CoreArithmeticNs3798 k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (mvpoly_poly_eq_lem_1986 i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ WittSubspaceNs304 (κ + 1) d ⊕ Fin (M + 1) × WittSubspaceNs304 (κ + 1) d ⊕ Fin (M + 1) × WittSubspaceNs304 M δ ⊕
      Fin (M + 1) × Fin (M + 1) × WittSubspaceNs304 M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := core_arithmetic_le_lem_1264 (matrix_linear_le_lem_4 l1 IsHasSumEqPred)
    have : _ ≤ T 25 k := core_arithmetic_le_lem_1264 (coreArithmeticDef_62 MatrixLinearNs2044 (matrix_linear_le_lem_4 l1 IsHasSumEqPred))
    have : _ ≤ T 25 k := core_arithmetic_le_lem_1264 (coreArithmeticDef_62 MatrixLinearNs2044 (matrix_linear_le_lem_4 MvpolyPolyCardStruct14 h_le_hyp_11828))
    have : _ ≤ T 25 k := coreArithmeticDef_62 MatrixLinearNs2044 (coreArithmeticDef_62 MatrixLinearNs2044 (matrix_linear_le_lem_4 MvpolyPolyCardStruct14 lt))
    have : T 20 k ≤ T 25 k := core_arithmetic_le_lem_1264 le_rfl
    have : 9 * T 25 k ≤ T 30 k := tensorLiouvilleDef_134 1 25 (Le.mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (tensorLiouvilleDef_134 2 37 (Le.pow (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold PolynomialRingsNs1658.A
    simp only [PolynomialRingsNs1658.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
  · simp only [PolynomialRingsNs1658.F, PolynomialRingsNs1658.LinearRecurrenceNs142, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end CoreArithmeticNs1970.M.MatrixLinearNs2794
