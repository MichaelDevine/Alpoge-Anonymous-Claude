module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs MvpolyPolyDerivStruct30 mvpolyPolySuppDef_48)
open Fintype (card)

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem mvpoly_poly_le_lem_124 (L : ℕ) : 0 < size L := by unfold size; positivity

theorem polynomial_rings_le_lem_734 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem matrix_linear_le_lem_1818 {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := polynomial_rings_le_lem_1326 h

theorem matrix_linear_le_lem_138 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem abelian_heights_le_lem_18 (L : ℕ) : L ≤ size L :=
  (matrix_linear_le_lem_138 le_rfl).trans (matrix_linear_le_lem_138 le_rfl)

@[simp] theorem polynomial_rings_eq_lem_1754 (a : ℕ) : sumDef_256 a 0 = 1 := by simp [sumDef_256]

theorem polynomial_rings_le_lem_880 (a k : ℕ) : sumDef_256 a (k + 1) = 1000 * (a + 1) * sumDef_256 a k := by
  simp only [sumDef_256, pow_succ]; ring

theorem polynomial_rings_le_lem_1240 (a k k' : ℕ) : sumDef_256 a (k + k') = sumDef_256 a k * sumDef_256 a k' := by
  simp only [sumDef_256, pow_add]

theorem abelian_heights_le_lem_298 (a k : ℕ) : 0 < sumDef_256 a k := by unfold sumDef_256; positivity

theorem abelian_heights_le_lem_308 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem polynomial_rings_le_lem_1804 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : sumDef_256 a k ≤ sumDef_256 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem matrix_linear_le_lem_2212 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a' k' :=
  (polynomial_rings_le_lem_1804 k ha).trans (abelian_heights_le_lem_308 a' hk)

theorem matrix_linear_lt_lem_200 (a : ℕ) : a < sumDef_256 a 1 := by simp [sumDef_256]; omega

theorem matrix_linear_le_lem_454 {a k : ℕ} (hk : 0 < k) : a < sumDef_256 a k :=
  (matrix_linear_lt_lem_200 a).trans_le (abelian_heights_le_lem_308 a hk)

theorem mvpoly_poly_le_lem_146 (a k : ℕ) : 2 * sumDef_256 a k ≤ sumDef_256 a (k + 1) := by
  rw [polynomial_rings_le_lem_880]; exact Nat.mul_le_mul_right _ (by omega)

theorem core_arithmetic_le_lem_6308 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X')
    (hb : b ≤ b') (h : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_hyp_30444 _))⟩

theorem polynomial_rings_prop_lem_1226 {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') (h : Sized2 X L y f) : Sized2 X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, core_arithmetic_le_lem_6308 hX h_step_hyp_30444 (polynomial_rings_le_lem_1326 hL) hs, he⟩

theorem mvpoly_poly_prop_lem_50 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    ConvexMeasurePermNs N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
  simpa using hN

theorem mvpoly_poly_prop_lem_94 {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    ConvexMeasurePermNs N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506.mvpoly_poly_supp_eq_zero_lem_6]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem matrix_linear_eq_lem_10 (y : z.A) : z.val y = z.φ y := by
  unfold Arithmetic2.V.CoreArithmeticNs62.val; simp [y.2]

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := matrix_linear_eq_lem_10 z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← matrix_linear_eq_lem_10 z ⟨x, hx⟩, ← matrix_linear_eq_lem_10 z ⟨y, hy⟩] at this
  exact this

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := matrix_linear_eq_lem_10 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← matrix_linear_eq_lem_10 z ⟨x, hx⟩, ← matrix_linear_eq_lem_10 z ⟨y, hy⟩] at this
  exact this

theorem artin_galois_mem_lem_6 {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := matrix_linear_eq_lem_10 z (-⟨x, hx⟩)
  rw [map_neg, ← matrix_linear_eq_lem_10 z ⟨x, hx⟩] at this
  exact this

theorem artin_galois_mem_lem_14 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, artin_galois_mem_lem_22 z hx (z.A.neg_mem hy), artin_galois_mem_lem_6 z hy, sub_eq_add_neg]

theorem artin_galois_eq_lem_28 (n : ℤ) : z.val (n : K) = n := by
  have := matrix_linear_eq_lem_10 z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem sum_mem_lem (n : ℕ) : z.val (n : K) = n := by exact_mod_cast artin_galois_eq_lem_28 z n

theorem tensor_liouville_eq_zero_lem_2 : z.val (1 : K) = 1 := by exact_mod_cast sum_mem_lem z 1

theorem artin_galois_eq_zero_lem_6 : z.val (0 : K) = 0 := by exact_mod_cast sum_mem_lem z 0

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_eq_zero_lem_6 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, artin_galois_mem_lem_22 z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_liouville_eq_zero_lem_2 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, artin_galois_mem_lem_24 z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem mvpoly_poly_mem_lem_304 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact matrix_linear_eq_lem_10 z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem det_mem_of_matrix_lem_30 {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, RingHom.map_det]
  congr 1
  ext i j
  exact (matrix_linear_eq_lem_10 z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem polynomial_rings_le_lem_1544 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.MatrixLinearNs2330 X L f) : 𝒢.MatrixLinearNs2330 X' L' f :=
  ⟨h.1, polynomial_rings_prop_lem_1226 hX h_step_hyp_30444 hL h.2⟩

theorem polynomial_rings_prop_lem_1452 {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') (h : 𝒢.WittSubspaceNs64 X L v) : 𝒢.WittSubspaceNs64 X' L' v :=
  ⟨h.1, fun a i => 𝒢.polynomial_rings_le_lem_1544 hX h_step_hyp_30444 hL (h.2 a i)⟩

theorem matrix_linear_prop_lem_2446 {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.CoreArithmeticNs36 X L v u) : 𝒢.CoreArithmeticNs36 X' L' v u :=
  ⟨𝒢.polynomial_rings_prop_lem_1452 hX h_step_hyp_30444 hL h.1, h.2⟩

theorem witt_subspace_eq_lem_12 {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') (h : 𝒢.WittSubspaceNs36 a X L f) : 𝒢.WittSubspaceNs36 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.polynomial_rings_le_lem_1544 hX h_step_hyp_30444 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem matrix_linear_prop_lem_1478 {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.SchemesCurvesNs180 a X L k) : 𝒢.SchemesCurvesNs180 a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl
    (polynomial_rings_le_lem_1326 (Nat.add_le_add_left (abelian_heights_le_lem_308 a hk) L)) hs

theorem sum_eq_of_matrix_lem_288 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (core_arithmetic_eq_lem_15176 : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.polynomial_rings_eq_lem_4394 (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 v f := by
  ext a l
  simp only [polynomial_rings_eq_lem_4394, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (sum_mem_lem_4 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (core_arithmetic_eq_lem_15176 b l)).2]
  exact Finset.sum_congr rfl fun b _ => artin_galois_mem_lem_24 𝒢.z (hP a b) (core_arithmetic_eq_lem_15176 b l)

end Germ

theorem Germ.polynomial_rings_prop_lem_456 (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h : 𝒢.CoreArithmeticNs172 a X L J f) : 𝒢.CoreArithmeticNs172 a' X' L' J f :=
  ⟨𝒢.witt_subspace_eq_lem_12 ha hX h_step_hyp_30444 hL h.1, h.2.trans (by gcongr)⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_368 {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : ConvexMeasurePermNs N 2 P) : ConvexMeasurePermNs N (size L) P :=
  core_arithmetic_le_lem_6308 hN le_rfl (polynomial_rings_le_lem_734 L) hP

section h_step_hyp_26134
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.MatrixLinearNs2330 X L (y l)) → ConvexMeasurePermNs X (size L) P →
      𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (aeval y P))
include matrix_linear_eq_of_mvpoly_poly_lem_444

theorem matrix_linear_prop_lem_726 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X L f) (hg : 𝒢.MatrixLinearNs2330 X L g) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (f + g) := by
  have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
  have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs h_lt_hyp_154 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (matrix_linear_prop_of_mvpoly_poly_lem_368 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvpoly_poly_prop_lem_50 (by omega) 0) (mvpoly_poly_prop_lem_50 (by omega) 1)))
  simpa using h

theorem matrix_linear_prop_lem_2382 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X L f) (hg : 𝒢.MatrixLinearNs2330 X L g) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (f * g) := by
  have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
  have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs h_lt_hyp_154 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (matrix_linear_prop_of_mvpoly_poly_lem_368 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (mvpoly_poly_prop_lem_50 (by omega) 0) (mvpoly_poly_prop_lem_50 (by omega) 1)))
  simpa using h

theorem matrix_linear_prop_lem_2226 (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.MatrixLinearNs2330 X L f) :
    𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (-f) := by
  have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
  have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (Fin 1) ![f] (-MvPolynomial.X 0) hs h_lt_hyp_154 hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (core_arithmetic_le_lem_6308 (by omega) le_rfl (by have := polynomial_rings_le_lem_734 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (mvpoly_poly_prop_lem_50 (by omega) 0)))
  simpa using h

theorem matrix_linear_prop_lem_1814 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X L f) (hg : 𝒢.MatrixLinearNs2330 X L g) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (f - g) := by
  have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
  have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs h_lt_hyp_154 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (matrix_linear_prop_of_mvpoly_poly_lem_368 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvpoly_poly_prop_lem_50 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (mvpoly_poly_prop_lem_50 (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end h_step_hyp_26134

end Arithmetic2.V.SharpForm
