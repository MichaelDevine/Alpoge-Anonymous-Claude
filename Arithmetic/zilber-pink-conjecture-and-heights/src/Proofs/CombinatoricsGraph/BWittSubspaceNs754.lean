import Proofs.CoreArithmetic.BArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D : PolynomialRingsNs280} {p N : ℕ} {a b t t' κ γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} [Fact p.Prime] {C : D.LinearRecurrenceNs6}

structure WittSubspaceNs754 (e : ConvexMeasureNs1330 D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : ArtinGaloisNs1088 e}, P.ConvexMeasureSitesNs2 → PolynomialRingsNs6 P P
  pt : ∀ {P : ArtinGaloisNs1088 e}, P.ConvexMeasureSitesNs2 → ∃ E c x, ArtinGaloisNs1958 (⟨P.y, P.a, E⟩ : ArtinGaloisNs1088 e) c x 1
  free : ∀ {P : ArtinGaloisNs1088 e}, P.ConvexMeasureSitesNs2 → ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 k) → k = 1
  symm : ∀ {P Q : ArtinGaloisNs1088 e}, PolynomialRingsNs6 P Q → PolynomialRingsNs6 Q P
  trans : ∀ {P Q T : ArtinGaloisNs1088 e}, PolynomialRingsNs6 P Q → PolynomialRingsNs6 Q T → PolynomialRingsNs6 P T
  hk : ∀ {P Q : ArtinGaloisNs1088 e} {η}, η ∈ MatrixLinearNs806 D p → PolynomialRingsNs6 P Q → PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η)
  sum_ne_zero_of_abs_lem : ∀ {P : ArtinGaloisNs1088 e} {c x h}, ArtinGaloisNs1958 P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, PolynomialRingsNs6 P Q ∧ ArtinGaloisNs1958 Q c x' h'
  val_lt_lem_128 : ∀ {P : ArtinGaloisNs1088 e} {c x h}, ArtinGaloisNs1958 P c x h → ∃ P', CoreArithmeticNs3204 e.v.σ P P'
  matrixMatrixDef_202 : ∀ {P P' Q Q' : ArtinGaloisNs1088 e}, CoreArithmeticNs3204 e.v.σ P P' → CoreArithmeticNs3204 e.v.σ Q Q' → PolynomialRingsNs6 P Q → PolynomialRingsNs6 P' Q'
variable {e : ConvexMeasureNs1330 D C p} {P Q P' Q' : ArtinGaloisNs1088 e}
def IsMvpolyPolyIdealEqZeroPred12 (P : ArtinGaloisNs1088 e) (γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop := ∀ P', MatrixLinearNs718 P P' → PolynomialRingsNs6 P' (P.core_arithmetic_eq_lem_134 γ)
theorem norm_le_lem_972 : CoreArithmeticNs1720 P P := core_arithmetic_eq_lem_8946 rfl rfl
namespace WittSubspaceNs754
variable (k : WittSubspaceNs754 e)
include k

theorem combinatorics_graph_exists_lem_214 (r : PolynomialRingsNs6 P Q) (h : MatrixLinearNs718 P P') (h' : MatrixLinearNs718 Q Q') : PolynomialRingsNs6 P' Q' := by
  have l : ∀ P P' : ArtinGaloisNs1088 e, P.ConvexMeasureSitesNs2 → MatrixLinearNs718 P P' → ∃ P₀ P₁, CoreArithmeticNs1720 P₀ P ∧ CoreArithmeticNs3204 e.v.σ P₀ P₁ ∧ CoreArithmeticNs1720 P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.val_lt_lem_128 a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, core_arithmetic_eq_lem_8946 rfl rfl, c, (core_arithmetic_eq_lem_10230 k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (core_arithmetic_eq_lem_13442 r) h
  obtain ⟨_, _, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := l _ _ (core_arithmetic_eq_lem_13442 (k.symm r)) h'
  exact artin_galois_eq_of_prime_lem_52 a3 polynomial_rings_eq_lem_3516 (k.matrixMatrixDef_202 a2 polynomial_rings_eq_lem_4406 (artin_galois_eq_of_prime_lem_52 a1 mvpoly_poly_eq_lem_1986 r))

theorem combinatorics_graph_exists_lem_348 (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (v : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) (s : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C 3 0 P.y Q.y) : ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, PolynomialRingsNs6 P (Q.core_arithmetic_eq_lem_134 κ) := by
  have o : CoreArithmeticNs3762.IsArtinGaloisExistsPred334 e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.ArtinGaloisNs2186 x P.y E := e.val_fld_2590.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', val_fld_6358⟩, d⟩ := ((c.matrix_linear_eq_lem_10600 x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, E₀, matrix_linear_ne_zero_lem_334, -⟩ := k.sum_ne_zero_of_abs_lem (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, complex_analytic_ne_zero_lem_18, (matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208, one_mul], by rw [matrix_mem_lem_142, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (val_iff_lem_44 e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' val_fld_6358).2.2 _ _).1 matrix_linear_ne_zero_lem_334
  have w := matrix_mem_lem_130 (core_arithmetic_mem_lem_744 k.h3 (core_arithmetic_mem_lem_1154 g)) v
  refine ⟨_, matrix_mem_lem_130 (coprime_exists_lem_14 k.h3 w) core_arithmetic_exists_lem_182, artin_galois_eq_of_prime_lem_52 (P' := ⟨P.y, P.a, E⟩) (core_arithmetic_eq_lem_8946 rfl rfl) ((core_arithmetic_eq_lem_2850 (P := Q.core_arithmetic_eq_lem_134 _) g e1 ?_).trans (eq' witt_subspace_eq_lem_336).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, core_arithmetic_mem_lem_406 k.h3 w.1, one_mul]

theorem abs_le_lem_10 (o : P.ConvexMeasureSitesNs2) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (g : γ ∈ MatrixLinearNs806 D p) (z : IsMvpolyPolyIdealEqZeroPred12 P γ) (j : ℕ) : ∃ Q : ArtinGaloisNs1088 e, Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧
    PolynomialRingsNs6 Q (P.core_arithmetic_eq_lem_134 (γ ^ j)) ∧ ConvexMeasureNs1122 (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, core_arithmetic_eq_lem_14808]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := matrix_exists_lem_78 k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := matrix_exists_lem_78 k.h3 (core_arithmetic_eq_lem_13442 b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← core_arithmetic_eq_lem_19172]
      exact k.trans (k.combinatorics_graph_exists_lem_214 b f' (f.core_arithmetic_eq_lem_134 _)) (k.hk (abs_exists_lem_514 g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem finrank_abs_zmod_ne_zero_lem (o : P.ConvexMeasureSitesNs2) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (g : γ ∈ MatrixLinearNs806 D p) (z : IsMvpolyPolyIdealEqZeroPred12 P γ) {f : ℕ} (g' : γ ^ f ∈ matrix_linear_exists_lem_1216 D p 3) :
    ∃ (i : _) (x : _ → e.w.V), CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.abs_le_lem_10 o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.prod_mem_of_submodule_lem_12.red _ _).1 (matrix_linear_exists_lem_1314 k.h3 b a (matrix_mem_lem_130 u g') (core_arithmetic_mem_lem_422 o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := coeff_eq_lem_654 e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [artin_galois_eq_lem_56 c, ← map_div₀] at this
  exact r.symm.trans ((artin_galois_eq_lem_202 _ _).2 this)

theorem matrix_linear_mem_lem_14 (u : t ∈ MatrixLinearNs806 D p) (u' : t' ∈ MatrixLinearNs806 D p) (h : CoreArithmeticNs2324 N t) (h' : CoreArithmeticNs2324 N t')
    (c : IsNormLePred52 (3 * N ^ 2) ((N : PolynomialRingsNs402 p) • t') ((N : PolynomialRingsNs402 p) • t)) (v : κ ∈ matrix_linear_exists_lem_1216 D p (3 * N ^ 2)) (r : PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 κ) Q)
    (a : PolynomialRingsNs6 P' (P.core_arithmetic_eq_lem_134 t)) (b : PolynomialRingsNs6 Q' (Q.core_arithmetic_eq_lem_134 t')) (r' : PolynomialRingsNs6 (P'.core_arithmetic_eq_lem_134 κ) Q') : t * κ = κ * t' := by
  have g := core_arithmetic_mem_lem_1212 u v.1
  have := k.hk (core_arithmetic_mem_lem_938 k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, ← mul_assoc, core_arithmetic_mem_lem_406 k.h3 g, core_arithmetic_eq_lem_14808] at this
  have := k.free (core_arithmetic_eq_lem_13442 this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact matrix_mem_lem_130 (matrix_linear_mem_lem_2758 (dvd_mul_right _ _) v) (core_arithmetic_mem_lem_596 k.h3 u' u h' h c (coprime_exists_lem_14 k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, core_arithmetic_mem_lem_1310 k.h3 g, mul_one]

theorem abs_le_of_sum_lem (u : a ∈ MatrixLinearNs806 D p) (v : b ∈ MatrixLinearNs806 D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) core_arithmetic_mem_lem_406 k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * core_arithmetic_mem_lem_406 k.h3 v

theorem norm (g : a ∈ MatrixLinearNs806 D p) (g' : t ∈ MatrixLinearNs806 D p) (z : IsCoreArithmeticExistsPred90 P γ) (r : PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 t)) : ∃ Q : ArtinGaloisNs1088 e, CoreArithmeticNs1720 (P.core_arithmetic_eq_lem_134 a) Q ∧ Q.ConvexMeasureSitesNs2 ∧
    Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ IsMvpolyPolyIdealEqZeroPred12 Q (a⁻¹ * γ * a) ∧ PolynomialRingsNs6 Q (Q.core_arithmetic_eq_lem_134 (a⁻¹ * t * a)) := by
  have o : (P.core_arithmetic_eq_lem_134 a).ConvexMeasureSitesNs2 := ⟨(core_arithmetic_eq_lem_13442 r).1, core_arithmetic_mem_lem_1212 (core_arithmetic_eq_lem_13442 r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : CoreArithmeticNs1720 (P.core_arithmetic_eq_lem_134 a) Q := (eq' q :)
  have s : ∀ x, (P.core_arithmetic_eq_lem_134 x).core_arithmetic_eq_lem_134 a = (P.core_arithmetic_eq_lem_134 a).core_arithmetic_eq_lem_134 (a⁻¹ * x * a) := fun x => by
    rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, ← mul_assoc, ← mul_assoc, core_arithmetic_mem_lem_406 k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.IsAnalyticLtPred o, u, fun _ f => k.trans (k.combinatorics_graph_exists_lem_214 (artin_galois_eq_of_prime_lem_52 q.symm norm_le_lem_972 (k.refl o)) f (MatrixLinearNs718.core_arithmetic_eq_lem_134 (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (artin_galois_eq_of_prime_lem_52 norm_le_lem_972 (q.symm.core_arithmetic_eq_lem_134 _) z), artin_galois_eq_of_prime_lem_52 q.symm (q.symm.core_arithmetic_eq_lem_134 _) r⟩
end WittSubspaceNs754

variable (e) in
def PolynomialRingsNs1770 (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → ArtinGaloisNs1088 e) (a : ι → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)),
  ConvexMeasureSitesNs p M → B < s.card → θ ∈ MatrixLinearNs806 D p → (∀ i ∈ s, IsCoreArithmeticExistsPred90 (P i) γ ∧ PolynomialRingsNs6 (P i) ((P i).core_arithmetic_eq_lem_134 θ) ∧ a i ∈ MatrixLinearNs806 D p ∧
    (∀ k, CoreArithmeticNs2324 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ CoreArithmeticNs2324 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ matrix_linear_exists_lem_1216 D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.IsAbsExistsPred234 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ PolynomialRingsNs6 ((P i).core_arithmetic_eq_lem_134 η) (P j)
variable (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (red : IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred470)
include matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600
theorem prime_exists_lem_12 (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C) (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p),
    e.toCoreArithmeticNs3436 = g → c < p → ∀ n₀ M N, PolynomialRingsNs1770 e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g s
  obtain ⟨N₀, -, primeDef_258⟩ := IsArtinGaloisLtPred2 artin_galois_exists_lem_268 combinatoricsGraphDef_234 g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card convexMeasureDef_216 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := red p e eg (by omega)
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega) 1
  rw [pow_one] at core_arithmetic_eq_lem_4600
  have k : WittSubspaceNs754 e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (matrix_linear_le_lem_238 _ _ _ _ a).2.2.1,
    fun a => (core_arithmetic_eq_lem_4600 _).1 _ _ _ a, fun a b => (((core_arithmetic_eq_lem_4600 _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := matrix_eq_lem_888 p
  obtain ⟨-, cl, polynomial_rings_eq_lem_148⟩ := primeDef_258 p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have MatrixLinearNs996 := (h i₀ m₀).2.2.2.2.1
  have h_eq_hyp_9554 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ MatrixLinearNs806 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ MatrixLinearNs806 D p, (a i)⁻¹ * t * a i ∈ MatrixLinearNs806 D p := fun i t m => core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_938 h3 (ga i)).2 m) (ga i)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 using fun i : S => k.norm (ga i) convexMeasureDef_216 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 using fun i : S => k.finrank_abs_zmod_ne_zero_lem (core_arithmetic_exists_lem_182 i) (matrix_linear_ne_zero_lem_334 i) (gc i _ h_eq_hyp_9554) (core_arithmetic_exists_lem_1208 i) (core_arithmetic_mem_lem_598 h3 (gc i _ h_eq_hyp_9554) fun j => by
    rw [core_arithmetic_eq_lem_21700 (core_arithmetic_mem_lem_406 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at core_arithmetic_le_lem_5916
  obtain ⟨R, ArtinGaloisNs1956, ArtinGaloisNs2232⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have linear_recurrence_eq_lem_96 : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ linear_recurrence_eq_lem_96 (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ linear_recurrence_eq_lem_96 (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, PolynomialRingsNs6 (Q i) ((Q j).core_arithmetic_eq_lem_134 κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, ArtinGaloisNs2232 _ (core_arithmetic_le_lem_5916 i j)⟩), fun i j c => k.combinatorics_graph_exists_lem_348 (matrix_linear_ne_zero_lem_334 i) (matrix_linear_ne_zero_lem_334 j) ((e.prod_mem_of_submodule_lem_12.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (artin_galois_eq_lem_202 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [core_arithmetic_le_lem_5742] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos MatrixLinearNs996 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨h_eq_hyp_3782, hκ⟩ := IsSubmoduleIffPred D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_step_hyp_18350, hγ⟩ := IsSubmoduleIffPred D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_coeff_hyp_84, hθ⟩ := IsSubmoduleIffPred D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, h_eq_hyp_3782 (κ i),
      h_step_hyp_18350 ((n₀ : PolynomialRingsNs402 p) • ((a i)⁻¹ * γ * a i)), h_coeff_hyp_84 ((N : PolynomialRingsNs402 p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have LinearRecurrenceNs110 := Nat.le_of_dvd lv.1 lv.2.1
    have abelianHeightsDef_260 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 MatrixLinearNs996)
    have complexAnalyticDef_38 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have complexAnalyticDef_128 := (Nat.mul_le_mul_right (N ^ 2) LinearRecurrenceNs110).trans complexAnalyticDef_38
    have complexAnalyticDef_66 := ArtinGaloisNs1956.trans (Nat.pow_le_pow_left abelianHeightsDef_260 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66
    refine lt_of_le_of_lt ?_ card
    have h_le_hyp_11112 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have mvpolyPolyDef_388 := (Nat.mul_le_mul complexAnalyticDef_38 (h_le_hyp_11112 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have core_arithmetic_eq_lem_9966 := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_le_hyp_11112 _) (Nat.pow_le_pow_left complexAnalyticDef_66 _)) (Nat.mul_le_mul (core_arithmetic_eq_lem_9966 _ _ mvpolyPolyDef_388) (Nat.mul_le_mul
      (core_arithmetic_eq_lem_9966 _ _ (h_le_hyp_11112 _)) (Nat.mul_le_mul (core_arithmetic_eq_lem_9966 _ _ complexAnalyticDef_128) (h_le_hyp_11112 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := E
  have v := norm_le_lem_928 h3 (matrix_linear_mem_lem_2758 (one_dvd _) (linear_recurrence_eq_lem_486 i)) (matrix_linear_mem_lem_2758 (one_dvd _) (linear_recurrence_eq_lem_486 j)) (hκ _ _ (core_arithmetic_iff_lem_468.2 fun _ => core_arithmetic_mem_lem_518 (linear_recurrence_eq_lem_486 i))
    (core_arithmetic_iff_lem_468.2 fun _ => core_arithmetic_mem_lem_518 (linear_recurrence_eq_lem_486 j)) e2)
  have r := k.hk (core_arithmetic_mem_lem_938 h3 (linear_recurrence_eq_lem_486 j).1).2 (k.trans (k.symm (linear_recurrence_eq_lem_500 i)) (e1 ▸ linear_recurrence_eq_lem_500 j))
  rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_mem_lem_406 h3 (linear_recurrence_eq_lem_486 j).1, core_arithmetic_eq_lem_14808] at r
  have v' := matrix_linear_mem_lem_2758 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := matrix_exists_lem_78 h3 (core_arithmetic_exists_lem_182 i)
  obtain ⟨B, fb, -⟩ := matrix_exists_lem_78 h3 (core_arithmetic_exists_lem_182 j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, core_arithmetic_le_lem_3474⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, matrix_linear_mem_lem_2758 ((dvd_mul_right _ _).mul_right _) v, ?_, k.abs_le_of_sum_lem (ga i) (ga j) (k.matrix_linear_mem_lem_14 (gc i _ h_eq_hyp_9554)
    (gc j _ h_eq_hyp_9554) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 matrix_linear_eq_lem_9940.symm) (matrix_linear_mem_lem_2758 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (core_arithmetic_exists_lem_1208 i _ fa) (core_arithmetic_exists_lem_1208 j _ fb)
    (k.combinatorics_graph_exists_lem_214 r (fa.core_arithmetic_eq_lem_134 _) fb)), k.abs_le_of_sum_lem (ga i) (ga j) (k.matrix_linear_mem_lem_14 (gc i _ convexMeasureDef_216) (gc j _ convexMeasureDef_216) d2 core_arithmetic_le_lem_3474 (hθ _ _ core_arithmetic_le_lem_3474.2.2.1 d2.2.2.1 matrix_linear_eq_lem_662.symm) v' r
    (polynomial_rings_eq_lem_2634 i) (polynomial_rings_eq_lem_2634 j) r), ?_⟩
  · have := polynomial_rings_eq_lem_148 _ _ (core_arithmetic_eq_lem_15986 h3 (core_arithmetic_mem_lem_1212 (ga i) (linear_recurrence_eq_lem_486 i).1)) (core_arithmetic_eq_lem_15986 h3 (core_arithmetic_mem_lem_1212 (ga j) (linear_recurrence_eq_lem_486 j).1)) matrix_linear_eq_lem_8308
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (det_iff_lem_8 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 e q).2 ⟨core_arithmetic_mem_lem_1212 (core_arithmetic_mem_lem_1212 (ga i) v.1) (core_arithmetic_mem_lem_938 h3 (ga j)).2, this⟩
  · have := k.hk (core_arithmetic_mem_lem_938 h3 (ga j)).2 (artin_galois_eq_of_prime_lem_52 ((witt_subspace_eq_lem_336 i).core_arithmetic_eq_lem_134 _) (witt_subspace_eq_lem_336 j) r)
    rwa [core_arithmetic_eq_lem_19172 (P j), core_arithmetic_mem_lem_406 h3 (ga j), core_arithmetic_eq_lem_14808, core_arithmetic_eq_lem_19172 (P i), core_arithmetic_eq_lem_19172] at this

theorem combinatorics_graph_eq_lem_5238 : IsCardExistsPred14 := fun D C g s => let ⟨c, _, h⟩ := prime_exists_lem_12 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem combinatorics_graph_eq_lem_4546 (n₀ : ℕ) : IsPrimePrimeExistsPred fun {_ _ p _} e c => ∀ M N, PolynomialRingsNs1770 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := prime_exists_lem_12 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) combinatorics_graph_prop_lem_2.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem sum_le_of_card_lem_18 : IsCardNcardAbsExistsPred := fun D C g s => (combinatorics_graph_eq_lem_4546 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 artin_galois_exists_lem_806 red core_arithmetic_eq_lem_4600 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, core_arithmetic_eq_lem_10684 v, w⟩⟩

end PureShimura.CoreArithmeticNs1734.B
