import Proofs.PolynomialRings.MatrixLinearNs1232CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Matrix PureShimura.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def matrixLinearDef_962 : (CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) →ₐ[R] CoreArithmeticNs1920 m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def tendstoDef_18 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem core_arithmetic_eq_lem_25068 (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) : matrixLinearDef_962 R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem core_arithmetic_eq_lem_25100 (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) (a b) : matrixLinearDef_962 R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [core_arithmetic_eq_lem_25068, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem core_arithmetic_eq_lem_24196 (a) : tendstoDef_18 e x x' (e a) = Sum.elim x x' a := by simp only [tendstoDef_18, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem core_arithmetic_eq_lem_20350 {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem core_arithmetic_eq_lem_6668 : (fun i => tendstoDef_18 e x x' (e (.inl i))) = x := funext fun _ => core_arithmetic_eq_lem_24196 _ _ _
theorem core_arithmetic_exists_lem_1236 : (fun i => tendstoDef_18 e x x' (e (.inr i))) = x' := funext fun _ => core_arithmetic_eq_lem_24196 _ _ _
variable (e) in
theorem core_arithmetic_iff_lem_196 (u : Fin m → α) : ∃ x x', u = tendstoDef_18 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), core_arithmetic_eq_lem_20350 e (fun _ => by rw [core_arithmetic_eq_lem_24196]; rfl) fun _ => by rw [core_arithmetic_eq_lem_24196]; rfl⟩
theorem core_arithmetic_iff_lem_662 : tendstoDef_18 e x x' = tendstoDef_18 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← core_arithmetic_eq_lem_6668 (e := e) x x', h, core_arithmetic_eq_lem_6668], by rw [← core_arithmetic_exists_lem_1236 (e := e) x x', h, core_arithmetic_exists_lem_1236]⟩, fun h => by rw [h.1, h.2]⟩
theorem core_arithmetic_eq_lem_16482 (f : α → β) : (fun i => f (tendstoDef_18 e x x' i)) = tendstoDef_18 e (fun i => f (x i)) fun i => f (x' i) :=
  core_arithmetic_eq_lem_20350 e (fun _ => by simp only [core_arithmetic_eq_lem_24196, Sum.elim_inl]) fun _ => by simp only [core_arithmetic_eq_lem_24196, Sum.elim_inr]
end
variable (e R) in
def coreArithmeticDef_2656 : (IsPolynomialRingsEqPred490 n R × IsPolynomialRingsEqPred490 n' R) →ₗ[R] IsPolynomialRingsEqPred490 m R where
  toFun p := tendstoDef_18 e p.1 p.2
  map_add' _ _ := core_arithmetic_eq_lem_20350 e (fun _ => by simp only [Pi.add_apply, core_arithmetic_eq_lem_24196]; rfl) fun _ => by simp only [Pi.add_apply, core_arithmetic_eq_lem_24196]; rfl
  map_smul' c p := (core_arithmetic_eq_lem_16482 p.1 p.2 (c • ·)).symm
section
variable (x y : IsPolynomialRingsEqPred490 n R) (x' y' : IsPolynomialRingsEqPred490 n' R) (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R)
theorem core_arithmetic_eq_zero_lem_992 : tendstoDef_18 e (0 : IsPolynomialRingsEqPred490 n R) (0 : IsPolynomialRingsEqPred490 n' R) = 0 := (coreArithmeticDef_2656 R e).map_zero
theorem core_arithmetic_eq_lem_11070 : tendstoDef_18 e x x' + tendstoDef_18 e y y' = tendstoDef_18 e (x + y) (x' + y') := ((coreArithmeticDef_2656 R e).map_add (x, x') (y, y')).symm
theorem core_arithmetic_eq_lem_4378 : tendstoDef_18 e x x' - tendstoDef_18 e y y' = tendstoDef_18 e (x - y) (x' - y') := ((coreArithmeticDef_2656 R e).map_sub (x, x') (y, y')).symm
theorem core_arithmetic_eq_lem_16358 (c : R) : c • tendstoDef_18 e x x' = tendstoDef_18 e (c • x) (c • x') := ((coreArithmeticDef_2656 R e).map_smul c (x, x')).symm
theorem inj_lt_lem_12 : matrixLinearDef_962 R e p *ᵥ tendstoDef_18 e x x' = tendstoDef_18 e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine core_arithmetic_eq_lem_20350 e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, core_arithmetic_eq_lem_24196, core_arithmetic_eq_lem_25100, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem inj_eq_lem_438 : Function.Injective (matrixLinearDef_962 R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem det_eq_zero_lem_10 : (matrixLinearDef_962 R e p).det = p.1.det * p.2.det := by rw [core_arithmetic_eq_lem_25068, det_reindex_self, det_fromBlocks_zero₂₁]
theorem matrix_linear_eq_lem_6560 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (matrixLinearDef_962 R e p).map f = matrixLinearDef_962 S e (p.1.map f, p.2.map f) := by
  rw [core_arithmetic_eq_lem_25068, core_arithmetic_eq_lem_25068, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem core_arithmetic_exists_lem_178 {g : CoreArithmeticNs1920 m R} (h : g * matrixLinearDef_962 R e (1, 0) = matrixLinearDef_962 R e (1, 0) * g) : ∃ p, g = matrixLinearDef_962 R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem core_arithmetic_eq_of_det_lem_22 {A : CoreArithmeticNs1920 n ℂ} {B : CoreArithmeticNs1920 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (matrixLinearDef_962 ℂ e (A, B))⁻¹ = matrixLinearDef_962 ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (matrixLinearDef_962 ℂ e))
theorem core_arithmetic_eq_lem_12130 (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : mvpoly_poly_eq_lem_10 (tendstoDef_18 e x x') = tendstoDef_18 e (mvpoly_poly_eq_lem_10 x) (mvpoly_poly_eq_lem_10 x') := core_arithmetic_eq_lem_16482 x x' fun t : ℝ => (t : ℂ)
theorem core_arithmetic_eq_lem_21598 (x : IsPolynomialRingsEqPred490 n ℚ) (x' : IsPolynomialRingsEqPred490 n' ℚ) : matrix_linear_prop_of_prime_lem_26 (tendstoDef_18 e x x') = tendstoDef_18 e (matrix_linear_prop_of_prime_lem_26 x) (matrix_linear_prop_of_prime_lem_26 x') := core_arithmetic_eq_lem_16482 x x' fun t : ℚ => (t : ℝ)
theorem core_arithmetic_iff_lem_994 (x : IsPolynomialRingsEqPred490 n ℤ) (x' : IsPolynomialRingsEqPred490 n' ℤ) : submoduleDef_248 (tendstoDef_18 e x x') = tendstoDef_18 e (submoduleDef_248 x) (submoduleDef_248 x') := core_arithmetic_eq_lem_16482 x x' fun t : ℤ => (t : ℚ)
theorem matrix_iff_lem_58 (M : ℕ) (p q : CoreArithmeticNs1920 n ℤ × CoreArithmeticNs1920 n' ℤ) : MatrixLinearNs774 M (matrixLinearDef_962 ℤ e p) (matrixLinearDef_962 ℤ e q) ↔ MatrixLinearNs774 M p.1 q.1 ∧ MatrixLinearNs774 M p.2 q.2 := by
  simp only [MatrixLinearNs774, ← map_sub, e.surjective.forall, core_arithmetic_eq_lem_25100, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def mvpoly_poly_eq_lem_28 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : matrixLinearDef_768 m := ⟨matrixLinearDef_962 ℤ e (γ.1, δ.1), matrixLinearDef_962 ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (matrixLinearDef_962 ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (matrixLinearDef_962 ℤ e)⟩
theorem mvpoly_poly_supp_eq_lem_38 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : (mvpoly_poly_eq_lem_28 e γ δ).1.map (Int.cast : ℤ → R) =
    matrixLinearDef_962 R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := matrix_linear_eq_lem_6560 _ _ Int.cast_zero
theorem core_arithmetic_iff_lem_100 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : arithmeticAction (mvpoly_poly_eq_lem_28 e γ δ) (tendstoDef_18 e x x') = tendstoDef_18 e (arithmeticAction γ x) (arithmeticAction δ x') := by
  rw [arithmeticAction, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl
theorem norm_iff_lem_68 (M : ℕ) (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : MatrixLinearNs774 M (mvpoly_poly_eq_lem_28 e γ δ).1 1 ↔ MatrixLinearNs774 M γ.1 1 ∧ MatrixLinearNs774 M δ.1 1 := by
  rw [← map_one (matrixLinearDef_962 ℤ e)]; exact matrix_iff_lem_58 M _ _
theorem norm_le_lem_608 (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : 1 + ‖tendstoDef_18 e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖tendstoDef_18 e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [core_arithmetic_eq_lem_24196]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [core_arithmetic_eq_lem_24196]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem cont_matrix_eq_of_diff_lem : Differentiable ℂ fun p : IsPolynomialRingsEqPred490 n ℂ × IsPolynomialRingsEqPred490 n' ℂ => tendstoDef_18 e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (coreArithmeticDef_2656 ℂ e)).differentiable

end PureShimura.MatrixLinearNs806.MatrixLinearNs1610
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Matrix PureShimura.L
open PureShimura.MatrixLinearNs1232 (mvpoly_poly_coeff_le_lem_62)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem supp_sum_mem_lem {α : Type} (x : IsPolynomialRingsEqPred490 D.n α) (x' : IsPolynomialRingsEqPred490 D'.n α) : card_abs_prod_le_lem e x x' = tendstoDef_18 e x x' := rfl
theorem core_arithmetic_eq_lem_2506 (A : CoreArithmeticNs1920 D.n R) (B : CoreArithmeticNs1920 D'.n R) : matrixLinearDef_486 e A B = matrixLinearDef_962 R e (A, B) := rfl
variable (h : MatrixLinearStruct24 e)
include h
theorem core_arithmetic_eq_lem_2720 (x : IsPolynomialRingsEqPred490 D.n R) (x' : IsPolynomialRingsEqPred490 D'.n R) : ad E.L R (tendstoDef_18 e x x') = matrixLinearDef_962 R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem core_arithmetic_eq_lem_24304 (x y : IsPolynomialRingsEqPred490 D.n R) (x' y' : IsPolynomialRingsEqPred490 D'.n R) :
    ad E.L R (tendstoDef_18 e x x') *ᵥ tendstoDef_18 e y y' = tendstoDef_18 e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [core_arithmetic_eq_lem_2720 h, inj_lt_lem_12]
theorem core_arithmetic_iff_lem_788 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : tendstoDef_18 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem core_arithmetic_iff_lem_954 : E.y₀ = tendstoDef_18 e D.y₀ D'.y₀ := h.2.2
theorem core_arithmetic_iff_lem_870 (γ : matrixLinearDef_768 D.n) (δ : matrixLinearDef_768 D'.n) :
    IsMatrixLinearEqPred634 E.L E.y₀ (mvpoly_poly_eq_lem_28 e γ δ) ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ IsMatrixLinearEqPred634 D'.L D'.y₀ δ := by
  have k : ∀ a b, matrixLinearDef_962 ℤ e (γ.1, δ.1) * ad E.L ℤ (tendstoDef_18 e a b) = ad E.L ℤ (matrixLinearDef_962 ℤ e (γ.1, δ.1) *ᵥ tendstoDef_18 e a b) * matrixLinearDef_962 ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [inj_lt_lem_12, core_arithmetic_eq_lem_2720 h, core_arithmetic_eq_lem_2720 h, ← map_mul, ← map_mul, inj_eq_lem_438.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, tendstoDef_18 e a b ∈ arithmeticAction (mvpoly_poly_eq_lem_28 e γ δ) '' E.X ↔ a ∈ arithmeticAction γ '' D.X ∧ b ∈ arithmeticAction δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 e u
      rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_662] at q
      exact ⟨⟨v, ((core_arithmetic_iff_lem_788 h v w).1 hu).1, q.1⟩, w, ((core_arithmetic_iff_lem_788 h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, core_arithmetic_eq_lem_15176, rfl⟩, w, hw, rfl⟩
      exact ⟨tendstoDef_18 e v w, (core_arithmetic_iff_lem_788 h v w).2 ⟨core_arithmetic_eq_lem_15176, hw⟩, core_arithmetic_iff_lem_100 γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (core_arithmetic_iff_lem_788 h a b)
    have ideal_zmod_eventually_lem := (j _ _).2 ⟨mvpoly_poly_coeff_le_lem_62 D, mvpoly_poly_coeff_le_lem_62 D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, ideal_zmod_eventually_lem.2⟩).1, fun s => ((j a _).2 ⟨s, mvpoly_poly_coeff_le_lem_62 D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨ideal_zmod_eventually_lem.1, s⟩).2, fun s => ((j _ b).2 ⟨mvpoly_poly_coeff_le_lem_62 D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (core_arithmetic_iff_lem_788 h a b).symm
theorem core_arithmetic_iff_lem_34 (lv : F.CanonicalHeights) {M : ℕ} (h3 : 3 ∣ M) (γ : matrixLinearDef_768 E.n) :
    γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 M ↔ ∃ α ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, γ = mvpoly_poly_eq_lem_28 e α β := by
  have k : ∀ α β, mvpoly_poly_eq_lem_28 e α β ∈ E.core_arithmetic_eq_of_matrix_lem_476 M ↔ α ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ β ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (core_arithmetic_iff_lem_870 h α β) (norm_iff_lem_68 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : matrixLinearDef_768 E.n, γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 M → ∃ p, γ.1 = matrixLinearDef_962 ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine core_arithmetic_exists_lem_178 (MatrixLinearNs1232.matrix_linear_eq_lem_9800 (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 e u
    simp only [inj_lt_lem_12, core_arithmetic_eq_lem_2720 h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, sum_eq_zero_lem_176, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.core_arithmetic_eq_of_matrix_lem_476 M).inv_mem t)
  have e1 : p * q = 1 := inj_eq_lem_438 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := inj_eq_lem_438 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = mvpoly_poly_eq_lem_28 e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem core_arithmetic_eq_lem_13150 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : E.artinGaloisDef_152 (tendstoDef_18 e x x') = matrixLinearDef_962 ℂ e (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') :=
  (congrArg (ad E.L ℂ) (core_arithmetic_eq_lem_12130 x x')).trans (core_arithmetic_eq_lem_2720 h _ _)
theorem core_arithmetic_eq_lem_19362 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : E.pm (tendstoDef_18 e x x') = matrixLinearDef_962 ℂ e (D.pm x, D'.pm x') := by
  rw [PolynomialRingsNs280.pm, core_arithmetic_eq_lem_13150 h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem core_arithmetic_eq_lem_17730 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : E.mvpoly_poly_coeff_ne_zero_lem (tendstoDef_18 e x x') = matrixLinearDef_962 ℂ e (D.mvpoly_poly_coeff_ne_zero_lem x, D'.mvpoly_poly_coeff_ne_zero_lem x') := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_eq_lem_13150 h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem core_arithmetic_mem_lem_314 (x : IsPolynomialRingsEqPred490 D.n ℂ) (x' : IsPolynomialRingsEqPred490 D'.n ℂ) : E.e2 (tendstoDef_18 e x x') = matrixLinearDef_962 ℂ e (D.e2 x, D'.e2 x') := by
  rw [PolynomialRingsNs280.e2, core_arithmetic_eq_lem_2720 h, ← map_pow, ← map_smul, ← map_one (matrixLinearDef_962 ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.PolynomialRingsMapsNs) {y x : IsPolynomialRingsEqPred490 D.n ℝ} {y' x' : IsPolynomialRingsEqPred490 D'.n ℝ}
include ch
theorem core_arithmetic_eq_lem_5822 (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (tendstoDef_18 e y y') (tendstoDef_18 e x x') = tendstoDef_18 e (D.co y x) (D'.co y' x') := by
  have i := core_arithmetic_eq_of_det_lem_22 (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [PolynomialRingsNs280.co, core_arithmetic_eq_lem_19362 h, core_arithmetic_eq_lem_19362 h, core_arithmetic_eq_lem_12130, ← map_one (matrixLinearDef_962 ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (matrixLinearDef_962 ℂ e (D.pm x, D'.pm x') *ᵥ tendstoDef_18 e (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y')))) i).trans ?_
  rw [inj_lt_lem_12, inj_lt_lem_12, core_arithmetic_eq_lem_16358]; rfl
theorem core_arithmetic_mem_lem_536 (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (tendstoDef_18 e x x') = tendstoDef_18 e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [core_arithmetic_iff_lem_954 h]; exact core_arithmetic_eq_lem_5822 h ch (mvpoly_poly_coeff_le_lem_62 D) b (mvpoly_poly_coeff_le_lem_62 D') b'
theorem core_arithmetic_eq_lem_17064 (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : CoreArithmeticNs1920 D.n ℂ) (g' : CoreArithmeticNs1920 D'.n ℂ) :
    E.detDef_26 (matrixLinearDef_962 ℂ e (g, g')) (tendstoDef_18 e x x') = D.detDef_26 g x * D'.detDef_26 g' x' := by
  rw [PolynomialRingsNs280.detDef_26, core_arithmetic_mem_lem_536 h ch b b', core_arithmetic_mem_lem_314 h, core_arithmetic_iff_lem_954 h, core_arithmetic_eq_lem_17730 h, ← map_one (matrixLinearDef_962 ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, det_eq_zero_lem_10]; rfl
omit h ch
theorem matrix_eq_lem_36 : ArtinGaloisNs40 := fun D D' => ⟨MatrixLinearNs1232.coeffDef_22 D D', MatrixLinearNs1232.complexAnalyticDef_42 _ _, fun _ _ x x' => MatrixLinearNs1232.core_arithmetic_eq_lem_2720 x x', MatrixLinearNs1232.core_arithmetic_iff_lem_788, rfl⟩
theorem artinGaloisDef (ch : N.PolynomialRingsMapsNs) (lv : F.CanonicalHeights) : IsMatrixLinearIffPred88 := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (core_arithmetic_iff_lem_34 h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨mvpoly_poly_eq_lem_28 e a b, rfl⟩,
    fun _ b _ b' => ⟨core_arithmetic_mem_lem_536 h ch b b', core_arithmetic_eq_lem_17064 h ch b b'⟩⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs1610
