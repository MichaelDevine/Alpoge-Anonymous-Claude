import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1232
open Matrix PureShimura.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev complexAnalyticDef_42 (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def matrixLinearDef_962 : (CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) →ₐ[R] CoreArithmeticNs1920 (n + n') R := (reindexAlgEquiv R R (complexAnalyticDef_42 n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def tendstoDef_18 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (complexAnalyticDef_42 n n').symm
theorem core_arithmetic_eq_lem_25068 (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) : matrixLinearDef_962 R p = reindex (complexAnalyticDef_42 n n') (complexAnalyticDef_42 n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem core_arithmetic_eq_lem_25100 (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R) (a b) : matrixLinearDef_962 R p (complexAnalyticDef_42 n n' a) (complexAnalyticDef_42 n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [core_arithmetic_eq_lem_25068, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem core_arithmetic_eq_lem_24196 (a) : tendstoDef_18 x x' (complexAnalyticDef_42 n n' a) = Sum.elim x x' a := by simp only [tendstoDef_18, Function.comp_apply, Equiv.symm_apply_apply]
theorem core_arithmetic_eq_lem_20350 {u v : Fin (n + n') → α} (h : ∀ a, u (complexAnalyticDef_42 n n' (.inl a)) = v (complexAnalyticDef_42 n n' (.inl a)))
    (h' : ∀ a, u (complexAnalyticDef_42 n n' (.inr a)) = v (complexAnalyticDef_42 n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (complexAnalyticDef_42 n n').surjective i
  exacts [h a, h' a]
theorem core_arithmetic_iff_lem_196 (u : Fin (n + n') → α) : ∃ x x', u = tendstoDef_18 x x' :=
  ⟨fun a => u (complexAnalyticDef_42 n n' (.inl a)), fun a => u (complexAnalyticDef_42 n n' (.inr a)), core_arithmetic_eq_lem_20350 (fun _ => by rw [core_arithmetic_eq_lem_24196]; rfl) fun _ => by rw [core_arithmetic_eq_lem_24196]; rfl⟩
theorem core_arithmetic_iff_lem_662 : tendstoDef_18 x x' = tendstoDef_18 y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [core_arithmetic_eq_lem_24196, Sum.elim_inl] using congrFun h (complexAnalyticDef_42 n n' (.inl a)),
    funext fun a => by simpa only [core_arithmetic_eq_lem_24196, Sum.elim_inr] using congrFun h (complexAnalyticDef_42 n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem core_arithmetic_eq_lem_16482 (f : α → β) : (fun i => f (tendstoDef_18 x x' i)) = tendstoDef_18 (fun i => f (x i)) fun i => f (x' i) :=
  core_arithmetic_eq_lem_20350 (fun _ => by simp only [core_arithmetic_eq_lem_24196, Sum.elim_inl]) fun _ => by simp only [core_arithmetic_eq_lem_24196, Sum.elim_inr]
end
variable (R) in
def coreArithmeticDef_2656 : (IsPolynomialRingsEqPred490 n R × IsPolynomialRingsEqPred490 n' R) →ₗ[R] IsPolynomialRingsEqPred490 (n + n') R where
  toFun p := tendstoDef_18 p.1 p.2
  map_add' _ _ := core_arithmetic_eq_lem_20350 (fun _ => by simp only [Pi.add_apply, core_arithmetic_eq_lem_24196]; rfl) fun _ => by simp only [Pi.add_apply, core_arithmetic_eq_lem_24196]; rfl
  map_smul' c p := (core_arithmetic_eq_lem_16482 p.1 p.2 (c • ·)).symm
variable (x y : IsPolynomialRingsEqPred490 n R) (x' y' : IsPolynomialRingsEqPred490 n' R) (p : CoreArithmeticNs1920 n R × CoreArithmeticNs1920 n' R)
theorem core_arithmetic_eq_zero_lem_992 : tendstoDef_18 (0 : IsPolynomialRingsEqPred490 n R) (0 : IsPolynomialRingsEqPred490 n' R) = 0 := (coreArithmeticDef_2656 R).map_zero
theorem core_arithmetic_eq_lem_4378 : tendstoDef_18 x x' - tendstoDef_18 y y' = tendstoDef_18 (x - y) (x' - y') := ((coreArithmeticDef_2656 R).map_sub (x, x') (y, y')).symm
theorem matrix_linear_eq_lem_10860 : tendstoDef_18 x x' ⬝ᵥ tendstoDef_18 y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (complexAnalyticDef_42 n n').sum_comp, core_arithmetic_eq_lem_24196, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem inj_lt_lem_12 : matrixLinearDef_962 R p *ᵥ tendstoDef_18 x x' = tendstoDef_18 (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine core_arithmetic_eq_lem_20350 (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (complexAnalyticDef_42 n n').sum_comp, core_arithmetic_eq_lem_24196, core_arithmetic_eq_lem_25100, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem inj_eq_lem_438 : Function.Injective (matrixLinearDef_962 R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (complexAnalyticDef_42 n n') (complexAnalyticDef_42 n n')).injective h); Prod.ext e.1 e.2.2.2
theorem det_eq_zero_lem_10 : (matrixLinearDef_962 R p).det = p.1.det * p.2.det := by rw [core_arithmetic_eq_lem_25068, det_reindex_self, det_fromBlocks_zero₂₁]
theorem matrix_linear_eq_zero_lem_754 : (matrixLinearDef_962 R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (complexAnalyticDef_42 n n').sum_comp, core_arithmetic_eq_lem_25100, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem matrix_linear_eq_lem_6560 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (matrixLinearDef_962 R p).map f = matrixLinearDef_962 S (p.1.map f, p.2.map f) := by
  rw [core_arithmetic_eq_lem_25068, core_arithmetic_eq_lem_25068, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem sum_eq_lem_1586 (M : Fin n → CoreArithmeticNs1920 n R) (M' : Fin n' → CoreArithmeticNs1920 n' R) :
    ∑ k, tendstoDef_18 x x' k • tendstoDef_18 (fun a => matrixLinearDef_962 R (M a, 0)) (fun b => matrixLinearDef_962 R (0, M' b)) k = matrixLinearDef_962 R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (complexAnalyticDef_42 n n').sum_comp, core_arithmetic_eq_lem_24196, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem matrix_linear_eq_lem_13600 (j) : (fun k => matrixLinearDef_962 R p k (complexAnalyticDef_42 n n' j)) =
    tendstoDef_18 (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  core_arithmetic_eq_lem_20350 (fun _ => by rw [core_arithmetic_eq_lem_25100, core_arithmetic_eq_lem_24196]; rfl) fun _ => by rw [core_arithmetic_eq_lem_25100, core_arithmetic_eq_lem_24196]; rfl
theorem core_arithmetic_exists_lem_178 {g : CoreArithmeticNs1920 (n + n') R} (h : g * matrixLinearDef_962 R (1, 0) = matrixLinearDef_962 R (1, 0) * g) : ∃ p, g = matrixLinearDef_962 R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (complexAnalyticDef_42 n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (complexAnalyticDef_42 n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem matrix_linear_iff_lem_900 (p : CoreArithmeticNs1920 n ℝ × CoreArithmeticNs1920 n' ℝ) : (matrixLinearDef_962 ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (matrixLinearDef_962 ℝ p)ᴴ = matrixLinearDef_962 ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [core_arithmetic_eq_lem_25068, core_arithmetic_eq_lem_25068, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, inj_eq_lem_438.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [inj_lt_lem_12, matrix_linear_eq_lem_10860] using h.2 (x := tendstoDef_18 v 0) fun z => e ((core_arithmetic_iff_lem_662 _ _ _ _).1 (z.trans core_arithmetic_eq_zero_lem_992.symm)).1
  · simpa [inj_lt_lem_12, matrix_linear_eq_lem_10860] using h.2 (x := tendstoDef_18 0 v) fun z => e ((core_arithmetic_iff_lem_662 _ _ _ _).1 (z.trans core_arithmetic_eq_zero_lem_992.symm)).2
  · obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 u
    rw [inj_lt_lem_12, matrix_linear_eq_lem_10860]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, core_arithmetic_eq_zero_lem_992])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def contDef_4 (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') : MatrixMatrixSumStruct (n + n') where
  c := tendstoDef_18 (fun a => matrixLinearDef_962 ℤ (L.c a, 0)) fun b => matrixLinearDef_962 ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (complexAnalyticDef_42 n n').surjective i
    obtain ⟨j, rfl⟩ := (complexAnalyticDef_42 n n').surjective j
    obtain ⟨k, rfl⟩ := (complexAnalyticDef_42 n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [core_arithmetic_eq_lem_24196, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_25100] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (complexAnalyticDef_42 n n').surjective i
    obtain ⟨j, rfl⟩ := (complexAnalyticDef_42 n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [core_arithmetic_eq_lem_24196, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (matrix_linear_eq_lem_13600 (R := ℤ) (n := n) (n' := n') p j) k, sum_eq_lem_1586,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'}
theorem core_arithmetic_eq_lem_2720 : ad (contDef_4 L L') R (tendstoDef_18 x x') = matrixLinearDef_962 R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← sum_eq_lem_1586]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (core_arithmetic_eq_lem_16482 _ _ fun A : CoreArithmeticNs1920 (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [matrix_linear_eq_lem_6560 _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem matrix_linear_eq_lem_11048 : matrix_linear_mem_lem_2370 (contDef_4 L L') R = matrixLinearDef_962 R (matrix_linear_mem_lem_2370 L R, matrix_linear_mem_lem_2370 L' R) := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  obtain ⟨a, a', rfl⟩ := core_arithmetic_iff_lem_196 u
  obtain ⟨b, b', rfl⟩ := core_arithmetic_iff_lem_196 v
  rw [matrix_linear_eq_lem_12614, inj_lt_lem_12, matrix_linear_eq_lem_10860, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, core_arithmetic_eq_lem_2720, core_arithmetic_eq_lem_2720, ← map_mul, matrix_linear_eq_zero_lem_754]
  rfl
theorem matrix_linear_iff_lem_1200 (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : tendstoDef_18 x x' ∈ matrix_linear_nonempty_lem_12 (contDef_4 L L') ↔ x ∈ matrix_linear_nonempty_lem_12 L ∧ x' ∈ matrix_linear_nonempty_lem_12 L' := by
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq]
  rw [core_arithmetic_eq_lem_2720, matrix_linear_eq_lem_11048, ← map_one (matrixLinearDef_962 ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    inj_eq_lem_438.eq_iff, matrix_linear_iff_lem_900, Prod.ext_iff]
  exact and_and_and_comm

def coeffDef_22 (D D' : PolynomialRingsNs280) : PolynomialRingsNs280 := ⟨D.n + D'.n, contDef_4 D.L D'.L, tendstoDef_18 D.y₀ D'.y₀, (matrix_linear_iff_lem_1200 _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : PolynomialRingsNs280}
theorem core_arithmetic_iff_lem_788 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : tendstoDef_18 x x' ∈ (coeffDef_22 D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : PolynomialRingsNs280 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : PolynomialRingsNs280 => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : PolynomialRingsNs280) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ matrix_linear_nonempty_lem_12 D.L, ∀ b ∈ matrix_linear_nonempty_lem_12 D'.L, Sum.elim a b ∘ f ∈ matrix_linear_nonempty_lem_12 F.L) → tendstoDef_18 x x' ∈ (coeffDef_22 D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (coeffDef_22 D D')).image (fun u : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ => fun a => u (complexAnalyticDef_42 _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => core_arithmetic_eq_lem_24196 _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) u
        have := (matrix_linear_iff_lem_1200 a b).1 (WittSubspaceNs26.matrix_mem_lem_114 hu)
        simp only [core_arithmetic_eq_lem_24196]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => core_arithmetic_eq_lem_24196 _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (coreArithmeticDef_2656 ℝ) (coreArithmeticDef_2656 ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (matrix_linear_iff_lem_1200 _ _).2 ⟨WittSubspaceNs26.matrix_mem_lem_114 hu.1, WittSubspaceNs26.matrix_mem_lem_114 hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem matrix_linear_iff_lem_1134 (D D' : PolynomialRingsNs280) : ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨coeffDef_22 D D', complexAnalyticDef_42 _ _, fun _ _ x x' => core_arithmetic_eq_lem_2720 x x', core_arithmetic_iff_lem_788⟩

def mvpoly_poly_eq_lem_28 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : matrixLinearDef_768 (n + n') := ⟨matrixLinearDef_962 ℤ (γ.1, δ.1), matrixLinearDef_962 ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (matrixLinearDef_962 ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (matrixLinearDef_962 ℤ)⟩
theorem mvpoly_poly_supp_eq_lem_38 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : (mvpoly_poly_eq_lem_28 γ δ).1.map (Int.cast : ℤ → R) =
    matrixLinearDef_962 R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := matrix_linear_eq_lem_6560 _ _ Int.cast_zero
theorem core_arithmetic_iff_lem_100 (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : arithmeticAction (mvpoly_poly_eq_lem_28 γ δ) (tendstoDef_18 x x') = tendstoDef_18 (arithmeticAction γ x) (arithmeticAction δ x') := by
  rw [arithmeticAction, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl
theorem norm_iff_lem_68 (M : ℕ) (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') : MatrixLinearNs774 M (mvpoly_poly_eq_lem_28 γ δ).1 1 ↔ MatrixLinearNs774 M γ.1 1 ∧ MatrixLinearNs774 M δ.1 1 := by
  have e : (mvpoly_poly_eq_lem_28 γ δ).1 - 1 = matrixLinearDef_962 ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (matrixLinearDef_962 ℤ)]; exact (map_sub (matrixLinearDef_962 ℤ) (γ.1, δ.1) 1).symm
  simp only [MatrixLinearNs774, e, (complexAnalyticDef_42 n n').surjective.forall, core_arithmetic_eq_lem_25100, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem core_arithmetic_iff_lem_870 (γ : matrixLinearDef_768 D.n) (δ : matrixLinearDef_768 D'.n) :
    IsMatrixLinearEqPred634 (coeffDef_22 D D').L (coeffDef_22 D D').y₀ (mvpoly_poly_eq_lem_28 γ δ) ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ IsMatrixLinearEqPred634 D'.L D'.y₀ δ := by
  have m := fun D : PolynomialRingsNs280 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, matrixLinearDef_962 ℤ (γ.1, δ.1) * ad (contDef_4 D.L D'.L) ℤ (tendstoDef_18 a b) = ad (contDef_4 D.L D'.L) ℤ (matrixLinearDef_962 ℤ (γ.1, δ.1) *ᵥ tendstoDef_18 a b) * matrixLinearDef_962 ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [inj_lt_lem_12, core_arithmetic_eq_lem_2720, core_arithmetic_eq_lem_2720, ← map_mul, ← map_mul, inj_eq_lem_438.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, tendstoDef_18 a b ∈ arithmeticAction (mvpoly_poly_eq_lem_28 γ δ) '' (coeffDef_22 D D').X ↔ a ∈ arithmeticAction γ '' D.X ∧ b ∈ arithmeticAction δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) u
      rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_662] at e
      exact ⟨⟨v, ((core_arithmetic_iff_lem_788 v w).1 hu).1, e.1⟩, w, ((core_arithmetic_iff_lem_788 v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, core_arithmetic_eq_lem_15176, rfl⟩, w, hw, rfl⟩
      exact ⟨tendstoDef_18 v w, (core_arithmetic_iff_lem_788 v w).2 ⟨core_arithmetic_eq_lem_15176, hw⟩, core_arithmetic_iff_lem_100 γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (core_arithmetic_iff_lem_788 a b)
    have ideal_zmod_eventually_lem := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, ideal_zmod_eventually_lem.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨ideal_zmod_eventually_lem.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (core_arithmetic_iff_lem_788 a b).symm
theorem matrix_linear_eq_lem_9800 {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {ε g g' : CoreArithmeticNs1920 n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : MatrixLinearNs2814 L g) (e : g * g' = 1) (c : MatrixLinearNs774 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (submoduleDef_248 u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, submoduleDef_248, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (matrix_inj_exists_lem matrix_eq_zero_lem_168 (a₁ := submoduleDef_248 u) (a₂ := submoduleDef_248 v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.matrix_linear_eq_lem_11628 e, (hε _).2, (hg.core_arithmetic_eq_lem_90 e).matrix_linear_eq_lem_11628 e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have convexMeasureDef_696 : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 convexMeasureDef_696
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have val_iff_lem_160 : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, convexMeasureDef_696]⟩
  ext i j
  obtain ⟨B, hB⟩ := val_iff_lem_160 (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem core_arithmetic_iff_lem_34 (lv : F.CanonicalHeights) {M : ℕ} (h3 : 3 ∣ M) (γ : matrixLinearDef_768 (D.n + D'.n)) :
    γ ∈ (coeffDef_22 D D').core_arithmetic_eq_of_matrix_lem_476 M ↔ ∃ α ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, γ = mvpoly_poly_eq_lem_28 α β := by
  have k : ∀ α β, mvpoly_poly_eq_lem_28 α β ∈ (coeffDef_22 D D').core_arithmetic_eq_of_matrix_lem_476 M ↔ α ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ β ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M := fun α β =>
    (((lv (coeffDef_22 D D') M).1 _).trans ((and_congr (core_arithmetic_iff_lem_870 α β) (norm_iff_lem_68 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : matrixLinearDef_768 (D.n + D'.n), γ ∈ (coeffDef_22 D D').core_arithmetic_eq_of_matrix_lem_476 M → ∃ p, γ.1 = matrixLinearDef_962 ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (coeffDef_22 D D') M).1 γ).1 h
    refine core_arithmetic_exists_lem_178 (matrix_linear_eq_lem_9800 (L := contDef_4 D.L D'.L) (coeffDef_22 D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := core_arithmetic_iff_lem_196 u
    simp only [inj_lt_lem_12, core_arithmetic_eq_lem_2720, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, sum_eq_zero_lem_176, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((coeffDef_22 D D').core_arithmetic_eq_of_matrix_lem_476 M).inv_mem h)
  have e1 : p * q = 1 := inj_eq_lem_438 (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := inj_eq_lem_438 (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = mvpoly_poly_eq_lem_28 ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end PureShimura.MatrixLinearNs1232
