import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.CoreArithmetic.MatrixLinearNs812CombinatoricsGraphNs618
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs806.MatrixLinearNs812
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 PolynomialRingsNs660 IsMultiplicativeSpectrumPoint absDef_314)

section
variable {E F : PolynomialRingsNs280} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : MatrixLinearNs1520 E.n} {y : IsPolynomialRingsEqPred490 E.n ℝ} {z : IsPolynomialRingsEqPred490 F.n ℝ}
structure MatrixLinearNs2122 (E F : PolynomialRingsNs280) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (submoduleMatrixMatrixDef_2 α).mulVecLin
  matrix_linear_le_of_matrix_lem_2 : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : MatrixLinearNs2122 E F α)
include h
theorem MatrixLinearNs2122.convex_measure_mem_lem_12 : submoduleMatrixMatrixDef_2 α *ᵥ y ∈ matrixLinearDef_666 (U.map α.mulVecLin) ↔ y ∈ matrixLinearDef_666 U := by
  rw [submodule_mem_lem_98]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem MatrixLinearNs2122.core_arithmetic_prop_lem_12 : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← matrix_linear_iff_lem_854, ← h.convex_measure_mem_lem_12, matrix_eq_lem_1592, matrix_linear_iff_lem_854, h.matrix_linear_le_of_matrix_lem_2]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.matrix_linear_le_of_matrix_lem_2 a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ w) = submoduleMatrixMatrixDef_2 α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem MatrixLinearNs2122.matrix_linear_prop_lem_2132 (o : E.ArtinGaloisNs1668 U y) : F.ArtinGaloisNs1668 (U.map α.mulVecLin) z := ⟨hz, h.core_arithmetic_prop_lem_12.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← matrix_eq_lem_1592, r]
  exact h.convex_measure_mem_lem_12.2 (o.2.2 a u)⟩
theorem MatrixLinearNs2122.finrankDef_12 : F.finrankDef_12 (U.map α.mulVecLin) z = E.finrankDef_12 U y := by
  have : matrixLinearDef_666 (U.map α.mulVecLin) ⊓ F.pp z = (matrixLinearDef_666 U ⊓ E.pp y).map (submoduleMatrixMatrixDef_2 α).mulVecLin := by
    rw [submodule_mem_lem_98]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := matrix_linear_eq_lem_10982 hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [PolynomialRingsNs280.finrankDef_12, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def mvpolyPolyIdealDef_138 : (AbelianHeightsNs14 g R × AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (g + g) R := (reindexAlgEquiv R R (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem matrix_linear_eq_lem_5402 (p : AbelianHeightsNs14 g R × AbelianHeightsNs14 g R) : mvpolyPolyIdealDef_138 g R p = reindex (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem matrix_linear_eq_lem_9928 {A : AbelianHeightsNs14 (g + g) R} {p : AbelianHeightsNs14 g R × AbelianHeightsNs14 g R}
    (h : ∀ u v, A (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g u) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g v) = fromBlocks p.1 0 0 p.2 u v) : A = mvpolyPolyIdealDef_138 g R p :=
  Matrix.ext fun a b => by rw [matrix_linear_eq_lem_5402, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem inj_eq_lem_122 : Function.Injective (mvpolyPolyIdealDef_138 g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : AbelianHeightsNs14 g R) :
    (mvpolyPolyIdealDef_138 g R (A, B)).map f = mvpolyPolyIdealDef_138 g S (A.map f, B.map f) := by
  simp only [matrix_linear_eq_lem_5402, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem matrix_linear_eq_lem_13106 (A B : AbelianHeightsNs14 g R) : (mvpolyPolyIdealDef_138 g R (A, B))ᵀ = mvpolyPolyIdealDef_138 g R (Aᵀ, Bᵀ) := by
  simp only [matrix_linear_eq_lem_5402, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem matrix_abs_lt_lem_50 : J (Fin (g + g)) R = mvpolyPolyIdealDef_138 g R (J (Fin g) R, J (Fin g) R) := matrix_linear_eq_lem_9928 fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [OptimalSubvarieties.matrix_linear_eq_lem_9940, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem matrix_linear_eq_lem_12332 {A B : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) (b : PolynomialRingsNs660 B) : PolynomialRingsNs660 (mvpolyPolyIdealDef_138 g R (A, B)) := by
  rw [PolynomialRingsNs660, matrix_abs_lt_lem_50, matrix_linear_eq_lem_13106, ← map_mul, ← map_mul, ← map_add, ← map_zero (mvpolyPolyIdealDef_138 g R)]
  exact congrArg _ (Prod.ext a b)
theorem matrix_linear_eq_lem_12380 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → AbelianHeightsNs14 g ℤ) (c' : Fin n' → AbelianHeightsNs14 g ℤ) (x : IsPolynomialRingsEqPred490 n R) (x' : IsPolynomialRingsEqPred490 n' R) :
    core_arithmetic_le_lem_14 R (tendstoDef_18 e c c') (tendstoDef_18 e x x') = core_arithmetic_le_lem_14 R c x + core_arithmetic_le_lem_14 R c' x' := by
  simp only [witt_subspace_eq_lem_3044, ← e.sum_comp, core_arithmetic_eq_lem_24196, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem matrix_linear_eq_lem_1940 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : matrixLinearDef_768 n) (δ : matrixLinearDef_768 n') (x : IsPolynomialRingsEqPred490 n ℚ) (x' : IsPolynomialRingsEqPred490 n' ℚ) :
    submoduleDef_162 (mvpoly_poly_eq_lem_28 e γ δ) *ᵥ tendstoDef_18 e x x' = tendstoDef_18 e (submoduleDef_162 γ *ᵥ x) (submoduleDef_162 δ *ᵥ x') := by rw [submoduleDef_162, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl

variable {B B' : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {E₂ : PolynomialRingsNs280} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ) (b' : Fin B'.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ) (b₂ : Fin B₂.CoreArithmeticNs3580.n → AbelianHeightsNs14 (g + g) ℤ)
structure MatrixLinearNs2280 (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : MatrixLinearStruct24 e) (p₂ : MatrixLinearStruct24 e₂) (m : MatrixLinearNs1644 B.CoreArithmeticNs3580 b B.π) (m' : MatrixLinearNs1644 B'.CoreArithmeticNs3580 b' B'.π) (m₂ : MatrixLinearNs1644 B₂.CoreArithmeticNs3580 b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ tendstoDef_18 e₂ (tendstoDef_18 B.e a d) (tendstoDef_18 B'.e a' d') =
    tendstoDef_18 B₂.e s (tendstoDef_18 e d d') ∧ core_arithmetic_le_lem_14 R b₂ s = mvpolyPolyIdealDef_138 g R (core_arithmetic_le_lem_14 R b a, core_arithmetic_le_lem_14 R b' a')
variable {e e₂ b b' b₂}
theorem matrix_linear_exists_lem_1076 (p : MatrixLinearStruct24 e) (p₂ : MatrixLinearStruct24 e₂) (m : MatrixLinearNs1644 B.CoreArithmeticNs3580 b B.π) (m' : MatrixLinearNs1644 B'.CoreArithmeticNs3580 b' B'.π) (m₂ : MatrixLinearNs1644 B₂.CoreArithmeticNs3580 b₂ B₂.π) :
    ∃ Λ, MatrixLinearNs2280 e e₂ b b' b₂ Λ := by
  have z : ∀ n, PolynomialRingsNs660 (0 : AbelianHeightsNs14 n ℤ) := fun n => (submoduleDef_240 n ℤ).zero_mem
  choose u hu using fun i => m₂.artin_galois_eq_of_matrix_lem (tendstoDef_18 e₂ (tendstoDef_18 B.e (fun i => mvpolyPolyIdealDef_138 g ℤ (b i, 0)) 0) (tendstoDef_18 B'.e (fun i => mvpolyPolyIdealDef_138 g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [core_arithmetic_eq_lem_24196, Sum.elim_inl, core_arithmetic_eq_lem_24196]
      exacts [matrix_linear_eq_lem_12332 (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [core_arithmetic_eq_lem_24196, Sum.elim_inr, core_arithmetic_eq_lem_24196]
      exacts [matrix_linear_eq_lem_12332 (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (tendstoDef_18 B₂.e (fun i k => u k i) (tendstoDef_18 e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : tendstoDef_18 e₂ (tendstoDef_18 B.e a d) (tendstoDef_18 B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (core_arithmetic_eq_lem_16482 _ _ fun v : IsPolynomialRingsEqPred490 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((core_arithmetic_iff_lem_662 _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (core_arithmetic_eq_lem_16482 _ _ fun v : IsPolynomialRingsEqPred490 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((core_arithmetic_iff_lem_662 _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, core_arithmetic_eq_lem_24196]
  · simp [dotProduct, Pi.single_apply, ← hw, core_arithmetic_eq_lem_24196]
  · simp only [map_sum, map_smul, ← matrix_eq_lem_768, hu]
    refine (witt_subspace_eq_lem_3044 w).symm.trans ?_
    rw [← hw, matrix_linear_eq_lem_12380, matrix_linear_eq_lem_12380, matrix_linear_eq_lem_12380]
    simp only [witt_subspace_eq_lem_3044, supp_coeff_iff_of_mvpoly_poly_lem_6 (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem combinatorics_graph_eq_lem_462 {R : Type} (w : IsPolynomialRingsEqPred490 E₂.n R) : ∃ a d a' d', w = tendstoDef_18 e₂ (tendstoDef_18 B.e a d) (tendstoDef_18 B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := core_arithmetic_iff_lem_196 e₂ w
  obtain ⟨a, d, rfl⟩ := core_arithmetic_iff_lem_196 B.e u
  obtain ⟨a', d', rfl⟩ := core_arithmetic_iff_lem_196 B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem matrix_iff_lem_74 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : submoduleMatrixMatrixDef_2 (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : MatrixLinearNs2280 e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem MatrixLinearNs2280.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ tendstoDef_18 e₂ (tendstoDef_18 B.e a d) (tendstoDef_18 B'.e a' d') = tendstoDef_18 B₂.e s t ↔
    core_arithmetic_le_lem_14 R b₂ s = mvpolyPolyIdealDef_138 g R (core_arithmetic_le_lem_14 R b a, core_arithmetic_le_lem_14 R b' a') ∧ t = tendstoDef_18 e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, core_arithmetic_iff_lem_662, h.m₂.lin_indep_inj_eq_lem_2.eq_iff, eq_comm, eq_comm (a := t)]
theorem MatrixLinearNs2280.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans core_arithmetic_eq_zero_lem_992.symm)
  have u := inj_eq_lem_122 ((map_zero (mvpolyPolyIdealDef_138 g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 (core_arithmetic_eq_zero_lem_992.trans v)
  rw [← h.m.lin_indep_inj_eq_lem_2 ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.lin_indep_inj_eq_lem_2 ((map_zero _).trans (congrArg Prod.snd u)), core_arithmetic_eq_zero_lem_992, core_arithmetic_eq_zero_lem_992,
    core_arithmetic_eq_zero_lem_992]
theorem MatrixLinearNs2280.matrix_linear_le_of_matrix_lem_2 (v w : IsPolynomialRingsEqPred490 E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', core_arithmetic_eq_lem_24304 h.p₂, core_arithmetic_eq_lem_24304 B.card_prod_le_lem_40, core_arithmetic_eq_lem_24304 B'.card_prod_le_lem_40, core_arithmetic_eq_lem_24304 B₂.card_prod_le_lem_40, h.iff, h.m₂.matrix_linear_le_of_matrix_lem_2, h.m.matrix_linear_le_of_matrix_lem_2, h.m'.matrix_linear_le_of_matrix_lem_2, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, core_arithmetic_eq_lem_24304 h.p ..⟩
end
theorem MatrixLinearNs2280.artin_galois_le_lem_2990 : MatrixLinearNs2122 E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [matrix_iff_lem_74]; exact h.inj, h.matrix_linear_le_of_matrix_lem_2⟩
theorem MatrixLinearNs2280.polynomial_rings_eq_lem_90 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (lv : F.CanonicalHeights) {γ} (m : γ ∈ E₂.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ η, PureShimura.IsMatrixLinearEqPred634 B₂.E.L B₂.E.y₀ η ∧
    ∀ w, submoduleDef_162 η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (submoduleDef_162 γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (core_arithmetic_iff_lem_34 h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (core_arithmetic_iff_lem_34 B.card_prod_le_lem_40 lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (core_arithmetic_iff_lem_34 B'.card_prod_le_lem_40 lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.core_arithmetic_exists_lem_338 sqrtNormIntegralDef l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.core_arithmetic_exists_lem_338 sqrtNormIntegralDef l1 (((lv _ 3).1 _).1 v').1
  let β₂ : IsMultiplicativeSpectrumPoint (g + g) := ⟨mvpolyPolyIdealDef_138 g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, matrix_abs_lt_lem_50, matrix_linear_eq_lem_13106, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.polynomial_rings_exists_lem_458 sqrtNormIntegralDef β₂
  refine ⟨mvpoly_poly_eq_lem_28 B₂.e α₂ (mvpoly_poly_eq_lem_28 e δ δ'), (core_arithmetic_iff_lem_870 B₂.card_prod_le_lem_40 _ _).2 ⟨s, (core_arithmetic_iff_lem_870 h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_eq_lem_11938]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, matrix_linear_eq_lem_1940]
  refine (h.iff.2 ⟨matrix_linear_eq_of_ideal_lem i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from supp_coeff_iff_of_mvpoly_poly_lem_6 _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end MixedShimura.T
