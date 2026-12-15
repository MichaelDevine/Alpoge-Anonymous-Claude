import Proofs.MatrixLinear.CoreArithmeticNs3178CardExists12
import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix MatrixLinearNs2372 CoreArithmeticNs170
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 SchemesCurvesNs450 Pair IsMatrixMatrixExistsPred24)
open CoreArithmeticNs3740 (matrixDef_582 AbelianHeightsNs490 euclid_norm_eq_lem_8 MatrixLinearNs974 ConvexMeasureNs1758 core_arithmetic_le_lem_14 MatrixLinearNs1120 CoreArithmeticNs82 matrixMatrixDef_106)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : CoreArithmeticNs1920 m R} {B B' : AbelianHeightsNs14 g' R} {S T : Matrix (artinGaloisDef_1040 g) (Fin m ⊕ artinGaloisDef_1040 g') R}
  {S' T' : Matrix (Fin m ⊕ artinGaloisDef_1040 g') (artinGaloisDef_1040 g) R}
variable (S S') in
def mvpolyPolyDef_720 : CoreArithmeticNs1920 m R × AbelianHeightsNs14 g' R →ₗ[R] AbelianHeightsNs14 g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem sum_eq_lem_1106 : mvpolyPolyDef_720 S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem core_arithmetic_ne_zero_lem_680 (f : R →+* R') : (mvpolyPolyDef_720 S S' (A, B)).map f = mvpolyPolyDef_720 (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [sum_eq_lem_1106, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev CoreArithmeticNs2796 : Prop := ArtinGaloisNs1316 (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : CoreArithmeticNs2796 ψ e S S') (F' : CoreArithmeticNs2796 ψ e₂ T T')
include F
theorem CoreArithmeticNs2796.map (f : R →+* R') : CoreArithmeticNs2796 (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using ArtinGaloisNs1316.map F f
theorem coeff_eq_lem_698 : mvpolyPolyDef_720 T S' (A, B) * mvpolyPolyDef_720 S T' (A', B') = mvpolyPolyDef_720 T T' (A * e * A', B * B') := by
  simp [sum_eq_lem_1106, F.mul, fromBlocks_multiply]
theorem matrix_linear_eq_lem_2546 : (mvpolyPolyDef_720 S S' (A, B)).trace = (A * e).trace + B.trace := by simp [sum_eq_lem_1106, F.mvpoly_poly_eq_lem_4, fromBlocks_multiply, matrix_linear_eq_of_matrix_lem_322]
theorem matrix_linear_iff_lem_546 (a : MatrixLinearNs1012 ψ A (-A)) (b : PolynomialRingsNs660 B) : PolynomialRingsNs660 (mvpolyPolyDef_720 S S' (A, B)) :=
  matrix_iff_lem_128.1 ((F.matrix_linear_eventually_lem_2 F (a.matrixLinearDef_486 (matrix_iff_lem_128.2 b))).trans (congrArg _ (map_neg (mvpolyPolyDef_720 S S') (A, B))))
theorem matrix_iff_lem_124 : mvpolyPolyDef_720 S S' (A, B) = mvpolyPolyDef_720 S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem matrix_linear_prop_of_matrix_lem_48 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : PolynomialRingsNs280} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a e' e₂ : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {x x' y : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : CoreArithmeticNs1920 D.n ℚ} {S T : Matrix (artinGaloisDef_1040 g) (Fin m ⊕ artinGaloisDef_1040 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ artinGaloisDef_1040 g') (artinGaloisDef_1040 g) ℚ} {σ σ' : ArtinGaloisNs1088 g'}
variable (ρ z S S' σ) in
def core_arithmetic_eq_lem_246 (x : IsPolynomialRingsEqPred490 D.n ℝ) : ArtinGaloisNs1088 g := Classical.epsilon fun τ => τ ∈ absDef_314 g ∧ artinGaloisDef_132 τ = mvpolyPolyDef_720 (sumDef S) (sumDef S') (matrixDef_326 ρ z x, artinGaloisDef_132 σ)
theorem matrix_linear_prop_of_matrix_lem_20 (d : AbelianHeightsNs490 Y S) (d' : AbelianHeightsNs490 Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ artinGaloisDef_1040 g') (Fin m ⊕ artinGaloisDef_1040 g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : AbelianHeightsNs14 g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := val_iff_lem_124.1 d
  obtain ⟨k', a', b', h'⟩ := val_iff_lem_124.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : CoreArithmeticNs3162 ρ ψ a z y t e X q) (V : ConvexMeasureSitesNs ρ ψ a e' z e y q i l) (F : CoreArithmeticNs2796 ψ e' S S') (hσ : σ ∈ absDef_314 g')
include R V F hσ
theorem matrix_linear_mem_lem_1384 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : core_arithmetic_eq_lem_246 ρ z S S' σ x ∈ absDef_314 g ∧ artinGaloisDef_132 (core_arithmetic_eq_lem_246 ρ z S S' σ x) = mvpolyPolyDef_720 (sumDef S) (sumDef S') (matrixDef_326 ρ z x, artinGaloisDef_132 σ) := by
  have G : CoreArithmeticNs2796 (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 e') (sumDef S) (sumDef S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := (matrix_linear_eq_lem_7998 g').1 σ hσ
  refine Classical.epsilon_spec (MatrixLinearNs642.MatrixLinearNs2296.exp_eq_lem_34 ?_ ?_)
  · rw [coeff_eq_lem_698 G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, mvpoly_poly_eq_lem_1986]
    exact (map_neg (mvpolyPolyDef_720 _ _) (artin_galois_iff_lem_86 e', 1)).trans (by rw [sum_eq_lem_1106, G.core_arithmetic_mem_lem_6, G.i])
  have := (matrix_linear_prop_of_matrix_lem_48 (mvpolyPolyIdealDef_138 R hx.1) polynomial_rings_eq_lem_4406).conjTranspose_mul_mul_same (B := sumDef S') fun u v c => by
    simpa [G.i] using congrArg (sumDef S *ᵥ ·) c
  rwa [sum_eq_lem_1106, ← G.q, show fromBlocks (artin_galois_iff_lem_86 ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (matrixDef_326 ρ z x) 0 0 (artinGaloisDef_132 σ) * fromBlocks (artin_galois_iff_lem_86 e') 0 0 1 =
    fromBlocks (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x) 0 0 (matrixMatrixDef_250 σ) * fromBlocks (artin_galois_iff_lem_86 e') 0 0 1 by simp [fromBlocks_multiply, a3, matrixMatrixDef_250], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem IsNormLePred22 (o : D.MatrixLinearNs62 D l ∧ l * l = 1 ∧ IsMatrixMatrixExistsPred24 Y l) (d : AbelianHeightsNs490 Y S) (d' : AbelianHeightsNs490 Y S') (h_le_hyp_7826 : X ≤ Y) {Z₁ : Set (AbelianHeightsNs14 g' ℤ)}
    (s : artinGaloisDef_132 σ ∈ Submodule.span ℝ (matrixMatrixDef_80 '' Z₁)) (s' : ∀ A ∈ Z₁, matrixDef_582 A ≤ Y ∧ PolynomialRingsNs660 A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : ConvexMeasureNs1758 D l (fun k => mvpolyPolyDef_720 S S' (ρ k, 0)) (core_arithmetic_eq_lem_246 ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : CoreArithmeticNs2796 (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 e') (sumDef S) (sumDef S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, core_arithmetic_le_lem_14 D (fun k => mvpolyPolyDef_720 S S' (ρ k, 0)) v = mvpolyPolyDef_720 (sumDef S) (sumDef S') (combinatoricsGraphDef_26 ρ v, 0) := fun v => by
    rw [combinatoricsGraphDef_26, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((core_arithmetic_ne_zero_lem_680 (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have complexAnalyticDef_42 : artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 e' = artin_galois_iff_lem_86 e' := (card_exists_lem_12 _ _).symm.trans (congrArg artin_galois_iff_lem_86 V.id.1)
  have r2 : ∀ v, coreArithmeticDef_224 l v = v → (core_arithmetic_le_lem_14 D (fun k => mvpolyPolyDef_720 S S' (ρ k, 0)) v ^ 2).trace = (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 e').trace := fun v f => by
    rw [r, sq, coeff_eq_lem_698 G, matrix_linear_eq_lem_2546 G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.polynomialRingsDef_124 v f).eq, ← mul_assoc (artin_galois_iff_lem_86 e'), complexAnalyticDef_42,
      ← (V.polynomialRingsDef_124 v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have mvpoly_poly_eq_lem_1986 : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace mvpoly_poly_eq_lem_1986 := And.intro (mvpoly_poly_eq_lem_1986.1.trans hB) (And.intro (mvpoly_poly_eq_lem_1986.2.1.trans hB) (mvpoly_poly_eq_lem_1986.2.2.trans hB))
  obtain ⟨N, n0, n1, polynomial_rings_not_lem_24, -⟩ := matrix_linear_prop_of_matrix_lem_20 d d'
  have norm_abs_le_lem_50 : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := val_iff_lem_124.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact matrix_linear_mem_lem_1776
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (AbelianHeightsNs14 g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, MatrixLinearNs1012 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    submoduleDef_248 A = (N : ℚ) • mvpolyPolyDef_720 S S' (b, submoduleDef_248 c)}
  have re : ∀ {A b c}, submoduleDef_248 A = (N : ℚ) • mvpolyPolyDef_720 S S' (b, submoduleDef_248 c) → matrixMatrixDef_80 A = (N : ℝ) • mvpolyPolyDef_720 (sumDef S) (sumDef S') (artin_galois_iff_lem_86 b, matrixMatrixDef_80 c) := fun {A b c} w => by
    have u : ∀ {g} (A : AbelianHeightsNs14 g ℤ), matrixMatrixDef_80 A = sumDef (submoduleDef_248 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • sumDef _).trans (congrArg₂ _ (Rat.cast_natCast N) (core_arithmetic_ne_zero_lem_680 _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → MatrixLinearNs1012 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      mvpolyPolyDef_720 (sumDef S) (sumDef S') (artin_galois_iff_lem_86 b, matrixMatrixDef_80 c) ∈ Submodule.span ℝ (matrixMatrixDef_80 '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (polynomial_rings_not_lem_24 _ (w.matrixLinearDef_486 (submoduleDef_176 c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, matrixDef_582 c ≤ Y ∧ PolynomialRingsNs660 (submoduleDef_248 c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [matrixDef_582, PolynomialRingsNs660]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [PolynomialRingsNs660, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, tensor_liouville_le_lem_152 o.2.2 mvpoly_poly_eq_lem_1986.2.1, fun j => tensor_liouville_le_lem_152 (matrix_eq_lem_466 (matrix_eq_lem_466 d (matrix_linear_eq_of_matrix_lem_100 (tensor_liouville_le_lem_152 (R.den.1 j) h_le_hyp_7826) fun _ _ => zero_mem _)) d')
    mvpoly_poly_eq_lem_1986.1, R.mvpoly_poly_tot_deg_le_lem_20.1⟩, fun v v' f f' => ⟨r v ▸ matrix_linear_iff_lem_546 G (matrix_linear_eq_lem_7932 p v) (by simp [PolynomialRingsNs660]), ?_⟩, ⟨mvpolyPolyDef_720 (sumDef S) (sumDef S') (z, artinGaloisDef_132 σ), U, ?_, ?_,
      fun x hx => ⟨(matrix_linear_mem_lem_1384 R V F hσ hx).1, by rw [(matrix_linear_mem_lem_1384 R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [matrixDef_326]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, coeff_eq_lem_698 G, coeff_eq_lem_698 G, ← map_sub, Prod.mk_sub_mk, sub_self, matrix_iff_lem_124 G, sum_eq_lem_454 p, (V.polynomialRingsDef_124 v f).eq, (V.polynomialRingsDef_124 v' f').eq,
      mul_assoc _ (combinatoricsGraphDef_26 ρ v), mul_assoc _ (combinatoricsGraphDef_26 ρ v'), ← mul_sub, ← mul_assoc, complexAnalyticDef_42]
  · rw [← Prod.fst_add_snd (z, artinGaloisDef_132 σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (mvpolyPolyDef_720 (sumDef S) (sumDef S') ∘ₗ .inl ℝ _ _) (.span ℝ (matrixMatrixDef_80 '' U)))).2 ?_ (matrix_linear_mem_lem_8 R))
      ((Submodule.span_le (p := .comap (mvpolyPolyDef_720 (sumDef S) (sumDef S') ∘ₗ .inr ℝ _ _) (.span ℝ (matrixMatrixDef_80 '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (norm_abs_le_lem_50 j)
        (v.neg_pow a ▸ (matrix_iff_lem_128.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ matrix_linear_le_lem_226 R V u)
      rwa [sum_eq_lem_954, map_pow, show matrixMatrixDef_80 (0 : AbelianHeightsNs14 g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [MatrixLinearNs1012]) (by simp; positivity)
      rwa [sum_eq_lem_954, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := linear_recurrence_eq_of_matrix_lem_16 V.id.2.2.1.symm u
    have sp := matrix_linear_iff_lem_546 F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, matrix_inj_eq_lem_4 ?_, ?_, fun v f => ?_⟩
    · have w : (-submoduleDef_248 c * submoduleDef_248 c).trace ≤ Y := by
        rw [← matrix_linear_eq_lem_9482 (matrix_iff_lem_128.2 (s0 c v).2.1), matrix_eq_lem_490, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← matrix_eq_lem_490, show A.map _ = _ from h, matrix_eq_lem_666, matrix_linear_eq_lem_9482 (matrix_iff_lem_128.2 sp), ← map_neg, Prod.neg_mk,
        coeff_eq_lem_698 F, matrix_linear_eq_lem_2546 F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans mvpoly_poly_eq_lem_1986.2.2
    · rw [submoduleDef_248, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, submoduleDef_248, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine matrix_inj_eq_lem_4 (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, coeff_eq_lem_698 F, coeff_eq_lem_698 F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← linear_recurrence_eq_of_matrix_lem_16 V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        linear_recurrence_eq_of_matrix_lem_16 (linear_recurrence_eq_of_matrix_lem_16 rfl u).symm u']
    have : Commute (artin_galois_iff_lem_86 b) (combinatoricsGraphDef_26 ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (linear_recurrence_eq_of_matrix_lem_16 (p.lie k k).2.2.symm u).symm matrixDef_730) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, coeff_eq_lem_698 G, coeff_eq_lem_698 G, mul_zero, zero_mul, (V.polynomialRingsDef_124 v f).eq, ← card_exists_lem_12, ← be, card_exists_lem_12,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (combinatoricsGraphDef_26 ρ v) (combinatoricsGraphDef_26 ρ x) := (sub_eq_zero.1 ((sum_eq_lem_454 p x v).symm.trans (by rw [u, complex_analytic_eq_lem_734, map_zero]))).symm
  have := poly_tot_deg_mem_of_mvpoly_lem (mvpolyPolyIdealDef_138 R hx.1) (mvpolyPolyIdealDef_138 R hx.1) (matrix_linear_mem_lem_486 p (matrix_linear_eq_lem_3282 p v) c).eq (matrix_linear_eq_lem_7932 p v) complexAnalyticDef_42 V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := matrix_sum_eq_zero_lem R hx.1 v
  rw [L.matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h_le_hyp_7826.trans mvpoly_poly_eq_lem_1986.2.1)) (MatrixLinearNs2072.matrix_linear_le_lem_2120 hx.1 v))
theorem det_abs_exists_lem_2 (V' : ConvexMeasureSitesNs ρ ψ a e₂ z e y q i' l') (F' : CoreArithmeticNs2796 ψ e₂ T T') (hσ' : σ' ∈ absDef_314 g') (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hx' : x' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l'))
    (d : AbelianHeightsNs490 Y T) (d' : AbelianHeightsNs490 Y S') {φ φ' φ''} (b : AbelianHeightsNs490 Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : sumDef φ * fromBlocks (matrixDef_326 ρ z x) 0 0 (artinGaloisDef_132 σ) = fromBlocks (matrixDef_326 ρ z x') 0 0 (artinGaloisDef_132 σ') * sumDef φ)
    (j : MatrixLinearNs1012 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    MatrixLinearNs1120 B₁ (core_arithmetic_eq_lem_246 ρ z S S' σ x) (core_arithmetic_eq_lem_246 ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.core_arithmetic_mem_lem_6, F.i])).ne_zero,
    tensor_liouville_le_lem_152 (matrix_eq_lem_466 (matrix_eq_lem_466 d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.matrixDef_582 F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(matrix_linear_mem_lem_1384 R V F hσ hx).2, (matrix_linear_mem_lem_1384 R V' F' hσ' hx').2, sum_eq_lem_1106, sum_eq_lem_1106, show toR (T * φ * S') = sumDef T * sumDef φ * sumDef S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (ArtinGaloisNs1316.map F _).mul, (ArtinGaloisNs1316.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (sumDef φ), ← Matrix.map_mul, u]

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
