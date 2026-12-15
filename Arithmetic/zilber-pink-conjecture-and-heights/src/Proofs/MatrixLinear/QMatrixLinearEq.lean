import Proofs.CoreArithmetic.QCoreArithmeticMem
import Proofs.PolynomialRings.MatrixLinearNs826Iff160
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq
import Proofs.PolynomialRings.ArtinGaloisNs1548PolynomialRingsNs1260

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j n : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, CoreArithmeticNs226 p → Prop}
theorem matrix_linear_eq_of_prime_val_lem_2 (h : IsPrimeValExistsPred4 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : IsPrimeValExistsPred4 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem prime_eq_lem_202 (h : IsPrimeValExistsPred4 P) : PolynomialRingsNs402 fun p v => P p v.V := matrix_linear_eq_of_prime_val_lem_2 h fun _ _ _ _ a _ => a
theorem matrix_linear_eq_of_prime_lem_28 (h : PolynomialRingsNs402 R) (k : ∀ p v, p.Prime → R p v → R' p v) : PolynomialRingsNs402 R' := matrix_linear_eq_of_prime_val_lem_2 h fun p _ a _ b l => k p _ a (b l)
theorem matrix_linear_eq_lem_9710 (h : PolynomialRingsNs402 R) (k : PolynomialRingsNs402 R') : PolynomialRingsNs402 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem matrix_linear_eq_lem_5476 {ι : Type} [Finite ι] {R : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, PolynomialRingsNs402 (R i)) : PolynomialRingsNs402 fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem prime_coprime_val_eq_lem (h : 0 < N) : PolynomialRingsNs402 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem prime_val_mem_of_coprime_lem (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_of_prime_lem_42 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem matrix_linear_mem_lem_848 {c : ℂ} (h : IsAlgebraic ℚ c) : PolynomialRingsNs402 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine matrix_linear_eq_of_prime_lem_28 (prime_coprime_val_eq_lem (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, prime_val_mem_of_coprime_lem a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem prime_eq_lem_160 (h : PolynomialRingsNs402 R) : ComplexAnalyticNs6 R := ⟨⊥, inferInstance, matrix_linear_eq_of_prime_lem_28 h fun _ _ _ a _ => a⟩
theorem core_arithmetic_eq_of_prime_lem_18 (h : ComplexAnalyticNs6 R) (k : ∀ p v, p.Prime → R p v → R' p v) : ComplexAnalyticNs6 R' :=
  h.imp fun _ a => ⟨a.1, matrix_linear_eq_of_prime_lem_28 a.2 fun p v b c s => k p v b (c s)⟩
theorem core_arithmetic_eq_lem_14050 (h : ComplexAnalyticNs6 R) (k : ComplexAnalyticNs6 R') : ComplexAnalyticNs6 fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem matrix_linear_eq_lem_5428 (K : CoreArithmeticNs2402) [f : FiniteDimensional ℚ K] : ComplexAnalyticNs6 fun p v => ConvexMeasureNs1308 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : CoreArithmeticNs1920 n ℚ} {A B : CoreArithmeticNs1920 n ℤ}
def PolynomialRingsNs922 (l : ℕ) (α : CoreArithmeticNs1920 n ℚ) : Prop := ∃ (k : ℕ) (A : CoreArithmeticNs1920 n ℤ), matrixMatrixDef_106 A = (l : ℚ) ^ k • α
theorem matrix_linear_eq_lem_3676 (A : CoreArithmeticNs1920 n ℤ) : PolynomialRingsNs922 l (matrixMatrixDef_106 A) := ⟨0, A, by simp⟩
theorem matrix_linear_eq_lem_4920 {α : CoreArithmeticNs1920 D.n ℚ} (h : ArtinGaloisNs3002 D D (l ^ j) α) : PolynomialRingsNs922 l α := ⟨j, by simpa using core_arithmetic_exists_lem_394 h⟩
theorem tensor_liouville_eq_lem_746 : Eqv l M α α := ⟨0, 0, by simp⟩
theorem tensor_liouville_eq_lem_148 (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem tensor_liouville_eq_lem_122 (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem matrix_linear_eq_lem_9340 {δ δ' : CoreArithmeticNs1920 n ℚ} (a : PolynomialRingsNs922 l δ) (b : PolynomialRingsNs922 l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • matrixMatrixDef_106 _
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • matrixMatrixDef_106 A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem matrix_eq_lem_350 : matrixMatrixDef_106 (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem convex_measure_eq_lem_458 {δ : CoreArithmeticNs1920 n ℚ} (a : PolynomialRingsNs922 l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [matrix_eq_lem_350, mul_one] using matrix_linear_eq_lem_9340 a (matrix_linear_eq_lem_3676 1) h
theorem combinatorics_graph_eq_lem_4738 {δ : CoreArithmeticNs1920 n ℚ} (a : PolynomialRingsNs922 l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [matrix_eq_lem_350, one_mul] using matrix_linear_eq_lem_9340 (matrix_linear_eq_lem_3676 1) a h
theorem combinatorics_graph_eq_lem_1198 (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, PolynomialRingsNs1684.matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem matrix_eq_lem_2266 (h : MatrixLinearNs774 M A B) : ∃ W, matrixMatrixDef_106 A - matrixMatrixDef_106 B = (M : ℚ) • matrixMatrixDef_106 W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem coprime_eq_lem_22 (h : MatrixLinearNs774 M A B) : Eqv l M (matrixMatrixDef_106 A) (matrixMatrixDef_106 B) := let ⟨W, e⟩ := matrix_eq_lem_2266 h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem coprime_eq_lem_40 (c : M.Coprime l) (h : Eqv l M (matrixMatrixDef_106 A) (matrixMatrixDef_106 B)) : MatrixLinearNs774 M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def MatrixLinearNs2048 (V : ValuationSubring ℂ) (n : ℕ) : Subring (CoreArithmeticNs1920 n ℂ) := V.subtype.mapMatrix.range
theorem matrix_linear_iff_lem_822 {A : CoreArithmeticNs1920 n ℂ} : A ∈ MatrixLinearNs2048 V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem matrix_linear_mem_lem_2090 (A : CoreArithmeticNs1920 n ℤ) : coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) ∈ MatrixLinearNs2048 V n := matrix_linear_iff_lem_822.2 fun i j => by simp
theorem matrix_eq_lem_2252 (A B : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (A * B) = coeff_deg_sum_mem_lem A * coeff_deg_sum_mem_lem B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_2004 (A B : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (A - B) = coeff_deg_sum_mem_lem A - coeff_deg_sum_mem_lem B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem matrix_eq_lem_1030 (c : ℕ) (A : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem ((c : ℚ) • A) = (c : ℂ) • coeff_deg_sum_mem_lem A := Matrix.ext fun i j => by simp
theorem matrix_linear_mem_of_prime_coprime_lem {α : CoreArithmeticNs1920 D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α ∈ MatrixLinearNs2048 v.V D.n := matrix_linear_iff_lem_822.2 fun i j => by
  obtain ⟨A, e⟩ := core_arithmetic_exists_lem_394 h
  have := (v.V.valuation_le_one_iff _).2 (matrix_linear_iff_lem_822.1 (matrix_linear_mem_lem_2090 A) i j)
  rwa [e, matrix_eq_lem_1030, Matrix.smul_apply, smul_eq_mul, map_mul, prime_val_mem_of_coprime_lem hp c, one_mul, v.V.valuation_le_one_iff] at this
def AbelianHeightsNs490 (v : CoreArithmeticNs226 p) (j : ℕ) (A : CoreArithmeticNs1920 n ℂ) : Prop := ∃ W ∈ MatrixLinearNs2048 v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : CoreArithmeticNs1920 n ℂ}
theorem AbelianHeightsNs490.add (h : AbelianHeightsNs490 v j A) (k : AbelianHeightsNs490 v j B) : AbelianHeightsNs490 v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem AbelianHeightsNs490.core_arithmetic_mem_lem_6 (h : AbelianHeightsNs490 v j A) (k : B ∈ MatrixLinearNs2048 v.V n) : AbelianHeightsNs490 v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem AbelianHeightsNs490.r (h : AbelianHeightsNs490 v j A) (k : B ∈ MatrixLinearNs2048 v.V n) : AbelianHeightsNs490 v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem AbelianHeightsNs490.mvpoly_poly_eq_lem_14 (h : AbelianHeightsNs490 v j A) : AbelianHeightsNs490 v j (-A) := by simpa using h.core_arithmetic_mem_lem_6 (neg_mem (one_mem _))
theorem AbelianHeightsNs490.convexMeasureDef_16 (h : AbelianHeightsNs490 v j A) (e : B = A) : AbelianHeightsNs490 v j B := e ▸ h
theorem matrix_linear_eq_lem_6270 : AbelianHeightsNs490 v j (0 : CoreArithmeticNs1920 n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem matrix_linear_eq_lem_7130 {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 (p ^ j) A B) : AbelianHeightsNs490 v j (coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) - coeff_deg_sum_mem_lem (matrixMatrixDef_106 B)) := let ⟨W, e⟩ := matrix_eq_lem_2266 h
  ⟨_, matrix_linear_mem_lem_2090 W, by rw [← matrix_eq_lem_2004, e, matrix_eq_lem_1030, Nat.cast_pow]⟩
end
def IsAbsIffPred30 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0
structure MatrixLinearNs342 (D : PolynomialRingsNs280) (E : CoreArithmeticNs1920 D.n ℂ) : Prop where
  kl : ∀ x, IsAbsIffPred30 D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, ArtinGaloisNs3002 D D d α → coeff_deg_sum_mem_lem α * E = E * coeff_deg_sum_mem_lem α
def CoreArithmeticNs4006 (v : CoreArithmeticNs226 p) (E : CoreArithmeticNs1920 D.n ℂ) : Prop := E ∈ MatrixLinearNs2048 v.V D.n ∧ ∀ (C : D.LinearRecurrenceNs6) σ y y' u j N, C.SchemesCurvesNs244 σ y y' u → 0 < N → p ^ j ∣ N →
  AbelianHeightsNs490 v j (coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) * E - E * coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)))
theorem artin_galois_eq_lem_9362 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : CoreArithmeticNs1920 D.n R} (h : MatrixLinearNs2814 D.L g) : MatrixLinearNs2814 D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ matrixDef_478 D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ matrixDef_478 D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, matrix_eq_lem_2750, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem mvpolyPolySuppDef_10 {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem matrix_linear_exists_lem_22 {e : CoreArithmeticNs1920 D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (matrix_linear_eq_lem_13958 : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → CoreArithmeticNs1920 D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (Z i)) := by
  obtain ⟨k, b, φ, matrixLinearDef_184, hb⟩ := mvpolyPolySuppDef_10 (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 IsConvexMeasureExistsPred82 _ using fun i => MatrixLinearNs806.core_arithmetic_exists_lem_184 (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (matrixLinearDef_184 i)) (natCast_mem _ _)),
    fun i x => matrix_eq_lem_362 ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := matrix_linear_eq_lem_13958 fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (matrix_eq_lem_2750 D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, IsConvexMeasureExistsPred82, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IsConvexMeasureExistsPred82, matrix_eq_lem_1030, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem matrix_linear_iff_of_submodule_lem_24 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (D : PolynomialRingsNs280) : ∃ E, MatrixLinearNs342 D E ∧ PolynomialRingsNs402 fun _ v => CoreArithmeticNs4006 v E := by
  obtain ⟨e, matrix_linear_eq_lem_2184, al, cm, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨sq, matrix_linear_eq_lem_13958, -⟩ := e2 D e matrix_linear_eq_lem_2184
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have mvpoly_poly_eq_lem_1066 : ∀ y, r e *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace matrix_linear_eq_lem_13958 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := matrix_linear_eq_lem_13958
  obtain ⟨k, a, Z, a1, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_22 (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (matrix_linear_eq_lem_13958 x).1.trans (matrix_linear_eq_lem_13958 x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_5476 fun i => matrix_linear_mem_lem_848 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [matrix_linear_ne_zero_lem_38]; exact sum_mem fun i _ => matrix_linear_iff_lem_822.2 fun s t => mul_mem (h i) (matrix_linear_iff_lem_822.1 (matrix_linear_mem_lem_2090 _) s t)), fun C σ y y' u j N m MatrixLinearNs996 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => matrix_linear_eq_zero_lem_210 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_2184.1 y t, ← mvpoly_poly_eq_lem_1066, ← (matrix_linear_eq_lem_13958 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (matrix_linear_eq_lem_13958 x).2, ← mulVec_mulVec, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from
      funext fun s => by simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite], mvpoly_poly_eq_lem_1066, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ mvpoly_poly_eq_lem_10 w = 0) (fun y t => by rw [matrix_eq_lem_1910, neg_eq_zero]; exact h y t)
      (by rw [show mvpoly_poly_eq_lem_10 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show mvpoly_poly_eq_lem_10 (w + w') = mvpoly_poly_eq_lem_10 w + mvpoly_poly_eq_lem_10 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show mvpoly_poly_eq_lem_10 (c • w) = (c : ℂ) • mvpoly_poly_eq_lem_10 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (matrix_linear_eq_lem_2184.2 _).1
  · obtain ⟨β, -, -, b⟩ := core_arithmetic_exists_lem_1094 h
    have := congrArg r (cm (submoduleMatrixMatrixDef_2 α) ⟨⟨isUnit_det_of_right_inverse ((matrix_eq_lem_2850 α β).symm.trans (by rw [b]; exact matrix_eq_lem_870)),
      artin_galois_eq_lem_9362 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (submoduleMatrixMatrixDef_2 α) = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, matrix_linear_ne_zero_lem_38, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (AbelianHeightsNs490 v j) (fun _ _ => AbelianHeightsNs490.add) matrix_linear_eq_lem_6270 fun i _ => ((matrix_linear_eq_lem_7130 (core_arithmetic_eq_lem_21510 c (matrix_eq_lem_450
      (MatrixLinearSizeNs D C σ y y' u m _ (matrix_linear_mem_lem_1776 i) N MatrixLinearNs996)))).core_arithmetic_mem_lem_6 (B := a i • 1) (matrix_linear_iff_lem_822.2 fun s t => mul_mem (h i) (matrix_linear_iff_lem_822.1 (one_mem _) s t))).convexMeasureDef_16 ?_
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_2252, matrix_eq_lem_2252, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : CoreArithmeticNs1920 D.n ℂ} (P : MatrixLinearNs342 D E) (i : CoreArithmeticNs4006 v E) {α β γ : CoreArithmeticNs1920 D.n ℚ} {A B U : CoreArithmeticNs1920 D.n ℤ}
include P i
theorem combinatorics_graph_iff_lem_384 : MatrixLinearNs2764 v D j α β ↔ AbelianHeightsNs490 v j ((coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β) * E) := by
  rw [← matrix_eq_lem_2004]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (matrix_linear_iff_lem_822.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => matrix_linear_iff_lem_822.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, matrix_linear_iff_lem_822.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem matrix_linear_eq_lem_5786 (h : CoreArithmeticNs3388 v N j α β) : CoreArithmeticNs3388 v N j β α :=
  ⟨tensor_liouville_eq_lem_148 h.1, (combinatorics_graph_iff_lem_384 P i).2 (((combinatorics_graph_iff_lem_384 P i).1 h.2).mvpoly_poly_eq_lem_14.convexMeasureDef_16 (by noncomm_ring))⟩
theorem matrix_linear_eq_lem_13402 (h : CoreArithmeticNs3388 v N j α β) (k : CoreArithmeticNs3388 v N j β γ) : CoreArithmeticNs3388 v N j α γ :=
  ⟨tensor_liouville_eq_lem_122 h.1 k.1, (combinatorics_graph_iff_lem_384 P i).2 ((((combinatorics_graph_iff_lem_384 P i).1 h.2).add ((combinatorics_graph_iff_lem_384 P i).1 k.2)).convexMeasureDef_16 (by noncomm_ring))⟩
theorem matrix_linear_eq_lem_7030 (h : MatrixLinearNs774 (N * p ^ j) A B) : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 A) (matrixMatrixDef_106 B) :=
  ⟨coprime_eq_lem_22 (core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) h), (combinatorics_graph_iff_lem_384 P i).2 ((matrix_linear_eq_lem_7130 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem matrix_linear_mem_lem_992 (U : CoreArithmeticNs1920 D.n ℤ) (h : CoreArithmeticNs3388 v N j α β) : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 U * α) (matrixMatrixDef_106 U * β) :=
  ⟨convex_measure_eq_lem_458 (matrix_linear_eq_lem_3676 U) h.1, (combinatorics_graph_iff_lem_384 P i).2 ((((combinatorics_graph_iff_lem_384 P i).1 h.2).core_arithmetic_mem_lem_6 (matrix_linear_mem_lem_2090 U)).convexMeasureDef_16 (by rw [matrix_eq_lem_2252, matrix_eq_lem_2252]; noncomm_ring))⟩
theorem matrix_linear_eq_lem_14044 (g : matrixLinearDef_768 D.n) (k : g ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : CoreArithmeticNs3388 v N j α β) : CoreArithmeticNs3388 v N j (α * matrixMatrixDef_106 g.1) (β * matrixMatrixDef_106 g.1) :=
  ⟨combinatorics_graph_eq_lem_4738 (matrix_linear_eq_lem_3676 _) h.1, (combinatorics_graph_iff_lem_384 P i).2 ((((combinatorics_graph_iff_lem_384 P i).1 h.2).r (matrix_linear_mem_lem_2090 g.1)).convexMeasureDef_16 (by
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← sub_mul, mul_assoc, P.hk _ _ (core_arithmetic_exists_lem_732 k).choose_spec, mul_assoc]))⟩
theorem matrix_linear_eq_lem_3412 (c : AbelianHeightsNs490 v j (coeff_deg_sum_mem_lem (matrixMatrixDef_106 U) * E - E * coeff_deg_sum_mem_lem (matrixMatrixDef_106 U))) (h : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 A) (matrixMatrixDef_106 B)) : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 (A * U)) (matrixMatrixDef_106 (B * U)) := by
  rw [matrix_eq_lem_1324, matrix_eq_lem_1324]
  exact ⟨combinatorics_graph_eq_lem_4738 (matrix_linear_eq_lem_3676 _) h.1, (combinatorics_graph_iff_lem_384 P i).2 (((((combinatorics_graph_iff_lem_384 P i).1 h.2).r (matrix_linear_mem_lem_2090 U)).add (c.core_arithmetic_mem_lem_6 (sub_mem (matrix_linear_mem_lem_2090 A) (matrix_linear_mem_lem_2090 B)))).convexMeasureDef_16 (by
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252]; noncomm_ring))⟩
theorem mvpoly_poly_tot_deg_ne_zero_lem_6 : MatrixLinearNs2764 v D 0 (matrixMatrixDef_106 A) (matrixMatrixDef_106 B) := (combinatorics_graph_iff_lem_384 P i).2 ⟨_, mul_mem (sub_mem (matrix_linear_mem_lem_2090 A) (matrix_linear_mem_lem_2090 B)) i.1, by simp⟩
omit P i
theorem matrix_linear_mem_lem_660 (c : M ∣ N) (h : CoreArithmeticNs3388 v N j α β) : CoreArithmeticNs3388 v M j α β := ⟨combinatorics_graph_eq_lem_1198 c h.1, h.2⟩
theorem coprime_mem_lem_2 {g : matrixLinearDef_768 D.n} (h : g ∈ convex_measure_le_lem_54 v D N j) : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 g.1) (matrixMatrixDef_106 1) := ⟨coprime_eq_lem_22 (core_arithmetic_mem_lem_1012 h.1), matrix_eq_lem_350 (n := D.n) ▸ h.2⟩
theorem matrix_linear_mem_of_coprime_lem_8 {g : matrixLinearDef_768 D.n} (c : N.Coprime p) (k : g ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : CoreArithmeticNs3388 v N j (matrixMatrixDef_106 g.1) (matrixMatrixDef_106 1)) : g ∈ convex_measure_le_lem_54 v D N j :=
  ⟨core_arithmetic_exists_lem_1084 k (coprime_eq_lem_40 c h.1), matrix_eq_lem_350 (n := D.n) ▸ h.2⟩

end PureShimura.MatrixLinearNs832.Q
