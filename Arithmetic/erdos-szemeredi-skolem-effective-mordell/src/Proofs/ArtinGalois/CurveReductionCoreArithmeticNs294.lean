module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs2676
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart13
public import Proofs.CoreArithmetic.CurveReductionDerivEq512
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart8
public import Proofs.ArtinGalois.CurveReductionDerivCoeffEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K]

variable {M : CoreArithmeticNs3300 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
structure CoreArithmeticNs312.CoreArithmeticNs294 (D : CoreArithmeticNs312 p k) (c c' : ArtinGaloisNs228 M E) : Prop where
  sum_eq_lem_1440 : D.G = c.G
  CombinatoricsGraphNs350 : ArtinGaloisNs1122 (M.red c.x) (M.red c.y) (coeff_nat_deg_mem_lem c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  artin_galois_eq_lem_1140 : D.m ∣ 1 - D.a * D.n
  good : ∀ P : CoreArithmeticNs226 k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.CoreArithmeticNs3170 P
  prop_fld_1442 : ∀ P : CoreArithmeticNs226 k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.CoreArithmeticNs3170 P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (polynomial_rings_eq_lem_1032 (coeff_nat_deg_mem_lem D.G) (coeff_nat_deg_mem_lem D.den) (coeff_nat_deg_mem_lem D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem MatrixLinearNs2676.artin_galois_eq_lem_8678 (F : MatrixLinearNs2676 M E) (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12) {D : CoreArithmeticNs312 p k}
    {c c' : ArtinGaloisNs228 M E} (hD : D.CoreArithmeticNs294 c c') {h : K} (hh : h ∈ submoduleDef_316 k M.ArtinGaloisStruct12 (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.matrixLinearDef_586 h = D.value_2 B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.CombinatoricsGraphNs350.transcendental
  have coeff_ne_zero_of_val_lem : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := coeff_ne_zero_of_val_lem _ hD.ne_zero
  have h_step_hyp_62116 : aeval x D.m ≠ 0 := coeff_ne_zero_of_val_lem _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.core_arithmetic_eq_zero_lem_118
  obtain ⟨φ', hφ'⟩ := c'.core_arithmetic_eq_zero_lem_118
  let ψ : CoreArithmeticNs226 k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.LinearRecurrenceNs E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).core_arithmetic_prop_lem_50 (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.prop_fld_1442 P hP).core_arithmetic_prop_lem_50 (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.IsMatrixLinearIffPred82 E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).matrix_linear_eq_lem_10104 hx
    · exact (hD.prop_fld_1442 P hP).matrix_linear_eq_lem_10104 hx
  have hfin : {P | (ψ P).IsAbsPropPred c.x ≠ 0}.Finite := by
    refine ((convex_measure_lt_lem_4 (k := k) hx0).union (convex_measure_lt_lem_4 (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.matrix_linear_eq_of_abs_lem_12 hx hc hh c.IsMvpolyPolyExistsPred114 hψ hfin]
  set g := h / matrixLinearDef_196 k M.ArtinGaloisStruct12 x ^ (p + 1) * φ'.IsAbsPropPred c.x
  have hoff : ((h / matrixLinearDef_196 k M.ArtinGaloisStruct12 x ^ (p + 1)) • fun P => (ψ P).IsAbsPropPred c.x) = IsCoreArithmeticLePred222 x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, IsCoreArithmeticLePred222, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.artin_galois_eq_lem_1140
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have mvpoly_poly_ideal_exists_lem_42 := core_arithmetic_eq_lem_8254 (M := M) (artin_galois_eq_lem_9070 hx) ((artin_galois_iff_lem_552 hx).1 c.IsMvpolyPolyExistsPred114)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.sum_eq_lem_1440] at mvpoly_poly_ideal_exists_lem_42
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (polynomial_rings_eq_lem_1032 (coeff_nat_deg_mem_lem D.G) (coeff_nat_deg_mem_lem D.den) (coeff_nat_deg_mem_lem D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have h_eq_hyp_322 : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * coreArithmeticDef_982 D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.IsAbsPropPred c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.IsAbsPropPred c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * mvpoly_poly_ideal_exists_lem_42
  have hg : ∀ P : CoreArithmeticNs226 k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [h_eq_hyp_322, Valuation.map_neg]
    exact artin_galois_le_lem_358 P hP (artin_galois_le_lem_34 P (core_arithmetic_eq_lem_8456 c.monic) c.coeff_iff_lem_18 hP) _
  rw [core_arithmetic_eq_lem_6664 c.IsMvpolyPolyExistsPred114 hab (by omega) hg]
  have matrix_linear_eq_lem_9940 : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.mvpolyPolyMvpolyDef_170 B r) := by
    simp only [CoreArithmeticNs312.mvpolyPolyMvpolyDef_170, map_mul, map_pow, aevalAeval_C] at h_eq_hyp_322 ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * h_eq_hyp_322 +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * matrix_linear_eq_lem_9940
  have h_step_hyp_52800 : ArtinGaloisNs1122 x y (coeff_nat_deg_mem_lem D.G) := hD.sum_eq_lem_1440 ▸ hD.CombinatoricsGraphNs350
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have h_ne_zero_hyp_1726 : aeval ξ D.m ≠ 0 := fun h0 => h_step_hyp_62116 (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.mvpolyPolyMvpolyDef_170 B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have matrix_linear_mem_lem_1702 : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.mvpolyPolyMvpolyDef_170 B r * derivative (coeff_nat_deg_mem_lem D.G)) %ₘ coeff_nat_deg_mem_lem D.G).coeff
        ((coeff_nat_deg_mem_lem D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, h_step_hyp_52800.deriv_coeff_nat_deg_eq_lem_14 c.IsMvpolyPolyExistsPred114, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [coeff_nat_deg_eq_lem_36 c.IsMvpolyPolyExistsPred114 (hD.monic.pow p) matrix_linear_mem_lem_1702, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end Arithmetic2.CurveReduction
