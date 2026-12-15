import Proofs.MatrixLinear.MatrixLinearNs2118MatrixLinearSubmodule
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {κ κ' : Type} {β β' : ℝ}

theorem polynomial_rings_lt_lem_86 {x : κ → ℂ} {x' : κ' → ℂ} (h : CoreArithmeticNs86 β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : CoreArithmeticNs86 β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ PureShimura.W.MatrixLinearNs852.mono (a.2 j) l⟩⟩
theorem polynomial_rings_prop_lem_952 {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have l : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have e : D.core_arithmetic_eq_of_matrix_lem_476 M ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((card_abs_eq_lem_4 D M).1 γ).trans ((and_iff_right (polynomial_rings_eq_lem_90 i)).trans (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [ConvexMeasureCellNs8, ← Subgroup.inf_relIndex_right, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, pow_two]
theorem submodulePrimeAbsDef : IsMatrixLinearEqPred1064 := fun core_arithmetic_prop_lem_3956 artin_galois_eq_lem_6500 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨polynomial_rings_lt_lem_158, val_fld_3528⟩, h1⟩ := core_arithmetic_prop_lem_3956 D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := artin_galois_eq_lem_6500 η val_fld_3528 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : PolynomialRingsNs1260 fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : PolynomialRingsNs1260 fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, polynomial_rings_lt_lem_158, fun D ι X t s hn b E M w B m0 abelian_heights_eq_lem_2914 ⟨k, hk⟩ => ?_⟩
  have linear_recurrence_eq_lem_486 : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k polynomial_rings_lt_lem_158
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have witt_subspace_eq_lem_336 := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 abelian_heights_eq_lem_2914
  obtain ⟨r, z, w', v, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := h2 D ι X t s hn b E _ _ _ w _ F (polynomial_rings_prop_lem_952 m0 abelian_heights_eq_lem_2914) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, matrix_linear_mem_lem_1776, ⟨fun i => core_arithmetic_iff_lem_556.1 (matrix_linear_ne_zero_lem_38.1 i), fun f h => matrix_linear_ne_zero_lem_38.2 f (core_arithmetic_iff_lem_556.2 h)⟩, matrix_linear_mem_lem_616.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), polynomialRingsDef_754, fun l y u e x v0 z0 =>
      polynomial_rings_lt_lem_86 (h_step_hyp_15942 l y (matrix_linear_le_lem_2302 u (by omega)) e (abelian_heights_le_lem_1046 x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
