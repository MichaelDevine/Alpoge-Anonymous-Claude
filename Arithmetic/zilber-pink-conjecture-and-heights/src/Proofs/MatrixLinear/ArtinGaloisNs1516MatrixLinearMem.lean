import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixMatrix208
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixLinearExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
section
variable {n W : ℕ} {D H : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ}
  {y : IsPolynomialRingsEqPred490 H.n ℝ} {γ : matrixLinearDef_768 D.n} {γ' : matrixLinearDef_768 H.n}
namespace MatrixLinearNs1928
variable (I : MatrixLinearNs1928 n W D H l φ ψ c q)
include I
end MatrixLinearNs1928
theorem matrix_linear_mem_lem_1002 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun k => ∀ W D H l φ ψ c q, MatrixLinearNs1928 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (IsMultiplicativeSpectrumPoint H W y → IsMultiplicativeSpectrumPoint D (W ^ k) (submoduleMatrixMatrixDef_2 φ *ᵥ y + c)) ∧ (IsMultiplicativeSpectrumPoint D W (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) → IsMultiplicativeSpectrumPoint H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := matrix_linear_exists_lem_1390 w z n
  obtain ⟨c2, b⟩ := matrix_linear_eq_zero_lem_1444 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := a H W y (matrixMatrixDef_106 1) I.o' s (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans I.o.2.2.2))
      ((matrix_linear_eq_lem_6006 1 y).symm.trans ((congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, matrix_linear_le_lem_2088⟩ := I.matrix_linear_exists_lem_468 (k := c1 + 2) m (s1.trans (matrix_linear_le_lem_254 (computable_le_lem_16 I.o.IsCoreArithmeticEqPred2 (by omega)))) witt_subspace_eq_lem_2272
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.convex_measure_mem_lem_12 m).1 t1 (matrix_linear_le_lem_2088 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := a D W _ l I.o s I.L.i I.dl (I.L.convex_measure_mem_lem_12 m).2
  obtain ⟨k, linear_recurrence_eq_lem_476, e⟩ := I.L.deriv_norm_integral_le_lem_2 I.dp I.complexAnalyticDef_38 m
  refine b H _ y ((k • (submoduleMatrixMatrixDef_2 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ linear_recurrence_eq_lem_476).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • submoduleMatrixMatrixDef_2 ψ *ᵥ u, k • submoduleMatrixMatrixDef_2 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.linear_recurrence_iff_lem_14 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.matrixDef_4, I.L.matrix_linear_eq_zero_lem_944, add_zero] using
    apply_mem_span_image_of_mem_span (k • (submoduleMatrixMatrixDef_2 ψ).mulVecLin) witt_subspace_eq_lem_2272
end
variable {D H : PolynomialRingsNs280} {n W : ℕ} {T r : ℝ}
theorem matrix_linear_exists_lem_960 (h : MatrixLinearNs1016) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 33) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun k => ∀ W D l y, ConvexMeasureSitesNs2 n W D → D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 W l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) →
    ∃ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, matrix_linear_le_lem_1340 a.2.1
    ((matrix_linear_le_lem_1514 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem matrix_linear_exists_lem_236 (h : MatrixLinearNs1016) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 34) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun k => ∀ W D, ConvexMeasureSitesNs2 n W D → ∃ x, MatrixLinearReductionNs D (W ^ (k + 1)) x := (matrix_linear_exists_lem_960 h n).core_arithmetic_eq_lem_240 fun _ h W D o =>
  (h W D (matrixMatrixDef_106 1) _ o (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans o.2.2.2))
    ⟨matrix_linear_mem_lem_1022, by rw [matrix_eq_lem_926, matrix_eq_lem_1670, one_mulVec]⟩).imp fun _ a => a.2
theorem matrix_linear_iff_lem_966 (w : MatrixLinearNs1074) (h : MatrixLinearNs1016) (z : MatrixLinearNs1592) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 35) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun k => ∀ W D H l φ ψ c q Γ, MatrixLinearNs1928 n W D H l φ ψ c q → ConvexMeasureCellNs8 D Γ W →
    ∃ Γ', ConvexMeasureCellNs8 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ := by
  obtain ⟨c0, s⟩ := matrix_linear_exists_lem_1356 w n
  obtain ⟨c1, h⟩ := matrix_linear_exists_lem_236 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨matrix_linear_eq_lem_12938, w⟩ := w n
  obtain ⟨b, h_eq_hyp_5898, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (max ((c0 + 1 + 1) * n) (3 * matrix_linear_eq_lem_12938 + (1 + (n * 3 + 7))))) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * matrix_linear_eq_lem_12938 + (1 + (n * 3 + 7)) ≤ b := ⟨_, .polynomial_rings_prop_lem_664 le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, mvpolyPolyDef_720⟩ := h W H I.o'
  have abelianHeightsDef_260 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono abelianHeightsDef_260
  replace v : ConvexMeasureCellNs8 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans abelianHeightsDef_260⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v mvpolyPolyDef_720
  have t := I.o.IsCoreArithmeticEqPred2
  replace abelianHeightsDef_260 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (matrixLinearDef_768 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' ∧ matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', matrix_linear_eq_of_matrix_lem_470 e e', matrix_linear_eq_of_matrix_lem_470 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [matrixMatrixDef_106], by simp [matrixMatrixDef_106]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, matrix_eq_lem_272 e, matrix_eq_lem_272 f⟩ }
  have t1 : ∀ δ : H.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearReductionNs H W (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! matrix_linear_prop_lem_1406 (N := 1) (core_arithmetic_mem_lem_410 (inv_mem δ.2)).1 (inv_eq_right_inv (matrix_linear_mem_lem_2120 δ.1).2 ▸ mvpoly_poly_mem_lem_126 _) mvpolyPolyDef_720
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 coreArithmeticDef_2204 _ artin_galois_eq_lem_10278 using fun δ : H.core_arithmetic_eq_of_matrix_lem_476 3 => s2 l _ I.L.i (matrix_linear_eq_lem_4126 I.dl abelianHeightsDef_260) (I.L.convex_measure_mem_lem_12 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, core_arithmetic_eq_lem_20322, -⟩ := I.matrix_linear_exists_lem_468 (t1 δ).1 subset_rfl (matrix_linear_le_lem_1572 B trivial)
    exact IsConvexMeasureLePred100 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).IsCoreArithmeticEqPred2 (I.L.convex_measure_mem_lem_12 (t1 δ).1).1 (span_mono u1 core_arithmetic_eq_lem_20322) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (computable_le_lem_16 t mvpoly_poly_eq_lem_1986)))
  have j : Function.Injective fun a : H.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ'.subgroupOf (H.core_arithmetic_eq_of_matrix_lem_476 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) = matrixMatrixDef_106 (γ δ')⁻¹ * matrixMatrixDef_106 (γ δ) := matrix_eq_lem_940 _ _
    have e1 : matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) * l = l * matrixMatrixDef_106 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← coreArithmeticDef_2204, e, ← mul_one (p δ').1, ← (matrix_linear_mem_lem_2120 (γ δ')).1, ← mul_assoc (p δ').1, coreArithmeticDef_2204, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (matrix_linear_mem_lem_2120 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.tensor_liouville_le_lem_2 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have constantZero : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have linear_recurrence_eq_lem_500 := polynomial_rings_exists_lem_226 I.o.1 t ((matrix_linear_eq_lem_4614 (v.1 (g1 δ))).2 _ (I.L.convex_measure_mem_lem_12 (t1 δ).1).1) ((matrix_linear_eq_lem_4614 (v.1 (g1 δ'))).2 _ (I.L.convex_measure_mem_lem_12 (t1 δ').1).1)
      (e ▸ artin_galois_eq_lem_10278 δ) (artin_galois_eq_lem_10278 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 constantZero.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), matrix_eq_lem_940, ← mulVec_mulVec, ← mulVec_sub, matrix_linear_exists_lem_320 (matrix_linear_eq_lem_4614 (v.1 (g1 δ'))).1, ← matrix_eq_lem_926,
      show artin_galois_iff_lem_86 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (matrix_linear_eq_of_matrix_lem_550 e2 _) (I.matrix_linear_eq_zero_lem_1428 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.primeDef, I.L.matrixDef_4, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at linear_recurrence_eq_lem_500
    rw [derivDef_10, matrix_linear_eq_zero_lem_976, matrix_linear_eq_lem_6006, mulVec_mulVec, ← matrix_eq_lem_2850, show matrixMatrixDef_106 _ * matrixMatrixDef_106 δ'.1⁻¹ = matrixMatrixDef_106 γ' * matrixMatrixDef_106 δ.1⁻¹ from (matrix_eq_lem_940 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (matrix_eq_lem_940 _ _)), matrix_eq_lem_2850, ← mulVec_mulVec] at k
    have z0 := (matrix_linear_le_lem_368 (t1 δ').1).complex_analytic_le_lem_20 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ') *ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ.1⁻¹) *ᵥ y - submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k linear_recurrence_eq_lem_500 z0
    have linear_recurrence_eq_lem_320 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.complexAnalyticDef_38 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity)))
    have := (artin_galois_le_lem_212 t (by exact_mod_cast matrix_linear_le_lem_1514 I.o.2.2.2 le_rfl le_rfl matrix_linear_eq_lem_12938 : (W + W + 2 : ℝ) ^ matrix_linear_eq_lem_12938 ≤ _) linear_recurrence_eq_lem_320 (by positivity)).trans
      (computable_le_lem_16 (j := b + 1) t (polynomial_rings_eq_lem_4406.trans b.le_succ))
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at linear_recurrence_eq_lem_844
    exact (linear_recurrence_eq_lem_844.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.tensor_liouville_le_lem_2 (v.1 a) f
    Units.ext (matrix_linear_eq_of_matrix_lem_514 (matrix_linear_eq_of_ideal_lem (artinGaloisDef_56.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (combinatorics_graph_le_lem_3168 I.o.2.2.2 abelianHeightsDef_260 abelianHeightsDef_260 le_rfl c2)))⟩, fun _ => .rfl⟩
end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
