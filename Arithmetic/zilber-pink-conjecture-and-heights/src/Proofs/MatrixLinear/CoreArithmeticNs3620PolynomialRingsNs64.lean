import Proofs.MatrixLinear.CoreArithmeticNs3620ArtinGaloisMem
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs170MatrixEq1324
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs3620
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs1270 W Ab Filter Topology PadicInt
open ArtinGaloisNs880.M hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open MatrixLinearNs2372 (AbelianHeightsNs14 combinatoricsGraphDef_32 artinGaloisDef_132)
open ArtinGaloisNs880 (LinearRecurrenceNs94 MatrixLinearNs2044 matrix_linear_prop_lem_28)
open E (AlgClosureLoc10)
open MatrixLinearNs806.MatrixLinearNs812 (core_arithmetic_le_lem_14 matrix_eq_lem_768)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev PolynomialRingsNs64 (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem convexMeasureDef_642 (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem abelianHeightsDef_526 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem tendsto_prop_of_matrix_lem_2 {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (convexMeasureDef_642 _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem artin_galois_eq_of_mvpoly_poly_lem_104 {G X : CoreArithmeticNs1920 n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : PolynomialRingsNs64 G X) (q : PolynomialRingsNs64 b Λ) (r : IsPolynomialRingsEqPred490 n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : CoreArithmeticNs3798 n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (tendsto_prop_of_matrix_lem_2 q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {σ : LinearRecurrenceNs94} {a : CoreArithmeticNs1920 D.n ℤ_[l]}
  {b : AbelianHeightsNs14 g ℤ_[l]} {k : AlgClosureLoc10} (P : CoreArithmeticNs226 l)
theorem artin_galois_exists_of_det_lem_2 {G : CoreArithmeticNs1920 D.n ℚ_[l]} {b Λ : AbelianHeightsNs14 g ℚ_[l]} {x} (p : PolynomialRingsNs64 G (ad D.L _ x)) (q : PolynomialRingsNs64 b Λ) (k : ∀ z ∈ core_arithmetic_le_lem U, G.map P.j *ᵥ z ∈ core_arithmetic_le_lem U ∧
    b.map P.j * coreArithmeticDef_1672 ρ ℂ z = coreArithmeticDef_1672 ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ core_arithmetic_le_lem U, Λ.map P.j * coreArithmeticDef_1672 ρ ℂ z - coreArithmeticDef_1672 ρ ℂ z * Λ.map P.j = coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  matrix_linear_mem_lem_1952 P.j fun z m => artin_galois_eq_of_mvpoly_poly_lem_104 p q (coreArithmeticDef_1672 ρ _) (W := polynomialRingsDef_2 P.j (core_arithmetic_le_lem U)) (fun z m => ⟨matrix_linear_mem_of_submodule_lem_238 (sum_eq_lem_322 _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, matrix_linear_eq_of_matrix_lem_748, sum_eq_lem_322]; exact (k _ m).2)⟩) _ (matrix_linear_mem_of_submodule_lem_238 (matrix_linear_mem_lem_2814 _ z) (submodule_le_lem_112 m))
theorem artin_galois_prop_lem_1268 {u : ℕ → CoreArithmeticNs1920 D.n ℤ} (r : ∀ j, matrix_linear_exists_lem_470 j a = separable_eq_lem_16 _ (u (l ^ j))) : MatrixLinearNs2860 u (matrix_linear_prop_lem_28 a) :=
  fun j => (norm_iff_lem_30 (b := deriv_coeff_abs_mem_lem _)).2 ((r j).trans (matrix_zmod_iff_lem_10 _).symm)
theorem witt_subspace_eq_lem_336 : matrix_linear_prop_lem_28 (1 : CoreArithmeticNs1920 n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem matrix_linear_le_lem_500 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (m : MatrixLinearNs2044 C σ y y a) (s : σ ∈ IsPolynomialRingsEqPred380 k) (o : matrix_linear_exists_lem_470 2 a = matrix_linear_exists_lem_470 2 1) : ∃ x, PolynomialRingsNs64 (matrix_linear_prop_lem_28 a) (ad D.L _ x) ∧
    matrix_linear_prop_lem_28 a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ tensorLiouvilleDef_12 C k y P := by
  obtain ⟨A, h⟩ := (matrixLinearDef_900 l _ P.j).1 (matrix_linear_prop_lem_28 a) (witt_subspace_eq_lem_336 (n := D.n) (l := l) ▸ norm_iff_lem_30.2 o)
  obtain ⟨h1, -, h2⟩ := (matrixLinearDef_900 l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem fun x => (artin_galois_eq_of_mvpoly_poly_lem_104 h2 h2 (matrixDef_478 D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, artin_galois_eq_lem_9362 Coe.ringHom (witt_subspace_eq_lem_380 m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, artin_galois_prop_lem_1268 r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (i : C.ArtinGaloisNs846 k y) : ∃ E : AlgClosureLoc10, FiniteDimensional ℚ E ∧ ∀ σ ∈ IsPolynomialRingsEqPred380 E, ∀ a : CoreArithmeticNs1920 D.n ℤ_[l], MatrixLinearNs2044 C σ y y a →
    matrix_linear_exists_lem_470 2 a = matrix_linear_exists_lem_470 2 1 := (fin D C k y i _ idealSumDef).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (core_arithmetic_eq_lem_17568 m q.1 idealSumDef dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem finrankSubmoduleDef_2 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) : PolynomialRingsNs606.sum_eq_lem_6 l C k y ≤ polynomialRingsDef_2 P.j (Submodule.span ℂ
    {b | ∃ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, ∃ a ∈ tensorLiouvilleDef_12 C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, MatrixLinearNs996, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (sum_eq_lem_322 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := witt_subspace_dvd_lem_40 (p := l) m
  obtain rfl : G = matrix_linear_prop_lem_28 a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (artin_galois_prop_lem_1268 r k i j)) abelianHeightsDef_526))
  have tensorPower : ∀ M, MatrixLinearNs2044 C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact artin_galois_eq_lem_122 (mk_iff.2 ⟨u, m, r⟩) h
  have h_step_hyp_35734 : ∀ M, matrix_linear_prop_lem_28 (a ^ M) = matrix_linear_prop_lem_28 a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (tendsto_prop_of_matrix_lem_2 h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, core_arithmetic_le_lem_5014⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos MatrixLinearNs996 (idealSumDef (p := l) (j := j)))
  obtain ⟨z, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_le_lem_500 P matrixLinearDef_900 (tensorPower M) (pow_mem (show σ ∈ IsPolynomialRingsEqPred380 k from s) _) (norm_iff_lem_30.1 (by rwa [h_step_hyp_35734, witt_subspace_eq_lem_336, ← core_arithmetic_le_lem_5014]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := matrix_inj_exists_lem D.mem ((tendsto_nhds_unique matrix_linear_mem_lem_1776 (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, h_step_hyp_35734, ← core_arithmetic_le_lem_5014, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (convexMeasureDef_642 j),
        mul_comm (l ^ i), mul_assoc])).trans (matrix_linear_eq_zero_lem_1314 _ _).symm)
  exact ((polynomialRingsDef_2 P.j _).smul_mem_iff (x := x) (convexMeasureDef_642 j)).1 (matrix_linear_mem_of_submodule_lem_238 rfl matrix_linear_ne_zero_lem_38))
open MvPolynomial in
theorem matrix_linear_exists_lem_1318 {S : WittSubspaceNs1120} (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (pl : IsValIffPred16) (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (ht : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S) (i : (S.C D).ArtinGaloisNs846 k y) :
    ∀ W ≤ core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)), (∀ a ∈ tensorLiouvilleDef_12 (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : LinearRecurrenceNs94, ∃ s : List (CoreArithmeticNs1920 D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, artinGaloisDef_1418, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, matrix_linear_mem_lem_1776, rfl, matrix_linear_ne_zero_lem_38⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => matrix_linear_iff_lem_426.2) (matrix_linear_mem_lem_1776 j).1,
    (matrix_linear_mem_lem_1776 j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)))
  let A := LinearMap.toMatrix' ((D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := submodule_le_lem_38 (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = mvpoly_poly_eq_lem_10 _
    rw [matrix_eq_lem_1794]
    exact (sum_eq_lem_322 (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (IsMatrixSumEqPred2 t.symm w ▸ matrix_linear_mem_lem_378 t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ polynomialRingsDef_2 (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : CoreArithmeticNs1920 D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : ∀ M : CoreArithmeticNs1920 D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 _).symm.trans (matrix_linear_ne_zero_lem_38 A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := witt_subspace_dvd_lem_40 (p := l) mu
      have matrix_eq_lem_2602 := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_le_lem_500 P matrixLinearDef_900 matrix_eq_lem_2602 (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a matrix_eq_lem_2602)
      have o : φ (((matrix_linear_prop_lem_28 a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (matrix_linear_mem_of_submodule_lem_238
        ((sum_eq_lem_322 _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (artin_galois_exists_of_submodule_lem (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ core_arithmetic_le_lem_5742) (artin_galois_mem_lem_616 P.j (fun _ e => e ▸ Algebra.subset_adjoin (matrix_sum_eq_lem_132 _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (abelianHeightsDef_526 (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((PolynomialRingsNs1684.matrixMatrixDef_106 (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, PolynomialRingsNs1684.matrixMatrixDef_106], matrix_linear_ne_zero_of_mvpoly_poly_lem_16, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (artin_galois_prop_lem_1268 r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← core_arithmetic_eq_lem_15176, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((polynomialRingsDef_2 (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290]
  congr 3
  module

omit hl in
theorem matrix_eq_lem_1402 {c : AbelianHeightsNs14 g ℂ} (h : ∀ A : AbelianHeightsNs14 g ℚ, MatrixLinearNs2372.PolynomialRingsNs660 A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : AbelianHeightsNs14 g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [MatrixLinearNs2372.PolynomialRingsNs660, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_13044)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : MatrixLinearNs2372.ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (s : MatrixLinearNs806.IsInjSumIffPred D ρ π)
include s
open MatrixLinearNs806 MatrixLinearNs806.CoreArithmeticNs170 in
theorem matrix_linear_eq_lem_11730 (hk : IsMatrixLinearExistsPred430) (mvpolyPolyIdealDef_138 : MatrixLinearNs806.MatrixLinearNs1270) (sk : IsPolynomialRingsExistsPred170) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v) (c : MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1)
    (hb : ∀ j, polynomial_rings_eq_lem_3886 j b = MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 _ (v (l ^ j))) : ∃ a : CoreArithmeticNs1920 D.n ℤ_[l], MatrixLinearNs2044 C σ (π τ) (π τ) a ∧
      ∀ x, b.map (matrixDetDef_42 P) * coreArithmeticDef_1672 ρ ℂ x = coreArithmeticDef_1672 ρ ℂ (a.map (matrixDetDef_42 P) *ᵥ x) * b.map (matrixDetDef_42 P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, submodule_eq_lem_196, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, wittMvpolyPolyDef_84⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ submodule_eq_lem_196).1
  have o : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, submoduleMatrixMatrixDef_2 (1 : CoreArithmeticNs1920 D.n ℚ) *ᵥ x = x := fun x => by rw [matrix_eq_lem_870, one_mulVec]
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hk D D (matrixLinearDef_1564 C) T σ 1 _ y' (π τ) u w (mvpolyPolyIdealDef_138 g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (matrix_abs_lt_lem_2 D T _ _ _ _ submodule_eq_lem_196).1
  have matrix_linear_eq_lem_2250 : CoreArithmeticNs3900 u := fun N N' a b => (p.core_arithmetic_ne_zero_lem_468 N N' a b).1
  have mvpolyPolyDef_574 : CoreArithmeticNs3900 w := fun N N' a b => (q.core_arithmetic_ne_zero_lem_468 N N' a b).1
  have val_eq_of_prime_lem_22 : artinGaloisDef_8 u * artinGaloisDef_8 u' = 1 := (matrix_eq_lem_62 _ _).symm.trans ((matrix_inj_eq_lem_12 fun N a => (p.inv N a).2).trans core_arithmetic_eq_lem_19852)
  have IsSumEqZeroPred24 : artinGaloisDef_8 w * artinGaloisDef_8 w' = 1 := (matrix_eq_lem_62 _ _).symm.trans ((matrix_inj_eq_lem_12 fun N a => (q.inv N a).2).trans core_arithmetic_eq_lem_19852)
  rw [matrix_iff_lem_62 matrix_linear_eq_lem_2250 mvpolyPolyDef_574, MatrixLinearNs806.matrix_eq_lem_186, mul_one] at polynomial_rings_eq_lem_4406
  obtain ⟨β', i, i'⟩ := complex_analytic_prop_lem_94 mvpoly_poly_eq_lem_1986.1 mvpoly_poly_eq_lem_1986.2.1
  obtain ⟨B, rfl⟩ := matrix_linear_exists_of_coprime_lem_2 (β := β) (mvpolyPolyDef_574.mul fun N N' a b => (p.core_arithmetic_ne_zero_lem_468 N N' a b).2) (by rw [matrix_eq_lem_62, polynomial_rings_eq_lem_4406, mul_assoc, val_eq_of_prime_lem_22, mul_one])
  obtain ⟨B', rfl⟩ := matrix_linear_exists_of_coprime_lem_2 (β := β') (matrix_linear_eq_lem_2250.mul fun N N' a b => (q.core_arithmetic_ne_zero_lem_468 N N' a b).2) (by
    rw [matrix_eq_lem_62, ← mul_one (MatrixLinearNs806.injDef_100 β'), ← IsSumEqZeroPred24, polynomial_rings_eq_lem_4406, ← mul_assoc, ← mul_assoc, ← MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_1010, i', MatrixLinearNs806.matrix_eq_lem_186, one_mul])
  have gg : B * B' = 1 := matrix_eq_lem_362 ((matrix_eq_lem_1324 _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (matrix_zmod_iff_lem_18 ((CoreArithmeticNs3900.const B).mul matrix_linear_eq_lem_2250) mvpolyPolyDef_574).2 (by rw [matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, polynomial_rings_eq_lem_4406])
  have ac : arithmeticAction ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((card_abs_eq_lem_4 D 3).1 _).2 ⟨⟨fun x => matrix_eq_lem_362 (by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, core_arithmetic_eq_lem_19866, core_arithmetic_eq_lem_19866, matrix_linear_eq_of_matrix_lem_974]; exact mvpoly_poly_eq_lem_1986.2.2.1 _), ac ▸ (matrix_linear_mem_lem_14 D D _ mvpoly_poly_eq_lem_1986).1⟩, core_arithmetic_dvd_lem_168 (matrix_eq_lem_450
      (by simpa only [mul_one] using artin_galois_prop_lem_720 B wittMvpolyPolyDef_84))
      (core_arithmetic_dvd_lem_168 (cg 3 three_pos) (T.wf _ _ _ _ submodule_eq_lem_196).2.2.1)⟩)).1
  rw [ac, ← polynomial_rings_eq_lem_3516] at mk
  obtain ⟨a, r⟩ := witt_subspace_dvd_lem_40 (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have submoduleDef_184 : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, x ∈ core_arithmetic_le_lem ⊤ := fun x => convex_measure_iff_lem_52.2 fun _ => trivial
  rw [← e2 _ (submoduleDef_184 _), ← e2 _ (submoduleDef_184 _)]
  refine (submodule_iff_lem_14 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (matrixDetDef_42 P)) ∘ₗ core_arithmetic_le_lem_14 ℂ E) (LinearMap.mulRight ℂ (b.map (matrixDetDef_42 P)) ∘ₗ
    core_arithmetic_le_lem_14 ℂ E ∘ₗ (a.map (matrixDetDef_42 P)).mulVecLin))).2 (fun x _ => ?_) (submoduleDef_184 x)
  have e : b * core_arithmetic_le_lem_14 _ E (matrix_linear_eq_of_matrix_lem_1332 _ x) = core_arithmetic_le_lem_14 _ E (a *ᵥ matrix_linear_eq_of_matrix_lem_1332 _ x) * b := matrix_zmod_exists_lem_10 fun j => by
    have := MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 (hw _ (idealSumDef (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, polynomial_rings_eq_lem_3886 j (core_arithmetic_le_lem_14 _ E x) = core_arithmetic_le_lem_14 _ E (toZModPow (p := l) j ∘ x) := fun x => matrix_eq_lem_768 _ x
    have r' : ∀ x, MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_470 (l ^ j) (core_arithmetic_le_lem_14 _ E x) = core_arithmetic_le_lem_14 _ E (matrix_linear_eq_of_matrix_lem_1332 _ x) := fun x => matrix_eq_lem_768 _ x
    simp only [map_mul, r₀, r', hb, artin_galois_eq_lem_1086] at this ⊢
    rwa [Ab.zmodZmodDef ((r j).trans (matrix_norm_iff_of_prime_lem.1 (cg _ idealSumDef)))]
  change b.map (matrixDetDef_42 P) * core_arithmetic_le_lem_14 ℂ E _ = core_arithmetic_le_lem_14 ℂ E (_ *ᵥ _) * b.map (matrixDetDef_42 P)
  rw [witt_subspace_le_lem_330, ← artin_galois_eq_lem_1086 (matrixDetDef_42 P), ← matrix_eq_lem_768, ← matrix_eq_lem_768, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem matrix_linear_mem_of_submodule_lem_162 (linear_recurrence_eq_lem_96 : ∀ c : ℂ, (∀ σ : LinearRecurrenceNs94, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ MatrixLinearNs2372.absDef_314 g) {N : Submodule ℂ (AbelianHeightsNs14 g ℂ)}
    (n1 : 1 ∈ N) (polynomial_rings_not_lem_24 : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (convexMeasureDef_106 : ∀ t : LinearRecurrenceNs94, ∀ a ∈ N, a.map t ∈ N) (polynomial_rings_le_lem_1608 : (artinGaloisDef_132 τ).map ofReal ∈ N)
    {Λ : AbelianHeightsNs14 g ℂ} {x} (m : x ∈ core_arithmetic_le_lem (D.submoduleDef_14 (π τ))) (e : ∀ z ∈ core_arithmetic_le_lem ⊤, Λ * coreArithmeticDef_1672 ρ ℂ z - coreArithmeticDef_1672 ρ ℂ z * Λ = coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have submoduleDef_184 : ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, x ∈ core_arithmetic_le_lem ⊤ := fun x => convex_measure_iff_lem_52.2 fun _ => trivial
  have hom := fun x z => matrix_linear_mem_lem_1420 (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (submoduleDef_184 x) z (submoduleDef_184 z)
  obtain ⟨r, p⟩ := matrix_eq_lem_1402 (c := Λ - coreArithmeticDef_1672 ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (matrix_eq_lem_1150 ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (submoduleDef_184 fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (submodule_le_lem_38 (W := N.comap (coreArithmeticDef_1672 ρ ℂ)) (fun z p => matrix_eq_lem_1794 z ▸ (sInf_le ⟨fun a p b q => ?_, matrix_linear_iff_lem_426.1
    (finrank_exists_of_card_abs_lem linear_recurrence_eq_lem_96 (W := N.comap (coreArithmeticDef_1672 ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (matrix_linear_eq_of_matrix_lem_748 (t : ℂ →+* ℂ) ρ w).symm (convexMeasureDef_106 t _ p))) (fun q p => matrix_eq_lem_1794 q ▸ submodule_le_lem_112 p) ?_)⟩ :
        D.submoduleDef_14 (π τ) ≤ polynomialRingsDef_2 (Rat.castHom ℂ) (N.comap (coreArithmeticDef_1672 ρ ℂ))) p) m)
  · exact matrix_linear_mem_of_submodule_lem_238 (matrix_linear_eq_lem_8840 _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ polynomial_rings_not_lem_24 _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ polynomial_rings_le_lem_1608)
    rw [matrix_eq_lem_1606, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end PureShimura.BinaryPolynomial.CoreArithmeticNs3620
