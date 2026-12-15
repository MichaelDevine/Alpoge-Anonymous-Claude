import Proofs.MatrixLinear.ArtinGaloisNs2926MatrixLinear284
import Proofs.ArtinGalois.ArtinGaloisNs2926CoprimeEq22
import Proofs.MatrixLinear.MatrixLinearNs1940MatrixEq1324
import Proofs.CoreArithmetic.LinearRecurrenceNs94NormLeMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
open PureShimura.SchemesCurvesNs

section
variable {P Q : ∀ p, CoreArithmeticNs226 p → Prop} {a : ℂ}
theorem matrix_linear_eq_of_prime_lem_28 (h : PolynomialRingsNs402 P) (k : ∀ p v, p.Prime → P p v → Q p v) : PolynomialRingsNs402 Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem matrix_linear_eq_lem_9710 (h : PolynomialRingsNs402 P) (k : PolynomialRingsNs402 Q) : PolynomialRingsNs402 fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem matrix_linear_lt_lem_378 (N : ℕ) : PolynomialRingsNs402 fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem matrix_linear_eq_lem_5476 {ι : Type} [Finite ι] {P : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, PolynomialRingsNs402 (P i)) : PolynomialRingsNs402 fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem matrix_linear_mem_lem_1012 (h : a ∈ AlgebraicNumbers) : PolynomialRingsNs402 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := witt_subspace_le_of_fin_place_ideal_lem_2 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, val_mem_of_prime_lem a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact val_lt_lem_176 this
theorem submodule_mem_of_matrix_lem_14 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring A) : PolynomialRingsNs402 fun _ v => MatrixLinearNs36 v.V.toSubring A :=
  matrix_linear_eq_lem_5476 fun i => matrix_linear_eq_lem_5476 fun j => matrix_linear_mem_lem_1012 (h i j)
theorem matrix_linear_mem_of_submodule_lem_34 {n : ℕ} {S : Set (CoreArithmeticNs1920 n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : PolynomialRingsNs402 fun _ v => ∀ A B : CoreArithmeticNs1920 n ℂ,
    (∀ s ∈ S, MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem s * B)) → MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact matrix_linear_eq_of_prime_lem_28 (matrix_linear_lt_lem_378 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact matrix_linear_eq_of_prime_lem_28 (matrix_linear_lt_lem_378 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 a b) fun _ _ _ c A B k => ?_
    rw [show coeff_deg_sum_mem_lem (x + y) = coeff_deg_sum_mem_lem x + coeff_deg_sum_mem_lem y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 a (matrix_linear_mem_lem_1012 (SubfieldClass.ratCast_mem AlgebraicNumbers t))) fun _ _ _ c A B k => ?_
    rw [show coeff_deg_sum_mem_lem (t • x) = (t : ℂ) • coeff_deg_sum_mem_lem x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem finrank_submodule_eq_zero_of_det_prime_lem {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : CoreArithmeticNs1920 n (ZMod p)} {E E' : CoreArithmeticNs1920 n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (IsMatrixSumEqPred2 : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (IsPolynomialRingsEqPred490 n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, IsMatrixSumEqPred2], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {ρ : ArtinGaloisNs2632 D 𝔱} {p M d : ℕ} {v : CoreArithmeticNs226 p} {σ : Fin ρ.r} {β β' δ : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n}
theorem matrix_linear_eq_lem_5800 {R : Type} [CommRing R] {z : CoreArithmeticNs1920 D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * matrix_linear_mem_lem_2370 D.L R = matrix_linear_mem_lem_2370 D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 t, mulVec_neg]
  exact mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, e, e, h a, mul_assoc]
theorem matrix_linear_eq_lem_9502 (ρ : ArtinGaloisNs2632 D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * matrix_linear_mem_lem_2370 D.L R = matrix_linear_mem_lem_2370 D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (matrix_linear_eq_lem_5800 ρ.cen.2.1)
  rw [map_mul, map_mul] at this
  exact this
open MatrixLinearNs806.MatrixLinearNs1940 in
theorem matrix_linear_eq_lem_7170 (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (d : 3 ∣ M) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) {z : CoreArithmeticNs1920 D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((card_abs_eq_lem_4 D M).1 γ).1 h
  have k : ∀ z, MatrixLinearNs942 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := artin_galois_eq_lem_9588 linear_recurrence_eq_lem_228 (matrix_linear_eq_lem_5762 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => MatrixLinearNs806.artin_galois_eq_lem_6518) (fun _ _ => γ.mul_inv ▸ MatrixLinearNs806.artin_galois_eq_lem_6518) (MatrixLinearNs806.core_arithmetic_eq_lem_21510 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrix_linear_eq_lem_2678 (matrix_linear_eq_lem_3020 c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 D.n) : (matrixMatrixDef_106 γ.1)⁻¹ = matrixMatrixDef_106 γ⁻¹.1 := inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1
theorem matrix_linear_mem_lem_924 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 γ.1) := by
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.Hom D (matrixMatrixDef_106 γ.1) := fun γ h => ((card_abs_eq_lem_4 D M).2 γ (((card_abs_eq_lem_4 D M).1 γ).1 h).1).2.2
  rw [complex_analytic_iff_lem_66, matrix_linear_mem_lem_2120, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (matrix_linear_eq_lem_8980 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem matrixLinearDef_906 {n : ℕ} (A : CoreArithmeticNs1920 n ℤ) : coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_iff_lem_600 {n : ℕ} {S : Subring ℂ} (A : CoreArithmeticNs1920 n ℤ) : MatrixLinearNs36 S (coeff_deg_sum_mem_lem (matrixMatrixDef_106 A)) := matrixLinearDef_906 A ▸ fun _ _ => intCast_mem S _
theorem exp_norm_iff_lem_2 : β ∈ ρ.H v.V p M σ ↔ ArtinGaloisNs3002 D D p β ∧ Eqv p M β 1 ∧ Commute β (matrixMatrixDef_106 ρ.ω) ∧
    MatrixLinearNs36 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem β) ∧ ¬ MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β) := by
  simp only [MatrixLinearNs36, not_forall]; rfl
theorem matrix_linear_eq_lem_4246 (h : Commute β (matrixMatrixDef_106 ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem β = coeff_deg_sum_mem_lem β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← matrixLinearDef_906, sub_mul, mul_sub, ← matrix_eq_lem_2252, ← matrix_eq_lem_2252, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem matrix_linear_eq_lem_3344 (h : ArtinGaloisNs3002 D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_21856 h * z * β⁻¹ - β⁻¹ * z * core_arithmetic_eq_lem_13728 h - β⁻¹ * c.eq * β⁻¹
theorem matrix_linear_eq_lem_1504 (h : ArtinGaloisNs3002 D D d β) : matrix_linear_mem_lem_2370 D.L ℂ * coeff_deg_sum_mem_lem β⁻¹ = (coeff_deg_sum_mem_lem β)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ := by
  conv_lhs => rw [← (combinatorics_graph_eq_lem_2026 h).matrix_linear_mem_lem_2370 (matrix_linear_eq_lem_3484 h), mul_assoc, matrix_linear_eq_lem_3484 h, mul_one]
theorem det_mem_lem_8 {S : Subring ℂ} : MatrixLinearNs36 S (matrix_linear_mem_lem_2370 D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (matrix_linear_mem_lem_2370 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem IsNormNormLePred {X : CoreArithmeticNs1920 D.n ℂ} (h : MatrixLinearNs36 v.V.toSubring (matrix_linear_mem_lem_2370 D.L ℂ * X)) : MatrixLinearNs36 v.V.toSubring X := fun i j =>
  det_mem_lem_8.IsSubmoduleMatrixMatrixIffPred (x := fun i => X i j) k (inv_mul_cancel₀ (det_ne_zero_lem_14 D.mem)) (fun i => h i j) i
theorem matrix_linear_mem_lem_2530 (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := exp_norm_iff_lem_2.1 h
  refine exp_norm_iff_lem_2.2 ⟨core_arithmetic_eq_lem_25606 a, tensor_liouville_eq_lem_148 ?_, matrix_linear_eq_lem_3344 a c, IsNormNormLePred k ?_, fun m => n (IsNormNormLePred k ?_)⟩
  · have := convex_measure_eq_lem_458 (j := 1) ((pow_one p).symm ▸ (complex_analytic_iff_lem_66.1 a).2.2.2.2.2) b
    rwa [core_arithmetic_eq_lem_21856 a, mul_one] at this
  · rw [matrix_linear_eq_lem_4246 (matrix_linear_eq_lem_3344 a c), ← mul_assoc, matrix_linear_eq_lem_1504 a, mul_assoc, show matrix_linear_mem_lem_2370 D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ by simp [mul_sub, sub_mul, matrix_linear_eq_lem_9502], ← mul_assoc, ← transpose_mul]
    exact MatrixLinearNs36.mul (fun i j => e j i) det_mem_lem_8
  · rw [← combinatorics_graph_eq_lem_4208 a, matrix_linear_eq_lem_1504 (core_arithmetic_eq_lem_25606 a)]
    exact MatrixLinearNs36.mul (fun i j => m j i) det_mem_lem_8
theorem matrix_linear_eq_lem_11918 (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem β⁻¹ * coeff_deg_sum_mem_lem (ad D.L ℚ (Pi.single i 1)) * coeff_deg_sum_mem_lem β)) : False := by
  refine (exp_norm_iff_lem_2.1 (matrix_linear_mem_lem_2530 k h)).2.2.2.2 (IsNormNormLePred k fun i j => ?_)
  have e := m j
  rw [show coeff_deg_sum_mem_lem (ad D.L ℚ _) = _ from matrix_sum_eq_lem_132 (Rat.castHom ℂ) _, ← (combinatorics_graph_eq_lem_2026 (core_arithmetic_eq_lem_25606 h.1)).matrix_linear_eq_lem_11628 (matrix_eq_lem_1966 h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (matrix_linear_mem_lem_2370 D.L ℂ * coeff_deg_sum_mem_lem β⁻¹) i j = Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ coeff_deg_sum_mem_lem β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], matrix_linear_eq_lem_12614]
  refine sum_mem fun y _ => (MatrixLinearNs36.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem matrix_linear_mem_lem_334 (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (d : 3 ∣ M) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : β ∈ ρ.H v.V p M σ) : matrixMatrixDef_106 γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := exp_norm_iff_lem_2.1 h
  have o : Commute (matrixMatrixDef_106 γ.1) (matrixMatrixDef_106 ρ.ω) := (matrix_eq_lem_1324 ..).symm.trans ((congrArg matrixMatrixDef_106 (matrix_linear_eq_lem_7170 linear_recurrence_eq_lem_228 d g ρ.cen.2.1)).trans (matrix_eq_lem_1324 ..))
  refine exp_norm_iff_lem_2.2 ⟨one_mul p ▸ complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g) a, tensor_liouville_eq_lem_122 ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [matrix_eq_lem_350, one_mul] using combinatorics_graph_eq_lem_4738 (j := 1) ((pow_one p).symm ▸ (complex_analytic_iff_lem_66.1 a).2.2.2.2.1) (coprime_eq_lem_22 (((card_abs_eq_lem_4 D M).1 γ).1 g).2)
  · rw [matrix_eq_lem_2252, ← mul_assoc, matrix_linear_eq_lem_4246 o, mul_assoc]; exact (matrix_linear_iff_lem_600 _).mul e
  · simpa only [← matrix_eq_lem_2252, ← mul_assoc, ← matrix_linear_mem_lem_2120, core_arithmetic_eq_lem_21856 (matrix_linear_mem_lem_924 g), one_mul] using (matrix_linear_iff_lem_600 γ⁻¹.1).mul m
theorem matrix_linear_exists_lem_1150 (ρ : ArtinGaloisNs2632 D 𝔱) : ∃ (E E' : CoreArithmeticNs1920 D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E ∧
    MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : CoreArithmeticNs1920 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : CoreArithmeticNs1920 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.IsSubmoduleMatrixMatrixIffPred (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgebraicNumbers.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ MatrixLinearNs36.mvpoly_poly_eq_lem : MatrixLinearNs36 _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem matrix_linear_iff_lem_1086 {S : Subring ℂ} {E E' : CoreArithmeticNs1920 D.n ℂ} (i : E' * E = 1) (a : MatrixLinearNs36 S E) (a' : MatrixLinearNs36 S E') {l : Fin D.n → ℂ} :
    MatrixLinearNs36 S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem absDef (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (matrix_linear_eq_lem_5674 : IsSubmoduleLtPred) (combinatoricsGraphDef_234 : IsPrimeZmodExistsPred14) (matrix_linear_eq_lem_12938 : IsFinrankSubmodulePrimeExistsPred) : ConvexMeasureNs918 := fun D 𝔱 ρ M M0 LinearRecurrenceNs110 convexMeasureDef_126 => by
  classical
  obtain ⟨E, E', t, i, h_step_hyp_49130, h_eq_hyp_766, -, dg⟩ := matrix_linear_exists_lem_1150 ρ
  have h_eq_hyp_1880 := dg _ _ ρ.cen.2.2
  have am : ∀ {S : Subring ℂ}, MatrixLinearNs36 S E → MatrixLinearNs36 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (matrix_linear_iff_lem_1086 i a a').1 (h_eq_hyp_1880 ▸ matrixLinearDef_906 ρ.ω ▸ matrix_linear_iff_lem_600 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, MatrixLinearNs996, H⟩ := matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_lt_lem_378 M) (matrix_linear_eq_lem_9710 (submodule_mem_of_matrix_lem_14 h_step_hyp_49130) (submodule_mem_of_matrix_lem_14 h_eq_hyp_766))) (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_mem_lem_1012 (AlgebraicNumbers.inv_mem (det_mem_lem_8 (D := D) (S := AlgebraicNumbers.toSubalgebra.toSubring)).det))
    (matrix_linear_eq_lem_5476 fun σ => matrix_linear_eq_lem_5476 fun τ => matrix_linear_mem_lem_1012 (AlgebraicNumbers.inv_mem (AlgebraicNumbers.sub_mem (am h_step_hyp_49130 h_eq_hyp_766 σ) (am h_step_hyp_49130 h_eq_hyp_766 τ)))))
      (matrix_linear_eq_lem_5476 fun j => matrix_linear_mem_of_submodule_lem_34 (matrix_linear_eq_lem_5674 D M M0 LinearRecurrenceNs110 convexMeasureDef_126 (Pi.single j 1))))
  refine ⟨N, MatrixLinearNs996, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨matrix_linear_mem_of_mvpoly_poly_lem_134, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : CoreArithmeticNs226 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 LinearRecurrenceNs110
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using matrix_linear_le_lem_2338 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have polynomial_rings_eq_lem : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (polynomial_rings_eq_lem β ▸ matrix_linear_mem_lem_2530 k h), fun γ m => ?_, by_contra fun n => matrix_linear_eq_lem_11918 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact matrix_linear_mem_lem_334 linear_recurrence_eq_lem_228 LinearRecurrenceNs110 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, polynomial_rings_eq_lem, e] at b
      rw [← matrix_eq_lem_2252, ← matrix_eq_lem_2252]
      exact (congrArg (fun X => MatrixLinearNs36 _ (coeff_deg_sum_mem_lem X)) b).mpr (matrix_linear_iff_lem_600 _)
    have := Fact.mk hp
    have := matrix_linear_eventually_lem_106 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_eq_hyp_1880.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have det_le_lem_16 : ∀ (R : Type) [CommRing R], (matrix_linear_mem_lem_2370 D.L R).det = (matrix_linear_mem_lem_2370 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := finrank_submodule_eq_zero_of_det_prime_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.cen.1.ne n)) (u _ _) ((val_lt_of_mvpoly_poly_lem_10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (matrix_linear_eq_lem_9502 ρ _) (fun z => nu (det_ne_zero_lem_14 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((det_le_lem_16 _).symm.trans z)
        rw [det_le_lem_16, e, Int.cast_mul, Int.cast_natCast]; exact matrix_linear_le_lem_2338 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := matrix_linear_eq_lem_12938 _ p _ W (by omega) matrix_eq_zero_lem_248 abelianHeightsDef_260 complexAnalyticDef_38
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have matrix_linear_eq_lem_6312 : ∀ {B B' : CoreArithmeticNs1920 D.n ℤ} {β β'}, matrixMatrixDef_106 B = (p : ℚ) • β → matrixMatrixDef_106 B' = (p : ℚ) • β' → matrixMatrixDef_106 (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * matrix_linear_mem_lem_2370 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 Bᵀ = (matrixMatrixDef_106 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let MatrixLinearNs1998 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, matrixMatrixDef_106 B = (p : ℚ) • μ β ∧ MatrixLinearNs774 (p ^ 2) (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B) 0 ∧
      ∃ u : IsPolynomialRingsEqPred490 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, MatrixLinearNs1998 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := exp_norm_iff_lem_2.1 h
      obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, ⟨B, eB⟩, -⟩ := complex_analytic_iff_lem_66.1 b
      have o : Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B = (p : ℤ) ^ 2 • matrix_linear_mem_lem_2370 D.L ℤ := matrix_eq_lem_362 (by rw [matrix_linear_eq_lem_6312 eB eB, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 polynomial_rings_eq_lem_4406.1 mvpoly_poly_eq_lem_1986, matrix_eq_lem_2158]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ matrix_linear_mem_lem_2370 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, matrix_linear_mem_lem_2370, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have polynomialRingsDef_244 : B.map Int.cast = (p : ℂ) • coeff_deg_sum_mem_lem (μ β) := (matrixLinearDef_906 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have tensorLiouvilleDef_118 : ∀ j, x j ∈ W := fun j => complexAnalyticDef_128 _ (funext fun y => by
        have := (val_lt_of_mvpoly_poly_lem_10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : CoreArithmeticNs1920 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem (μ β) : CoreArithmeticNs1920 D.n ℂ) := by
            rw [← mul_smul_comm, ← polynomialRingsDef_244, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (matrix_linear_le_lem_2338 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * coeff_deg_sum_mem_lem (μ β) y j by simpa [e] using congrFun₂ polynomialRingsDef_244 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (tensorLiouvilleDef_118 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (tensorLiouvilleDef_118 j) _ (tensorLiouvilleDef_118 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨matrix_linear_mem_lem_2370 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, MatrixLinearNs1998 β s → MatrixLinearNs1998 β' s → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using combinatoricsGraphDef_234 _ p _ B B' s hp (by omega) matrix_eq_zero_lem_248 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : matrixMatrixDef_106 (of Z) = (μ β)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrix_linear_eq_lem_6312 e e') x y))
      refine IsNormNormLePred k ?_
      have := matrix_linear_iff_lem_600 (S := v.V.toSubring) (of Z)
      rwa [o, matrix_eq_lem_2252, matrix_eq_lem_2252, show coeff_deg_sum_mem_lem (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show coeff_deg_sum_mem_lem (μ β)ᵀ = (coeff_deg_sum_mem_lem (μ β))ᵀ from rfl, ← matrix_linear_eq_lem_1504 h.1, mul_assoc, ← matrix_eq_lem_2252] at this
    choose! y hy using fun s (h : ∃ β, MatrixLinearNs1998 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := artin_galois_le_lem_2804 hp (Nat.coprime_of_lt_prime M0.ne' matrix_linear_mem_of_mvpoly_poly_lem_134 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (tensor_liouville_eq_lem_122 c'.1.2.1 (tensor_liouville_eq_lem_148 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, polynomial_rings_eq_lem, e, ← mul_assoc, core_arithmetic_eq_lem_21856 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using LinearRecurrenceNs94.core_arithmetic_eq_lem_7054 ρ.wt (combinatorics_graph_eq_lem_2026 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_prime_coprime_eq_lem δ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 ((matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f a m))))) (ρ.tor τ)
  have h_step_hyp_21206 := dg _ _ hx
  have valDef_38 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_step_hyp_21206 fun j => valDef_38 _
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 hk
  have q' := artin_galois_eq_lem_3206 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (complex_analytic_iff_lem_66.1 h).2.2.2.2.1.choose_spec (complex_analytic_iff_lem_66.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (combinatorics_graph_eq_of_prime_coprime_lem (v := v) hp co h).le prime_val_exists_lem_2
  have r' := (combinatorics_graph_eq_of_prime_coprime_lem (v := v) hp co (core_arithmetic_eq_lem_25606 h)).le prime_val_exists_lem_2
  refine exp_norm_iff_lem_2.2 ⟨artin_galois_prop_of_prime_coprime_lem_2 hp v co h (core_arithmetic_eq_lem_25606 h) (complex_analytic_iff_lem_66.2 ⟨hp.pos, h1, h2, h3, core_arithmetic_eq_of_coprime_lem hp hk c1, core_arithmetic_eq_of_coprime_lem hp (core_arithmetic_eq_lem_25606 hk) c2⟩) (matrix_eq_lem_350.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (matrix_linear_eq_lem_3344 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((matrix_eq_lem_2252 ..).trans (Eq.trans ?_ (matrix_eq_lem_2252 ..).symm))
    exact LinearRecurrenceNs94.matrix_eq_lem_776 ρ.e fun j => by simp only [matrixLinearDef_906, ← mulVec_mulVec, ρ.cen.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_4246 c, mul_assoc (coeff_deg_sum_mem_lem η), dg (_ * coeff_deg_sum_mem_lem δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.cen.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((matrix_linear_iff_lem_1086 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (val_lt_lem_176 (by simp [valDef_38, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← matrix_eq_lem_2252, ← matrix_eq_lem_2252, mul_assoc, mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one, ← mul_assoc, core_arithmetic_eq_lem_21856 h, one_mul, h_step_hyp_21206, matrix_linear_iff_lem_1086 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (val_lt_lem_176 ?_) l
    simpa [valDef_38] using witt_subspace_le_of_fin_place_ideal_lem_2 (this (t.symm (σ, 2)))

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
