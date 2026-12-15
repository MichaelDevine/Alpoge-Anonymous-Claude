import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.ArtinGalois.MatrixLinearNs1644MvpolyPolySupp
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.PolynomialRingsNs1908
open PureShimura MvPolynomial K U.CoreArithmeticNs16

theorem polynomial_rings_eq_lem_5872 : IsArtinGaloisExistsPred230 := fun n L J _ J' m M R r θ ζ a => by
  have h := artin_galois_mem_lem_216 L m
  have h2 := artin_galois_eq_lem_982 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (core_arithmetic_eq_of_matrix_lem_476 L J') θ' M R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ := by
    rw [h, h2, artin_galois_eq_lem_1026 h]
    exact ⟨θ, (artin_galois_iff_lem_412 L).1 a, rfl⟩
  refine ⟨θ', (artin_galois_iff_lem_412 L).2 p, fun c k b => ?_⟩
  unfold ConvexMeasureNs48 FewOptimal IsMvpolyPolyCoeffExistsPred22 at b ⊢
  rwa [show cone_2 L J' θ' = cone_2 L J θ from q, h, artin_galois_eq_lem_1026 h, artin_galois_eq_lem_8240 h h2, artin_galois_eq_lem_4770 h h2, artin_galois_eq_lem_5036 h h2,
    artin_galois_eq_lem_7182 h, artin_galois_eq_lem_9218 h] at b

theorem polynomial_rings_eq_of_mvpoly_poly_lem_42 {D : PolynomialRingsNs280} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, D.ArtinGaloisNs1316 M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.ArtinGaloisNs1316 M (w * j) fun y => eval (θ y) P := ⟨AbelianHeightsNs16.mvpoly_poly_mem_lem_102 (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (arithmeticAction γ y) = D.detDef_26 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p, pow_mul]⟩
theorem polynomial_rings_prop_lem_1054 {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : MatrixLinearNs92 Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : MatrixLinearNs92 Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem mvpoly_poly_supp_ne_zero_lem_6 {σ : Type} {P : MvPolynomial σ ℤ} (B : ContainsSpecialLinear R) (h : MatrixLinearNs466 R P) : PolynomialRingsNs8 R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (h.2 m) (le_trans (by omega) B)⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_444 (B : ContainsSpecialLinear R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : MatrixLinearNs466 R P) (e : aeval (fun _ => ζ) P = 0) : PolynomialRingsNs410 (A 2 R) ζ := by
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (mvpoly_poly_supp_ne_zero_lem_6 B h) (Unit × ℂ) (fun a _ => a.2) _
  refine CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit ℂ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) B) (polynomial_rings_le_of_abs_lem_2 B _) (polynomial_rings_le_of_abs_lem_2 B _) () ζ (·.elim)
    (polynomial_rings_eq_lem_2100 (K.P.mono this.h (polynomial_rings_le_lem_248 B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem supp_coeff_eq_lem_16 (B : ContainsSpecialLinear R) (c : r ≤ R) (c' : l ≤ R) (z : PolynomialRingsNs410 R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, MatrixLinearNs466 R P) :
    IsArtinGaloisEqPred1512 (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨c⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) l 0 := ⟨c'⟩
  have : K.LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 B) ζ 1 := .convexMeasureDef_16 z
  have := fun P : 𝓔 => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (mvpoly_poly_supp_ne_zero_lem_6 B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (mvpoly_poly_supp_ne_zero_lem_6 B (h P.1 (.inr P.2)))
  exact polynomial_rings_prop_of_abs_lem_6 B

theorem core_arithmetic_eq_lem_90 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) : IsMatrixLinearExistsPred482 := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -, full⟩ B h_step_hyp_3140 finrankDef_12
  classical
  have le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv u)
  obtain ⟨d, d0, derivDef_58, up, deriv_norm_integral_le_lem_2⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  obtain ⟨k, linear_recurrence_eq_lem_486, h_step_hyp_14674, f1, f2⟩ := finrankDef_12.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 linear_recurrence_eq_lem_476
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 linear_recurrence_eq_lem_486
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_step_hyp_16390 : ∀ i, D.ArtinGaloisNs1316 M (k + 1) (Θ · i) := fun i => ⟨(mvpolyPolyIdealDef_138 D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone_2 D.L D.y₀ θ' W = ArtinGaloisNs2926 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (polynomial_rings_lt_lem_158 y F h), by rw [linear_recurrence_eq_lem_228 y F h, smul_smul, div_mul_cancel₀ _ (polynomial_rings_lt_lem_158 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (derivDef_58 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (polynomial_rings_lt_lem_158 y F h), by rw [e, linear_recurrence_eq_lem_228 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone_2 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    polynomial_rings_eq_of_mvpoly_poly_lem_42 h_step_hyp_16390 (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, MatrixLinearNs98 a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have core_arithmetic_iff_lem_206 : MatrixLinearNs92 D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := deriv_norm_integral_le_lem_2 _ _ g.1.1 g.2 (AbelianHeightsNs16.MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 lv ch nu M0 b v (AbelianHeightsNs16.mvpoly_poly_mem_lem_102 b.artin_galois_prop_lem_1672 (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := f2 _ f witt_subspace_eq_lem_336 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, witt_subspace_eq_lem_2272, fun y w => (derivDef_58 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [linear_recurrence_eq_lem_228 y F h, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 s1, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 s2, ← witt_subspace_eq_lem_3180 y F h, core_arithmetic_exists_lem_182 y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← witt_subspace_eq_lem_3180 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => finrankDef_12.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => witt_subspace_eq_lem_2272 j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, h_step_hyp_14674, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨linear_recurrence_eq_lem_486, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, core_arithmetic_iff_lem_206⟩, polynomial_rings_prop_lem_1054 core_arithmetic_iff_lem_206 a3, ?_⟩
  obtain ⟨P₀, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := finrankDef_12.alg
  obtain ⟨𝓔, 𝓧, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := finrankDef_12.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.matrix_linear_eq_lem_5486 (supp_coeff_eq_lem_16 (l := l) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 2) B) (ArtinGaloisNs2270.IsIdealAbsExistsPred finrankDef_12.card) (ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)) (polynomial_rings_eq_of_mvpoly_poly_lem_444 B z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38) fun P h =>
    ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred (matrix_linear_mem_lem_616 P h).1, fun m => ((matrix_linear_mem_lem_616 P h).2 m).trans (Nat.cast_le.2 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))⟩) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, polynomialRingsDef_754.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (polynomialRingsDef_754.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (MatrixLinearNs98 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end PureShimuraBounds.TensorLiouvilleNs194.PolynomialRingsNs1908
