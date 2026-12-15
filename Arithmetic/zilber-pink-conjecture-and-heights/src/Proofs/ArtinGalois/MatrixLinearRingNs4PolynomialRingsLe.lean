import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.ArtinGalois.MatrixLinearNs352CoreArithmeticLe
import Proofs.ArtinGalois.GArtinGalois2418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 PureShimuraBounds.F.MatrixLinearNs352

theorem polynomial_rings_le_lem_48 {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    absDef_436 3 b * ((absDef_436 3 b₀ * (deriv_dvd_lem n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (absDef_436 3 b₀ * (deriv_dvd_lem n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ towerBound n κ δ e := by
  unfold deriv_dvd_lem towerBound
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have witt_subspace_eq_lem_336 : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have core_arithmetic_exists_lem_182 : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have matrix_linear_ne_zero_lem_334 : κ ≤ κ * κ := Nat.le_mul_self κ
  have core_arithmetic_exists_lem_1208 : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have card_le_lem_444 : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.MatrixLinearNs352.core_arithmetic_le_lem_5336 (2 + (n ^ 2 + 60)) x
  have w : absDef_436 3 b ≤ absDef_436 (2 + (n ^ 2 + 60)) x := F.MatrixLinearNs352.abs_le_lem_734 (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (absDef_436 3 b₀ * (absDef_436 (n ^ 2 + 60) t + 1)) ^ 8 ≤ absDef_436 (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.MatrixLinearNs352.abs_le_lem_734 (le_refl (n ^ 2 + 60)) (u.trans (F.MatrixLinearNs352.matrix_linear_le_lem_1514 (by omega) (by omega)))).trans_eq (witt_subspace_eq_lem_1726 ..).symm
    generalize absDef_436 (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((core_arithmetic_le_lem_4264 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.MatrixLinearNs352.matrix_linear_le_lem_1514 (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (witt_subspace_eq_lem_1726 (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.MatrixLinearNs352.abs_le_lem_734 (by omega) le_rfl))
  generalize absDef_436 (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : IsMatrixLinearEqPred862 := fun sp fl _ fr mv core_arithmetic_iff_lem_206 matrix_linear_le_lem_2338 matrix_linear_eq_zero_of_norm_lem_2 F ok n L J M s m sl M0 LinearRecurrenceNs110 l r θ ζ mvpolyPolyDef_182 => by
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  obtain ⟨θ', mvpolyPolyDef_182, back⟩ := mv n L J m J' mvpolyPolyDef_950 M s r θ ζ mvpolyPolyDef_182
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨(coreArithmeticDef_1832 g b).abs_lt_lem_418 1, matrix_linear_exists_lem_1100 1, core_arithmetic_eq_lem_9840⟩
  have lv : ConvexMeasureSitesNs M ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) := ⟨M0, LinearRecurrenceNs110, l.trans (o 1)⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  have e2 := (coreArithmeticDef_1832 g b).computable_eq_lem_30 1
  have u0 : artinGaloisDef_144 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 := (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, polynomial_rings_not_lem_24, bs⟩, -, polynomial_rings_le_lem_1608, -⟩ := N.nm D M _ sd lv
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) r 0 := ⟨mvpolyPolyDef_182.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, linear_recurrence_eq_lem_486, ch, core_arithmetic_le_lem_4728, supp_coeff_eq_lem_16⟩ := core_arithmetic_iff_lem_206 D M k₀ _ _ r θ' _ ζ M0 LinearRecurrenceNs110 bs ((coreArithmeticDef_1832 g b).abs_lt_lem_418 2) (polynomial_rings_not_lem_24.trans u0) (mvpoly_poly_eq_lem_754 mvpolyPolyDef_182 (o 2))
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) k 2 := ⟨linear_recurrence_eq_lem_486⟩
  obtain ⟨α, a1, a2, a3⟩ := G.artin_galois_exists_lem_744 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.matrixLinearDef_1292 D D α 0 M M _ sd sd lv lv a1 (fun _ => artin_galois_le_lem_174 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have matrix_exists_lem_224 : IsArtinGaloisEqPred1512 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 9) (· ∈ ArtinGaloisNs2926 D.X ((S.C D).θ M)) := P.matrix_linear_eq_lem_5486 ((((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) (P.matrix_linear_eq_lem_5486 gp u0)).comp _
    (fun x => (x, x)) _).polynomial_rings_eq_lem_78 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((coreArithmeticDef_1832 g b).up (by decide))
  have B := ((S.C D).base M M0 LinearRecurrenceNs110).1
  obtain ⟨a', x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_le_lem_2338 D M _ _ _ M0 LinearRecurrenceNs110 B _ k a ch.hom.1 ch.hom.2 core_arithmetic_le_lem_4728 _ ((coreArithmeticDef_1832 g b).abs_lt_lem_418 9) (absDef _ _ _) (absDef _ _ _) (absDef _ _ _) matrix_exists_lem_224
    (P.matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 (abs_sum_eq_lem_10 g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := fl ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) {z | PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) z} ((coreArithmeticDef_1832 g b).abs_lt_lem_418 19) fun _ => id
  have polynomialRingsDef_754 : ∀ z, PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => matrix_linear_mem_lem_616 ▸ IntermediateField.subset_adjoin _ _ h
  have abs_ne_zero_lem_140 := G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 s b
  have polynomial_rings_eq_lem_4406 : 65536 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 := (coreArithmeticDef_1832 g b).abs_lt_lem_418 2
  have matrix_linear_eq_lem_14106 := ok.matrix_linear_eq_lem_14106 D _ M _ sd (core_arithmetic_le_lem_4224 D) lv
  have artinGaloisDef_132 := ok.artinGaloisDef_132 D _ M _ sd (core_arithmetic_le_lem_4224 D) lv
  beta_reduce at matrix_linear_eq_lem_14106 artinGaloisDef_132
  rw [show F ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) = (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 from e2.symm] at matrix_linear_eq_lem_14106 artinGaloisDef_132
  refine artin_galois_eq_lem_9664 (matrix_linear_eq_zero_of_norm_lem_2 D M _ r _ θ' Θ k _ a' ξ ζ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.matrix_linear_eq_lem_12252 (ch.par y u) (core_arithmetic_le_lem_5742 y u), ch.inv⟩ (absDef _ _ _) (absDef _ _ _) (absDef _ _ _) (absDef _ _ _) (artin_galois_le_lem_3056 matrix_linear_mem_lem_1776 (abs_sum_eq_lem_10 g b 19 1 le_rfl)) ?_
    (fun m i => polynomialRingsDef_754 _ (artin_galois_le_lem_3056 ((x1 m).2.2 i) (abs_sum_eq_lem_10 g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 LinearRecurrenceNs110 B ξ _ _ matrix_linear_ne_zero_lem_38.tower_top.isAlgebraic (sp S D M M0 LinearRecurrenceNs110 ξ (polynomialRingsDef_754 _ (artin_galois_le_lem_3056 polynomial_rings_le_lem_1608 (u0.trans (coreArithmeticDef_1832 g b).up)))) matrix_linear_eq_lem_14106 artinGaloisDef_132 (by omega)
      (absDef _ _ _)) fun δ e => polynomial_rings_le_lem_48 _ δ e (absDef _ _ _) (coreArithmeticDef_1832 g b).up (absDef _ _ _) ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140)) (by omega)
    ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140)
  obtain ⟨P, p0, -, p⟩ := mvpolyPolyDef_182.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
