import Proofs.ArtinGalois.AbelianHeightsNs516MatrixLinearNs1204
import Proofs.ArtinGalois.MatrixLinearRingNs4PolynomialRingsLe
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.ComplexAnalyticNs76
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 PureShimuraBounds.F.MatrixLinearNs352 TensorLiouvilleNs194 Matrix

theorem artin_galois_le_lem_3442 {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ towerBound n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ towerBound n κ δ e := by
  have u : ∀ m x, absDef_436 m x < absDef_436 m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, absDef_436 (m + 2) x * absDef_436 (m + 2) x ≤ absDef_436 (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ absDef_436 m x * 2 ^ 2 ^ absDef_436 m x ≤ 2 ^ 2 ^ absDef_436 m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.MatrixLinearNs352.core_arithmetic_le_lem_5336 _ _))) h').trans ((v (n ^ 2 + 97) _).trans (core_arithmetic_le_lem_4264 _ (by omega)))
theorem artin_galois_prop_lem_1860 {n r M s a b : ℕ} {L : MatrixMatrixSumStruct n} {J} {θ : Fin r → MatrixLinearNs718 L J → ℂ} {ζ C} (h : AbelianHeightsStruct78 L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    AbelianHeightsStruct78 L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem combinatorics_graph_eq_lem_20 {D : PolynomialRingsNs280} (M : ℕ) {Γ : Subgroup (matrixLinearDef_768 D.n)} (h : ∀ γ ∈ Γ, IsMatrixLinearEqPred634 D.L D.y₀ γ) :
    ∃ Λ, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Λ ∧ Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ ∀ T, abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (abelian_heights_le_lem_94 Γ T) = abelian_heights_le_lem_94 Λ T := by
  have one : ∀ γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ => ((L.card_abs_eq_lem_4 D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun β b => (one β).2 (((L.card_abs_eq_lem_4 D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ * β * γ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun γ a β b => ((L.card_abs_eq_lem_4 D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.card_abs_eq_lem_4 D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : matrixLinearDef_768 D.n) x, arithmeticAction (a * b) x = arithmeticAction a (arithmeticAction b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.matrix_eq_lem_940 a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : IsMatrixLinearEqPred862 := fun sp fr core_arithmetic_iff_lem_206 matrix_linear_le_lem_2338 mv tr polynomial_rings_prop_lem_952 measurableDef_2 cm F ok matrix_linear_exists_lem_470 eq n L J M s m sl M0 LinearRecurrenceNs110 l r θ ζ mvpolyPolyDef_182 => by
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i := fun i => le_self_add.trans ((coreArithmeticDef_1832 g b).up (Nat.zero_le i))
  have matrix_linear_exists_lem_1100 : ∀ i, ConvexMeasurePermNs L ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 0) J m
  obtain ⟨θ', mvpolyPolyDef_182, back⟩ := mv n L J m J' mvpolyPolyDef_950 M s r θ ζ mvpolyPolyDef_182
  refine back _ _ _ ?_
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
  obtain ⟨-, -, ξ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := K.CoreArithmeticNs186.polynomialRingsDef_528 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) {z | PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) z} ((coreArithmeticDef_1832 g b).abs_lt_lem_418 19) fun _ => id
  have polynomialRingsDef_754 : ∀ z, PolynomialRingsNs410 ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => matrix_linear_mem_lem_616 ▸ IntermediateField.subset_adjoin _ _ h
  have abs_ne_zero_lem_140 := G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 s b
  have polynomial_rings_eq_lem_4406 : 65536 ≤ (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 := (coreArithmeticDef_1832 g b).abs_lt_lem_418 2
  have matrix_linear_eq_lem_14106 := ok.matrix_linear_eq_lem_14106 D _ M _ sd (core_arithmetic_le_lem_4224 D) lv
  have artinGaloisDef_132 := ok.artinGaloisDef_132 D _ M _ sd (core_arithmetic_le_lem_4224 D) lv
  beta_reduce at matrix_linear_eq_lem_14106 artinGaloisDef_132
  rw [show F ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 1) = (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2 from e2.symm] at matrix_linear_eq_lem_14106 artinGaloisDef_132
  have ch' : ComplexAnalyticNs30 D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.matrix_linear_eq_lem_12252 (ch.par y u) (core_arithmetic_le_lem_5742 y u), ch.inv⟩
  have sc := sp S D M M0 LinearRecurrenceNs110 ξ (polynomialRingsDef_754 _ (artin_galois_le_lem_3056 polynomial_rings_le_lem_1608 (u0.trans (coreArithmeticDef_1832 g b).up)))
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) s 0 := ⟨o 0⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) M 0 := ⟨l.trans (o 0)⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) D.n 0 := ⟨(matrix_linear_exists_lem_1100 0).1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) k₀ 2 := ⟨polynomial_rings_not_lem_24.trans u0⟩
  refine ⟨artin_galois_prop_lem_1860 (polynomial_rings_prop_lem_952 D M s r θ' ζ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 2) ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 10) _ _ _ M0 LinearRecurrenceNs110 mvpolyPolyDef_182 (e2 ▸ (matrix_linear_exists_lem_470 D _ sd).2.2 1 one_pos (absDef _ _ _)) (absDef _ _ _) (by omega)
    (tr D M _ _ _ M0 LinearRecurrenceNs110 B r θ' Θ k _ a' ξ ((coreArithmeticDef_1832 g b).convex_measure_le_lem_54 20) _ _ ch' (absDef _ _ _) (absDef _ _ _) (absDef _ _ _) (absDef _ _ _) (artin_galois_le_lem_3056 matrix_linear_mem_lem_1776 (abs_sum_eq_lem_10 g b 19 1 le_rfl))
      (fun m i => polynomialRingsDef_754 _ (artin_galois_le_lem_3056 ((x1 m).2.2 i) (abs_sum_eq_lem_10 g b 9 10 le_rfl))) (fun σ f y u => (sc.galois_mem_lem_4 σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 LinearRecurrenceNs110 B ξ _ _ matrix_linear_ne_zero_lem_38.tower_top.isAlgebraic sc matrix_linear_eq_lem_14106 artinGaloisDef_132 (by omega) (absDef _ _ _)))
    fun δ e => artin_galois_le_lem_3442 (κ' := (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 30) _ δ e (absDef _ _ _) (MatrixLinearRingNs4.polynomial_rings_le_lem_48 _ δ e (absDef _ _ _) (coreArithmeticDef_1832 g b).up (absDef _ _ _) (absDef _ _ _))
      ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140)) (by omega) ((absDef (coreArithmeticDef_1832 g b) _ 99).trans abs_ne_zero_lem_140), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : ContainsSpecialLinear (ω + s + 65536) := le_add_self
  have up : ∀ i, (coreArithmeticDef_1832 g b).convex_measure_le_lem_54 i ≤ (coreArithmeticDef_1832 g b').convex_measure_le_lem_54 i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (coreArithmeticDef_1832 g b').convex_measure_le_lem_54 1 := (show ω ≤ ω + s + 65536 by omega).trans ((coreArithmeticDef_1832 g b').up (Nat.zero_le 1))
  have mvpolyPolyIdealDef_138 : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, PolynomialRingsNs8 x P → x ≤ y → PolynomialRingsNs8 y P := fun p l => ⟨p.1.trans l, fun i => artin_galois_le_lem_3056 (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := combinatorics_graph_eq_lem_20 M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (matrix_linear_le_lem_2262 sd (up 1)) (core_arithmetic_le_lem_4224 D) ⟨M0, LinearRecurrenceNs110, lv.2.2.trans (up 1)⟩ Λ u v (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := measurableDef_2 D _ r _ θ' Θ k _ a' ((coreArithmeticDef_1832 g b').convex_measure_le_lem_54 20) _ ch' ((coreArithmeticDef_1832 g b').abs_lt_lem_418 20) ((absDef _ _ 20).trans (up 20))
    ((absDef _ _ 20).trans (up 20)) ((absDef _ _ 20).trans (up 20)) (fun m => mvpolyPolyIdealDef_138 (x1 m).2 ((abs_sum_eq_lem_10 g b 9 11 le_rfl).trans (up 20)))
    (P.matrix_linear_eq_lem_5486 matrix_exists_lem_224 ((absDef _ _ 20).trans (up 20))) ⟨𝒢, fun P h => mvpolyPolyIdealDef_138 (g1 P h) (((coreArithmeticDef_1832 g b').computable_eq_lem_30 1).ge.trans (coreArithmeticDef_1832 g b').up), g2⟩
  have e := ((abs_sum_eq_lem_10 (k := 60) g b' 20 7 le_rfl).trans (coreArithmeticDef_1832 g b').up).trans (G.artin_galois_le_lem_3654 g ok.matrixLinearDef_1292.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, MatrixLinearNs466 _ P → MatrixLinearNs466 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end PureShimuraBounds.AbelianHeightsNs516.ComplexAnalyticNs76
