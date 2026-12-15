import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart13
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesExistsPart2

namespace CoreArithmeticNs2522

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

theorem norm_ne_zero_of_prime_lem_16 {I : Type} {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) {e : AlgebraicNumbers →+* ℂ} {c c' : ℂ}
    {y y' : I → AlgebraicNumbers} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem norm_exists_of_prime_lem_12 {n g : ℕ} {y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers} : IsAbsExistsPred264 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicNumbers →+* PadicAlgCl p), n < p → ∀ b : MatrixLinearNs1568 (Fin g) 8, ∃ b', (∃ l, 4 • (IsConvexMeasureExistsPred2 b' - IsConvexMeasureExistsPred2 b) = polynomial_rings_ne_zero_of_matrix_abs_lem l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have sum_ne_zero_of_abs_lem (b b' : MatrixLinearNs1568 (Fin g) 8) (t) : PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 2 • t ↔ 4 • (IsConvexMeasureExistsPred2 b' - IsConvexMeasureExistsPred2 b) = polynomial_rings_ne_zero_of_matrix_abs_lem t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).2 q⟩, rfl⟩, z, le a⟩

theorem core_arithmetic_eq_lem_18782 : IsArtinGaloisIffPred42 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, inf_place_fld_8, hy⟩
  rw [norm_exists_of_prime_lem_12]
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin g) →+ CoreArithmeticNs2664 (IsNormLePred22 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ convex_measure_exists_lem_240 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := schemes_curves_exists_of_matrix_lem_2 (A := IsNormLePred22 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact abs_iff_lem_32.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (schemes_curves_eq_of_matrix_lem_46 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := abs_iff_lem_32.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (schemes_curves_eq_of_matrix_lem_46 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, N₀, hj⟩ hε
  have point (c : MatrixLinearNs1568 (Fin g) 8) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 c) = IsConvexMeasureExistsPred2 c := by ext <;> simp [IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072]
  have value (c) : κ * e (y c) = X.c * e (X.θ (polynomialRingsDef_1072 c)) := (congrFun hy c).symm.trans (point c ▸ X.finrankDef_12.mvpolyPolyDef_720 (polynomialRingsDef_1072 c) :)
  have c₀ : X.c ≠ 0 := (sum_exists_lem_110 X.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have sum_ne_zero_of_abs_lem (c c' : MatrixLinearNs1568 (Fin g) 8) : 4 • (polynomialRingsDef_1072 c' - polynomialRingsDef_1072 c) ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ ↔ ∃ l, 4 • (IsConvexMeasureExistsPred2 c' - IsConvexMeasureExistsPred2 c) = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    rw [CoreArithmeticNs2794.core_arithmetic_iff_lem_564, show linear_recurrence_eq_of_computable_lem (4 • (polynomialRingsDef_1072 c' - polynomialRingsDef_1072 c)) = 4 • (IsConvexMeasureExistsPred2 c' - IsConvexMeasureExistsPred2 c) by ext <;> simp [IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (lt : n < p) :=
      (core_arithmetic_eq_lem_15776 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : CoreArithmeticNs40 (ArtinGaloisNs2322.prime_eventually_lem (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(sum_ne_zero_of_abs_lem c c').1 q.1, norm_ne_zero_of_prime_lem_16 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : CoreArithmeticNs40 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.val_iff_lem_74 _).1 ((CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (core_arithmetic_eq_lem_15776 (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(sum_ne_zero_of_abs_lem c c').2 q.1, norm_ne_zero_of_prime_lem_16 _ inf_place_fld_8 value q.2⟩⟩ γ f m R
      fun d => o ((D.val_iff_lem_74 _).2 (Int.natCast_dvd_natCast.2 d))

end CoreArithmeticNs2522
