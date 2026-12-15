import Proofs.CoreArithmetic.CoreArithmeticNs2522NormNeZero

namespace CoreArithmeticNs2522

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

def IsPrimeNormPrimeIffPred {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers) : Prop :=
  ∀ a b : MatrixLinearNs1568 (Fin g) 8, ∃ b' t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem norm_exists_of_prime_lem_14 {p g : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers} : IsPrimeNormPrimeIffPred ι y ↔
    ∀ b : MatrixLinearNs1568 (Fin g) 8, ∃ b', (∃ l, 4 • (IsConvexMeasureExistsPred2 b' - IsConvexMeasureExistsPred2 b) = polynomial_rings_ne_zero_of_matrix_abs_lem l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have sum_ne_zero_of_abs_lem (b b' : MatrixLinearNs1568 (Fin g) 8) (t) : PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 2 • t ↔ 4 • (IsConvexMeasureExistsPred2 b' - IsConvexMeasureExistsPred2 b) = polynomial_rings_ne_zero_of_matrix_abs_lem t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (sum_ne_zero_of_abs_lem b c t).2 q, z, le a⟩

theorem SchemesCurvesNs684.core_arithmetic_iff_lem_70 {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ}
    (F : SchemesCurvesNs684 A e g) {Ω} {y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers} (k₀ : k ≠ 0) (cover : CombinatoricsGraphNs90 F.exp.ker Ω k)
    (rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 Ω)) {w : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K} (odd : ¬ SchemesCurvesGaloisNs4.CoreArithmeticNs1746 w 2) :
    SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w ↔ ∀ E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w, IsPrimeNormPrimeIffPred E.e y ∧ ∀ s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K, SchemesCurvesGaloisNs4.IsNormAbsPrimeLePred E.e 1 s.1 →
      ∀ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, inf_place_fld_8, hy⟩ := rep
  simp only [norm_exists_of_prime_lem_14]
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
  have val_iff_lem_160 (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w) (m : ℕ) : SchemesCurvesGaloisNs4.CoreArithmeticNs1746 w m ↔ E.p ∣ m :=
    (CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w) := core_arithmetic_eq_lem_15776 (ι := E.e) b (fun q => odd ((val_iff_lem_160 E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(sum_ne_zero_of_abs_lem c c').2 q.1, norm_ne_zero_of_prime_lem_16 _ inf_place_fld_8 value q.2⟩⟩ γ f m R fun d => o ((val_iff_lem_160 E m).2 d)⟩
  obtain ⟨four, wittSubspaceDef_676⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((val_iff_lem_160 E m).1 d)
  exact ⟨fun c => (wittSubspaceDef_676 c).imp fun c' q =>
    ⟨(sum_ne_zero_of_abs_lem c c').1 q.1, norm_ne_zero_of_prime_lem_16 E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end CoreArithmeticNs2522
