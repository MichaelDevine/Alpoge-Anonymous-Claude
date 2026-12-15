import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists
import Proofs.ArtinGalois.MExtInfPlaceFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem mvpoly_poly_eq_lem_1010 (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem abelian_heights_eq_of_mvpoly_poly_lem_38 {de : ℕ} (s : K →+* L) (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.arithmeticAction (fun i => s (w i)) = c • fun i => s (f.arithmeticAction w i) := by
  funext i
  fin_cases i <;> simp [AbelianHeightsNs180.arithmeticAction, hF, hG, eval₂_comp]

theorem abs_ne_zero_lem_28 (prop_fld_1538 : MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs14) {de : ℕ} (s : K →+* L) (f : AbelianHeightsNs180 K de)
    (g : AbelianHeightsNs180 L de) (hl : MatrixLinearNs184.AbelianHeightsNs16.ConvexMeasureNs256 s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.arithmeticAction^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticAction^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := abs_ne_zero_lem_28 prop_fld_1538 s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (prop_fld_1538 L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      abelian_heights_eq_of_mvpoly_poly_lem_38 s f g a hF hG, smul_smul]

theorem abelian_heights_eq_of_matrix_lem_14 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    mvpolyPolyMatrixDef_76 (M.map s) j = (mvpolyPolyMatrixDef_76 M j).map s := by
  simp [mvpolyPolyMatrixDef_76, Matrix.map_apply]

theorem mvpoly_poly_eq_lem_1328 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 M) F).map s := by
  have hA : mvpolyPolyMatrixDef_76 (M.map s) = fun j => (mvpolyPolyMatrixDef_76 M j).map s := funext (abelian_heights_eq_of_matrix_lem_14 s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem mvpoly_poly_matrix_eq_lem_74 (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    mvpolyPolyMvpolyDef_282 (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (mvpolyPolyMvpolyDef_282 u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [mvpolyPolyMvpolyDef_282, hinv]
  rw [mvpoly_poly_eq_lem_1328, mvpoly_poly_eq_lem_1328]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem finrank_eq_of_mvpoly_poly_lem_6 (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * logHeightMvpolyPolyDef de Q = finrank ℚ L * logHeightMvpolyPolyDef de P := by
  have hc : mvpolyPolyDef_92 de Q = a • fun p => s (mvpolyPolyDef_92 de P p) := by
    funext p
    simp [mvpolyPolyDef_92, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [logHeightMvpolyPolyDef]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact matrix_linear_eq_lem_2790 K L _ s _

theorem finrank_eq_of_mvpoly_poly_lem_2 {de : ℕ} (s : K →+* L) (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * MatrixLinearNs184.AbelianHeightsNs16.matrix_linear_le_lem_4 g = finrank ℚ L * MatrixLinearNs184.AbelianHeightsNs16.matrix_linear_le_lem_4 f := by
  have h := finrank_eq_of_mvpoly_poly_lem_6 s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [MatrixLinearNs184.AbelianHeightsNs16.matrix_linear_le_lem_4]
  rw [mul_add, mul_add, h]
  ring

theorem finrank_le_of_mvpoly_poly_lem_14 {de : ℕ} (s : K →+* L) (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have abelianHeightsDef_568 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have matrixLinearDef_724 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) := by
    intro u
    refine finrank_eq_of_mvpoly_poly_lem_6 s de a ha _ _ fun i => ?_
    rw [hF, hG, mvpoly_poly_matrix_eq_lem_74]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ matrixLinearDef_724]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u g.F g.G))
        ≤ finrank ℚ K * logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) abelianHeightsDef_568.le
      _ = finrank ℚ L * logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) := hu u
      _ = logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ matrixLinearDef_724] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem finrank_eq_lem_52 (prop_fld_1538 : MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs14) (hM3 : MatrixLinearNs184.AbelianHeightsNs16.LinearRecurrenceNs110) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de) (hl : MatrixLinearNs184.AbelianHeightsNs16.ConvexMeasureNs256 s f g) (v : Fin 2 → K)
    (abs_sum_le_lem_246 : v ≠ 0) :
    (finrank ℚ K : ℝ) * MatrixLinearNs184.AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g (fun i => s (v i)) = finrank ℚ L * MatrixLinearNs184.AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have artin_galois_eq_lem_4258 : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply abs_sum_le_lem_246
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have h_step_hyp_60490 := ((hC L g _ artin_galois_eq_lem_4258).1).const_mul (finrank ℚ K : ℝ)
  have schemesCurvesDef_850 := ((hC K f v abs_sum_le_lem_246).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.arithmeticAction^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := abs_ne_zero_lem_28 prop_fld_1538 s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      matrix_linear_eq_lem_2790 K L (Fin 2) s _]
  rw [hseq] at h_step_hyp_60490
  exact tendsto_nhds_unique h_step_hyp_60490 schemesCurvesDef_850

end NF

end Lift

theorem abelian_heights_eq_lem_2480 (prop_fld_1538 : MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs14) (h_step_hyp_16118 : MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs328) (hM3 : MatrixLinearNs184.AbelianHeightsNs16.LinearRecurrenceNs110) : MatrixLinearNs184.AbelianHeightsNs16.IsFinrankExistsPred158 := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨finrank_eq_of_mvpoly_poly_lem_2 s f g a ha hF hG, finrank_le_of_mvpoly_poly_lem_14 s f g a ha hF hG, fun v abs_sum_le_lem_246 =>
    ⟨finrank_eq_lem_52 prop_fld_1538 hM3 hde s f g ⟨a, ha, hF, hG⟩ v abs_sum_le_lem_246, abs_ne_zero_lem_28 prop_fld_1538 s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end MatrixLinearNs184.M
