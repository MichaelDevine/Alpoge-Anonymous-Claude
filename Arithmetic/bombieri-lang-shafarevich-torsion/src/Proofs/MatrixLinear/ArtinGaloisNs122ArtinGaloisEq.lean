import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.AbelianHeights.ArtinGaloisNs122LogExpLe

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

namespace ProjectiveVarieties.E.ArtinGaloisNs122

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : PolynomialRingsNs1434 s N K}

theorem artin_galois_eq_lem_2814 {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : IdealFinrankCoeffStruct c H F → IdealFinrankCoeffStruct c' H' F :=
  fun ⟨L, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, g, h1, h2⟩ => ⟨L, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, g, h1.trans l, fun α => log_exp_le_lem_176 l' (h2 α)⟩

omit [NumberField K] in
theorem matrix_linear_eq_lem_14106 [CharZero K] (o : CoreArithmeticNs14) (subsetLogPrice : IsArtinGaloisSubsetPred) (gi : IsArtinGaloisIffPred82) (g : ComplexAnalyticNs74 n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → CombinatoricsGraphNs8 N ℂ, idealMatrixDetDef G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, ConvexMeasureNs14 n d a b k G) ∧ IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 (φ ∘ y)) (N - (n + 1)) e' (idealMatrixDetDef G) := by
  have g' := ((o.val_fld_1050 s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, h_le_hyp_10430, hG⟩ := o.val_fld_4590 s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, h_le_hyp_10430.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (h_le_hyp_10430 ▸ g'), ?_⟩
  have := (subsetLogPrice s N _ d e' K ℂ φ F g.matrix_linear_eq_zero_lem_420).1 _ h
  rwa [artinGaloisDef_934, Set.image_insert_eq, map_zero, ← Set.range_comp, h_le_hyp_10430] at this

theorem complex_analytic_ne_zero_lem_6 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (subsetLogPrice : IsArtinGaloisSubsetPred) : IsArtinGaloisIffPred82 → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → IsLogHeightDiscrFinrankExistsPred8 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred30 → IsDiscrFinrankAbsEqZeroPred := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, MatrixLinearNs2814⟩ ⟨E, pE, matrix_linear_eq_lem_12938, h3, MatrixLinearNs1458⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have matrix_linear_eq_lem_2250 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have coreArithmeticDef_1054 : Computable fun u => cm u * (1 + 1) + ((matrix_linear_eq_lem_12938 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.val_fld_2690 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, coreArithmeticDef_1054.comp matrix_linear_eq_lem_2250, fun σ s N n d a b K _ _ F sz a0 g matrix_linear_eq_lem_4104 M M0 tac_step_4 => ?_⟩
  obtain ⟨H, H0, hH⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 o.val_fld_6696 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH tac_step_4
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_le_hyp_10430, derivSumDef_2, ap, gc'⟩ := matrix_linear_eq_lem_14106 o subsetLogPrice gi g φ y gc
  obtain ⟨k, polynomial_rings_eq_lem_418, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (derivSumDef_2 j).trans (by omega)⟩
  obtain ⟨p, core_arithmetic_ne_zero_lem_632, τ', linear_recurrence_eq_zero_of_submodule_matrix_lem_4, mv⟩ := P ⟨a0, matrix_linear_eq_lem_4104⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_hyp_60024⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := MatrixLinearNs1458 u k p _ _ K y τ (by omega) core_arithmetic_ne_zero_lem_632 (Nat.mul_pos M0 d.factorial_pos) h_step_hyp_60024 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have PolynomialRingsNs1846 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact artin_galois_eq_lem_2814 (Nat.mul_le_mul_right _ (by omega)) ((e.val_fld_5762 (cm u) _ _ _ 1 _ 1 r1 PolynomialRingsNs1846).2.2.2.2.2.2.1 (one_mul _).ge).1
    (MatrixLinearNs2814 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (PolynomialRingsNs1846.trans (e.val_fld_5762 _ 0 _ 0 0 _ 1 r1 PolynomialRingsNs1846).1) (h_le_hyp_10430 ▸ mv) fun i =>
      log_exp_le_lem_176 ((Real.exp_le_exp.2 (ht i)).trans (up e.val_fld_5762 (matrix_linear_eq_lem_12938 u) r1 M0 D1 (u := u) (by omega))) (o.val_fld_6696 K _).1)

theorem computable_eq_lem_80 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (subsetLogPrice : IsArtinGaloisSubsetPred) : IsComputableMonoExistsPred → IsArtinGaloisIffPred82 → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → AbelianHeightsStruct52 → IsLogHeightDiscrFinrankExistsPred28 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred236 → IsDiscrFinrankComputableExistsPred10 := by
  rintro mvpolyPolyDef_182 gi ⟨c1, h1, H1⟩ ⟨cm, hm, MatrixLinearNs2814⟩ tt ⟨E, pE, matrix_linear_eq_lem_12938, h3, MatrixLinearNs1458⟩ fd J matrix_eq_zero_lem_168
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).2.1
  have tensorPower : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have coreArithmeticDef_2748 : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (tensorPower (mu (cs 2) i0) i0)))
  obtain ⟨s2, h_le_hyp_13938, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu coreArithmeticDef_2748 (matrix_eq_zero_lem_168.comp (ad hm i0))) (tensorPower (mu (cs 2) i0) hm))) coreArithmeticDef_2748, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp h_le_hyp_13938).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, coreArithmeticDef_1054, coreArithmeticDef_1512, ideal_mem_lem_64⟩ := mvpolyPolyDef_182 (fun u => cm u * (1 + 1) + ((matrix_linear_eq_lem_12938 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp h_le_hyp_13938) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.val_fld_2690 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have abs_le_lem_2302 : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), coreArithmeticDef_1054.comp (ad abs_le_lem_2302 (h2.comp abs_le_lem_2302)), fun σ s N n d a b K _ _ F sz a0 g matrix_linear_eq_lem_4104 matrixLinearDef_666 M H M0 H0 tac_step_4 hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH tac_step_4
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_le_hyp_10430, derivSumDef_2, ap, gc'⟩ := matrix_linear_eq_lem_14106 o subsetLogPrice gi g φ y gc
  obtain ⟨k, polynomial_rings_eq_lem_418, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (derivSumDef_2 j).trans (by omega)⟩
  obtain ⟨p, core_arithmetic_ne_zero_lem_632, τ', linear_recurrence_eq_zero_of_submodule_matrix_lem_4, mv⟩ := P ⟨a0, matrix_linear_eq_lem_4104⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_hyp_60024⟩ := (tt _ K ℂ φ _ k p y τ').1 linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  have lc := (ideal_mem_lem_64 _).trans (coreArithmeticDef_1512 (Nat.add_le_add_left polynomial_rings_eq_lem_418 (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at h_step_hyp_60024 lc ⊢
  rw [← hu] at h_step_hyp_60024 lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := MatrixLinearNs1458 (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) h_step_hyp_60024 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have PolynomialRingsNs1846 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' h_step_hyp_24478 hJ' => ?_⟩
  have finrank_exists_lem_34 : finrank ℚ K ≤ u := by omega
  have matrix_linear_eq_lem_2250 : c1 σ ≤ u := by omega
  have IsMatrixSumEqPred2 := fun i => log_height_finrank_log_le_lem_8 o.val_fld_6696 (hy i).1
  have U := up e.val_fld_5762 (matrix_linear_eq_lem_12938 (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have WittSubspaceNs1172 := PolynomialRingsNs1846.trans (e.val_fld_5762 ((matrix_linear_eq_lem_12938 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 PolynomialRingsNs1846).1
  have SchemesCurvesNs650 := ((e.val_fld_5762 (cm u) ((matrix_linear_eq_lem_12938 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 PolynomialRingsNs1846).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.val_fld_5762 _ c _ _ 0 _ _ r1 PolynomialRingsNs1846).2.2.1 (by omega) le_rfl le_rfl)
  refine artin_galois_eq_lem_2814 (Nat.mul_le_mul_right _ (by omega)) ((matrix_linear_exists_of_poly_lem r1 h_step_hyp_24478).1.trans_le (mul_le_mul_of_nonneg_right SchemesCurvesNs650 (by positivity)))
    (MatrixLinearNs2814 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (matrix_linear_exists_of_poly_lem (B := 1) r1 h_step_hyp_24478).2) (h_le_hyp_10430 ▸ mv) fun i =>
      log_exp_le_lem_176 (fin r1 finrank_exists_lem_34 matrix_linear_eq_lem_2250 H0 h_step_hyp_24478 D1 hJ' IsMatrixSumEqPred2 U ((ht i).trans_eq (by rw [← e2]))) (o.val_fld_6696 K _).1)

end ProjectiveVarieties.E.ArtinGaloisNs122
