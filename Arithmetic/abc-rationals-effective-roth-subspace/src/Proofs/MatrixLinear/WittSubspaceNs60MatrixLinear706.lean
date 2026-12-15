import Proofs.LinearRecurrence.WittSubspaceNs60MvpolyPolyMvpoly
import Proofs.CoreArithmetic.ExplicitBoundsCombinatoricsGraphIff
import Proofs.MatrixLinear.ExplicitBoundsMatrixLinearEq

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open NumberField Module Polynomial
open ExplicitBounds.WittSubspaceComplexNs (polynomial_rings_le_lem_316 witt_subspace_le_lem_850 combinatorics_graph_eq_lem_1380 witt_subspace_eq_zero_lem_246 abs_le_lem_486 combinatorics_graph_eq_lem_2140)
open MatrixLinearNs2016 (wittSubspaceDef_212 PolyStruct4)

variable {F : Type} [Field F] [NumberField F]

def matrixLinearDef_706 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def IsMatrixLinearIffPred66 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem matrix_linear_prop_of_sum_lem_104 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    matrixLinearDef_706 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem matrix_linear_eq_lem_7488 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ IsMatrixLinearIffPred66 y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [IsMatrixLinearIffPred66, funext_iff]

theorem matrix_linear_le_of_exp_abs_lem {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (matrixLinearDef_706 θ m i) ≤ E + d * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ + d := by
  have h := card_sum_le_lem_26 Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (log_height_ne_zero_lem_4 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (log_height_ne_zero_lem_4 θ)
      linarith [witt_subspace_le_lem_138 (m (i, a)) (θ ^ (a : ℕ)), matrix_linear_le_of_exp_abs_lem_2 hE (hm a),
        abs_le_lem_486 θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem matrix_linear_le_lem_840 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct4 F d θ f Δ co) (a : ℕ) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyMvpolyDef_220 f θ a) ≤
      (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + d := by
  have hθ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have hK : 0 ≤ (d + 1) * (wittSubspaceDef_212 d : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
    mul_nonneg (by positivity) (by linarith [discr_abs_le_lem_18 (F := F)])
  have h := card_sum_le_lem_26 (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (log_height_ne_zero_lem_4 θ) d.cast_nonneg
      have : Arithmetic2.artinGaloisDef (f.coeff (a + 1 + i)) ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
        hT.prop_fld_1480 (a + 1 + i)
      linarith [witt_subspace_le_lem_138 (f.coeff (a + 1 + i)) (θ ^ i), abs_le_lem_486 θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem matrix_linear_prop_of_log_exp_lem {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : PolyStruct4 F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) < w)
    (h_step_hyp_47216 : Real.log B + (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    IsAbsSumEqZeroPred2 ((IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ)) w B := by
  classical
  intro l hl log_height_le_lem_26
  have hD := discr_abs_le_lem_18 (F := F)
  have hθ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have h_discr_finrank_eq_hyp_2 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (wittSubspaceDef_212 d : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
    mul_nonneg (by positivity) (by linarith)
  have matrix_linear_eq_lem_10524 : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
    intro j p
    refine (exp_abs_le_lem_24 _).trans (Real.exp_le_exp.2 ?_)
    have : Arithmetic2.artinGaloisDef (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (θ ^ (j : ℕ) * y p.1) +
        wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
      hT.matrix_linear_prop_of_poly_finrank_lem _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (log_height_ne_zero_lem_4 θ) d.cast_nonneg
    linarith [polynomial_rings_le_lem_316 (θ ^ (j : ℕ)) (y p.1), abs_le_lem_486 θ j, hY p.1]
  have h_mem_hyp_1406 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (log_height_le_lem_26 _ ?_) ?_
    · rw [AddSubgroup.mem_comap, matrix_linear_eq_lem_7488]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [matrix_linear_prop_of_sum_lem_104, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.supp_sum_mem_lem_2]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (matrix_linear_eq_lem_10524 j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, coeff_ne_zero_of_val_lem⟩ := sum_ne_zero_lem_44 hT y l h_mem_hyp_1406
  by_contra h_ne_zero_hyp_608
  refine coeff_ne_zero_of_val_lem h_ne_zero_hyp_608 (hrel _ (fun i => ?_) hsum)
  have h := card_sum_le_lem_26 Finset.univ (fun a : Fin d => l (i, a) • mvpolyPolyMvpolyDef_220 f θ a)
    (B := Real.log B + ((d + 1) * wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + d))
    (by linarith [Real.log_nonneg h_discr_finrank_eq_hyp_2, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [witt_subspace_le_lem_138 (l (i, a)) (mvpolyPolyMvpolyDef_220 f θ a), matrix_linear_le_lem_840 hT a,
        log_le_of_abs_lem_24 h_discr_finrank_eq_hyp_2 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem matrix_det_ne_zero_of_sum_lem_12 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (core_arithmetic_eq_lem_15176 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 core_arithmetic_eq_lem_15176
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have h_mem_hyp_2074 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, h_eq_hyp_4730, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, h_eq_hyp_4730]; exact fun z _ => h_mem_hyp_2074 z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have diff_det_eq_of_matrix_lem_6 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => diff_det_eq_of_matrix_lem_6.ne_zero ?_⟩
  have h_eq_hyp_8270 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [matrix_linear_prop_of_sum_lem_104, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, h_eq_hyp_8270, map_zero] at h1
  exact h1

theorem FinrankMatrixDetStruct (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y i) ≤ Y) → L + Y + C * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
          Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨ArtinGaloisNs842, h_mem_hyp_258⟩ := combinatorics_graph_le_of_finrank_lem_4 d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (wittSubspaceDef_212 d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max ArtinGaloisNs842 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  have hD1 : 1 ≤ D := discr_abs_le_lem_18
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have h_le_hyp_1134 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have h_le_hyp_7608 : 0 ≤ C₁ * D := le_trans (by positivity) h_le_hyp_1134
  have h_step_hyp_43588 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right prop_fld_1538 hD1
  have h_le_hyp_12744 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right core_arithmetic_exists_lem_828 hD1
  have h_le_hyp_1746 : 0 ≤ d * K * D := by positivity
  have h_le_hyp_7138 : ArtinGaloisNs842 * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h_le_hyp_2430 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have h_mem_hyp_2608 : 0 ≤ Y := (log_height_ne_zero_lem_4 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have h_step_hyp_28538 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log w := Real.log_nonneg h_step_hyp_28538
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have h_ne_zero_hyp_538 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have h_log_height_eq_hyp_10 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
      have := combinatorics_graph_eq_lem_2140 (F := F) w
      rwa [Int.cast_natCast, log_abs_eq_lem_2 hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, h_log_height_eq_hyp_10, log_height_eq_zero_lem_14,
          witt_subspace_eq_zero_lem_246]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, log_height_eq_zero_lem_14]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_discr_finrank_eq_hyp_2 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_eq_hyp_8844 : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_hyp_22 : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := poly_exists_of_finrank_lem_2 F d hd
  have hθ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ K * D := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have h_step_hyp_47216 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 h_eq_hyp_8844]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, matrix_linear_eq_lem_7488, map_zsmul]
    exact ⟨0, matrixLinearDef_706 θ m, fun i => by simp⟩
  obtain ⟨v, h_mem_hyp_4258, diff_det_eq_of_matrix_lem_6, h_step_hyp_9184⟩ := matrix_linear_eq_lem_7260
    card_lt_lem_22 (μ × Fin d) _ w B (by omega) hB1 hU
    (matrix_linear_prop_of_log_exp_lem hT y w B hB1 hY hsize h_step_hyp_47216 hrel)
  rw [← hM] at h_step_hyp_9184
  obtain ⟨e, he⟩ := matrix_det_ne_zero_of_sum_lem_12 (WittSubspaceNs1164.lin_indep_eq_lem_8 d θ
      hT.linearIndependent) hd v diff_det_eq_of_matrix_lem_6
  choose P U hP using fun k => (matrix_linear_eq_lem_7488 y w _).1 (AddSubgroup.mem_comap.1 (h_mem_hyp_4258 (e k)))
  choose T h_step_hyp_21222 h_step_hyp_48750 using fun k => h_mem_hyp_258 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using h_step_hyp_21222
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = matrixLinearDef_706 θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left h_exp_hyp_22 hu, mul_le_mul_of_nonneg_left h_discr_finrank_eq_hyp_2 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 prop_fld_1538]
  have h_step_hyp_50100 : ∀ k i,
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (matrixLinearDef_706 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_le_hyp_5604 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (h_step_hyp_9184 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := matrix_linear_le_of_exp_abs_lem θ (v (e k)) i (by linarith) fun a => h_le_hyp_5604 (i, a)
    have := mul_le_mul_of_nonneg_left hθ core_arithmetic_exists_lem_828
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have val_fld_5822 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (T k) ≤ Real.log w + ArtinGaloisNs842 * D := by simpa only [log_abs_eq_lem_2 hw1] using h_step_hyp_48750 k
  have h_step_hyp_5276 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (T k * y i) ≤ Real.log w + ArtinGaloisNs842 * D + Y := by
    linarith [polynomial_rings_le_lem_316 (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [h_step_hyp_50100 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = matrixLinearDef_706 θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := matrix_linear_le_lem_1440 hw1 (U k i + Q k * y i)
  have h2 := witt_subspace_le_lem_850 (matrixLinearDef_706 θ (v (e k)) i) (-(T k * y i))
  rw [combinatorics_graph_eq_lem_1380, ← hsub] at h2
  have h3 : max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (matrixLinearDef_706 θ (v (e k)) i)) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [h_step_hyp_50100 k i]) (by linarith)
  linarith

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
