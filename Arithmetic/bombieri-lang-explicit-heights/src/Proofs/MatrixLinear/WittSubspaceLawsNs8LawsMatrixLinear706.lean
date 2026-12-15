module
public import Proofs.LinearRecurrence.WittSubspaceLawsNs8MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceLawsNs8
open NumberField Module Polynomial
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

variable {F : Type} [Field F] [NumberField F]

def matrixLinearDef_706 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem matrix_linear_prop_of_sum_lem_104 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    matrixLinearDef_706 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def IsMatrixLinearIffPred66 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem matrix_linear_eq_lem_7488 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ IsMatrixLinearIffPred66 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold IsMatrixLinearIffPred66
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem matrix_linear_le_of_exp_abs_lem_2 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : artinGaloisDef n ≤ E := by
  have := log_le_of_abs_lem_24 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4)
include witt_subspace_eq_of_mvpoly_poly_lem_350

theorem matrix_linear_le_lem_1440 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 ((w : 𝓞 F) * x) := by
  have h0 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 ((w : 𝓞 F) * x)
  rw [inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 x h0]
  intro σ
  have h1 := (inf_place_exp_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem matrix_linear_le_of_exp_abs_lem {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : logHeightFinrankDef_2 (matrixLinearDef_706 θ m i) ≤ E + d * logHeightFinrankDef_2 θ + d := by
  rw [matrix_linear_prop_of_sum_lem_104]
  have h_ne_zero_hyp_2022 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)), logHeightFinrankDef_2 (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * logHeightFinrankDef_2 θ := by
    intro a _
    have h1 := witt_subspace_le_lem_138 witt_subspace_eq_of_mvpoly_poly_lem_350 (m (i, a)) (θ ^ (a : ℕ))
    have h2 := matrix_linear_le_of_exp_abs_lem_2 hE (hm a)
    have h3 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 θ a
    have h4 : (a : ℝ) * logHeightFinrankDef_2 θ ≤ d * logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) h_ne_zero_hyp_2022
    linarith
  have hnn : 0 ≤ E + d * logHeightFinrankDef_2 θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_ne_zero_hyp_2022
    linarith
  have h := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ _ hnn h_abs_hyp_36
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem matrix_linear_le_lem_840 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : PolyStruct14 F d θ f Δ co) (a : ℕ) : logHeightFinrankDef_2 (mvpolyPolyMvpolyDef_220 f θ a) ≤ (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F + d := by
  unfold mvpolyPolyMvpolyDef_220
  have hD : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 witt_subspace_eq_of_mvpoly_poly_lem_350
  have hθ : logHeightFinrankDef_2 θ ≤ primitiveElementConstant d * discrLogAbsDef_6 F := hT.hθ
  have h_ne_zero_hyp_2022 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (f.natDegree - a),
      logHeightFinrankDef_2 (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F := by
    intro i hi
    rw [Finset.mem_range, hT.nat_deg_fld] at hi
    have h1 := witt_subspace_le_lem_138 witt_subspace_eq_of_mvpoly_poly_lem_350 (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : artinGaloisDef (f.coeff (a + 1 + i)) ≤ primitiveElementConstant d * discrLogAbsDef_6 F := hT.prop_fld_1834 (a + 1 + i)
    have h3 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 θ i
    have h4 : (i : ℝ) * logHeightFinrankDef_2 θ ≤ d * (primitiveElementConstant d * discrLogAbsDef_6 F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ h_ne_zero_hyp_2022 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ hnn h_abs_hyp_36
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.nat_deg_fld]; exact_mod_cast Nat.sub_le d a
  linarith

theorem matrix_linear_prop_of_log_exp_lem {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : PolyStruct14 F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, logHeightFinrankDef_2 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F) < w)
    (h_step_hyp_47216 : Real.log B + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    WittSubspaceWeightNs10.Core.IsAbsSumEqZeroPred2 ((IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ)) w B := by
  classical
  intro l hl log_height_le_lem_26
  have hD : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 witt_subspace_eq_of_mvpoly_poly_lem_350
  have hθ : logHeightFinrankDef_2 θ ≤ primitiveElementConstant d * discrLogAbsDef_6 F := hT.hθ
  have h_ne_zero_hyp_2022 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ
  have h_discr_finrank_eq_hyp_2 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_mem_hyp_1406 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ) := by
      rw [AddSubgroup.mem_comap, matrix_linear_eq_lem_7488]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [matrix_linear_prop_of_sum_lem_104, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have h_step_hyp_42908 := log_height_le_lem_26 _ hmem
    apply Int.eq_zero_of_abs_lt_dvd h_step_hyp_42908
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F) := by
      intro p
      refine (exp_abs_le_lem_24 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : artinGaloisDef (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ logHeightFinrankDef_2 (θ ^ (j : ℕ) * y p.1) + primitiveElementConstant d * discrLogAbsDef_6 F :=
        hT.prop_fld_682 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (θ ^ (j : ℕ)) (y p.1)
      have h3 := abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 θ j
      have h4 : (j : ℝ) * logHeightFinrankDef_2 θ ≤ d * (primitiveElementConstant d * discrLogAbsDef_6 F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ h_ne_zero_hyp_2022 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨h_step_hyp_1454, coeff_ne_zero_of_val_lem⟩ := sum_ne_zero_lem_44 hT y l h_mem_hyp_1406
  by_contra h_ne_zero_hyp_608
  apply coeff_ne_zero_of_val_lem h_ne_zero_hyp_608
  apply hrel _ _ h_step_hyp_1454
  intro i
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHeightFinrankDef_2 (l (i, a) • mvpolyPolyMvpolyDef_220 f θ a) ≤ Real.log B + ((d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F + d) := by
    intro a _
    have h1 := witt_subspace_le_lem_138 witt_subspace_eq_of_mvpoly_poly_lem_350 (l (i, a)) (mvpolyPolyMvpolyDef_220 f θ a)
    have h2 : artinGaloisDef (l (i, a)) ≤ Real.log B := log_le_of_abs_lem_24 h_discr_finrank_eq_hyp_2 (by exact_mod_cast hl (i, a))
    have h3 := matrix_linear_le_lem_840 witt_subspace_eq_of_mvpoly_poly_lem_350 hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F + d) := by
    have h1 := Real.log_nonneg h_discr_finrank_eq_hyp_2
    have h2 : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * discrLogAbsDef_6 F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ _ hnn h_abs_hyp_36
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem matrix_det_ne_zero_of_sum_lem_12 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (core_arithmetic_eq_lem_15176 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have h_step_hyp_62598 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [h_step_hyp_62598, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr core_arithmetic_eq_lem_15176
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have h_submodule_hyp_24 : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have h_eq_hyp_8408 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [h_submodule_hyp_24]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, h_mem_hyp_2074]
    intro z _
    exact h_eq_hyp_8408 z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_58
  have h_step_hyp_52292 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h_eq_hyp_8270 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, matrix_linear_prop_of_sum_lem_104, map_sum,
      map_pow, r, h_step_hyp_62598, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply h_step_hyp_52292.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, h_eq_hyp_8270] at h1
  exact h1

theorem matrix_linear_prop_lem_2510 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (indep : WittSubspaceWeightNs10.Core.MatrixDetCardStruct)
    (residue : IsFinrankExistsPred36) : IsFinrankMatrixDetExistsPred2 := by
  intro d μ _ _
  classical
  obtain ⟨ArtinGaloisNs842, h_mem_hyp_258⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with val_fld_5610
  set h_step_hyp_5560 : ℝ := max ArtinGaloisNs842 0 with h_step_hyp_3890
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_step_hyp_5560 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_step_hyp_5560 + 3 with hC
  set D : ℝ := discrLogAbsDef_6 F with h_step_hyp_8568
  have hD : 1 ≤ D := discr_abs_le_lem_18 witt_subspace_eq_of_mvpoly_poly_lem_350
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_hyp_13376 : 0 ≤ h_step_hyp_5560 := le_max_right _ _
  have h_le_hyp_4646 : ArtinGaloisNs842 ≤ h_step_hyp_5560 := le_max_left _ _
  have h_le_hyp_13714 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [val_fld_5610]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_le_hyp_12362 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_step_hyp_17312 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_step_hyp_5560 * D + 3 * D := by rw [hC]; ring
  have h_step_hyp_43588 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right prop_fld_1538 hD
  have h_le_hyp_12744 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right core_arithmetic_exists_lem_828 hD
  have h_le_hyp_1746 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 hK0) (by linarith)
  have h_le_hyp_7138 : ArtinGaloisNs842 * D ≤ h_step_hyp_5560 * D := mul_le_mul_of_nonneg_right h_le_hyp_4646 (by linarith)
  have h_le_hyp_4156 : 0 ≤ h_step_hyp_5560 * D := mul_nonneg h_le_hyp_13376 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_mem_hyp_2608 : 0 ≤ Y := (log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_step_hyp_28538 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_exp_hyp_116 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_log_height_eq_hyp_10 : logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
    have := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, log_abs_eq_lem_2 hw1] at this
  have h_log_le_hyp_998 : 0 ≤ Real.log w := Real.log_nonneg h_step_hyp_28538
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_step_hyp_21066
  rcases Nat.eq_zero_or_pos B with hB0 | h_lt_hyp_1470
  ·
    have h_ne_zero_hyp_538 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases matrix_linear_eq_lem_7622 : b = i
        · simp [matrix_linear_eq_lem_7622]
        · simp [matrix_linear_eq_lem_7622, Matrix.diagonal_apply_ne _ matrix_linear_eq_lem_7622]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases matrix_linear_eq_lem_7622 : b = i
        · rw [if_pos matrix_linear_eq_lem_7622, zero_mul, zero_add, mul_one, h_log_height_eq_hyp_10]
          linarith
        · rw [if_neg matrix_linear_eq_lem_7622, zero_mul, zero_add, mul_zero, log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
          linarith
      · rw [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
        linarith
      · by_cases matrix_linear_eq_lem_7622 : b = i
        · rw [if_pos matrix_linear_eq_lem_7622, witt_subspace_eq_zero_lem_246 witt_subspace_eq_of_mvpoly_poly_lem_350]
          linarith
        · rw [if_neg matrix_linear_eq_lem_7622, log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
          linarith
  have hB1 : 1 ≤ B := h_lt_hyp_1470
  have h_discr_finrank_eq_hyp_2 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_eq_hyp_8844 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_hyp_22 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_log_le_hyp_1030 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_eq_hyp_8844
  obtain ⟨θ, f, Δ, co, hT⟩ := witt_subspace_le_lem_752 F d hd
  have hθ : logHeightFinrankDef_2 θ ≤ K * D := hT.hθ
  have h_ne_zero_hyp_2022 := log_height_ne_zero_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 θ
  have hind := MatrixLinearNs2584.lin_indep_eq_lem_12 d θ hT.indep
  have h_step_hyp_47216 : Real.log B + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_eq_hyp_8844 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * discrLogAbsDef_6 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_exp_hyp_116
  have h_eq_hyp_6396 := matrix_linear_prop_of_log_exp_lem witt_subspace_eq_of_mvpoly_poly_lem_350 hT y w B hB1 hY hsize h_step_hyp_47216 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, matrix_linear_eq_lem_7488]
    refine ⟨0, matrixLinearDef_706 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, matrix_linear_prop_of_sum_lem_104, matrix_linear_prop_of_sum_lem_104, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_mem_hyp_4258, diff_det_eq_of_matrix_lem_6, h_step_hyp_9184⟩ := indep (μ × Fin d) ((IsMatrixLinearIffPred66 y w).comap (matrixLinearDef_706 (d := d) θ)) w B
    (by omega) (by omega) hU h_eq_hyp_6396
  rw [← hM] at h_step_hyp_9184
  obtain ⟨e, he⟩ := matrix_det_ne_zero_of_sum_lem_12 hind hd v diff_det_eq_of_matrix_lem_6
  have h_exists_hyp_354 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = matrixLinearDef_706 θ (v (e k)) i := by
    intro k
    have := h_mem_hyp_4258 (e k)
    rwa [AddSubgroup.mem_comap, matrix_linear_eq_lem_7488] at this
  choose P U hP using h_exists_hyp_354
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ logHeightFinrankDef_2 t ≤ artinGaloisDef (w : ℤ) + ArtinGaloisNs842 * D :=
    fun k => h_mem_hyp_258 F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_step_hyp_21222 h_step_hyp_48750 using hres
  choose Q hQ using h_step_hyp_21222
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = matrixLinearDef_706 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_le_hyp_5604 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_step_hyp_9184 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have matrix_linear_eq_lem_9940 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_le_hyp_14014 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_eq_hyp_8202 := mul_le_mul_of_nonneg_right h_le_hyp_14014 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have core_arithmetic_eq_lem_23628 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right prop_fld_1538 h5
      have h_dvd_hyp_98 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 h_dvd_hyp_98
      have matrix_linear_eq_lem_662 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have matrix_linear_eq_lem_8308 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [matrix_linear_eq_lem_8308]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_exp_hyp_116]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_step_hyp_50100 : ∀ k i, logHeightFinrankDef_2 (matrixLinearDef_706 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_step_hyp_4904 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := matrix_linear_le_of_exp_abs_lem witt_subspace_eq_of_mvpoly_poly_lem_350 θ (v (e k)) i h_step_hyp_4904 (fun a => h_le_hyp_5604 k (i, a))
    have h2 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ core_arithmetic_exists_lem_828
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_eq_hyp_8270 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => matrixLinearDef_706 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_eq_hyp_8270]
    exact he
  · intro k i
    have val_fld_5822 : logHeightFinrankDef_2 (T k) ≤ Real.log w + ArtinGaloisNs842 * D := by
      have := h_step_hyp_48750 k
      rwa [log_abs_eq_lem_2 hw1] at this
    have h_step_hyp_5276 : logHeightFinrankDef_2 (T k * y i) ≤ Real.log w + ArtinGaloisNs842 * D + Y := by
      linarith [polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_step_hyp_50100 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := matrix_linear_le_lem_1440 witt_subspace_eq_of_mvpoly_poly_lem_350 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = matrixLinearDef_706 θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := witt_subspace_le_lem_850 witt_subspace_eq_of_mvpoly_poly_lem_350 (matrixLinearDef_706 θ (v (e k)) i) (-(T k * y i))
      rw [combinatorics_graph_eq_lem_1380 witt_subspace_eq_of_mvpoly_poly_lem_350] at h1
      have h2 := h_step_hyp_50100 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (logHeightFinrankDef_2 (matrixLinearDef_706 θ (v (e k)) i)) (logHeightFinrankDef_2 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) := max_le_max h2 h_step_hyp_5276
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceLawsNs8

namespace Arithmetic2.V.WittSubspaceNs60
open WittSubspaceLawsNs8

theorem matrix_linear_eq_lem_2850 : IsWittSubspaceEqPred850 := fun witt_subspace_eq_of_mvpoly_poly_lem_350 indep =>
  ⟨witt_subspace_eq_lem_2510 witt_subspace_eq_of_mvpoly_poly_lem_350, matrix_linear_prop_lem_2510 witt_subspace_eq_of_mvpoly_poly_lem_350 indep (witt_subspace_eq_lem_2510 witt_subspace_eq_of_mvpoly_poly_lem_350)⟩

end Arithmetic2.V.WittSubspaceNs60
