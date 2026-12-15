import Proofs.MatrixLinear.MatrixLinearNs812NormExists136

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B Module
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68)
variable {n n' : ℕ}
theorem finrank_iff_lem (f : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n' ℚ) (U : MatrixLinearNs1520 n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem matrix_eq_lem_522 (α : Matrix (Fin n') (Fin n) ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) = submoduleMatrixMatrixDef_2 α *ᵥ matrix_linear_prop_of_prime_lem_26 x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem matrix_linear_eq_of_matrix_lem_368 {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (A *ᵥ a) = d • α *ᵥ submoduleDef_248 a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ submoduleDef_248 a) e).trans (smul_mulVec _ _ _))
theorem matrix_linear_eq_lem_8380 {V : Type} [AddCommGroup V] [Module ℝ V] {U : MatrixLinearNs1520 n} {f f' : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (matrix_linear_prop_of_prime_lem_26 x) = f' (matrix_linear_prop_of_prime_lem_26 x))
    {z} (m : z ∈ matrixLinearDef_666 U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem core_arithmetic_eq_lem_5498 : IsMatrixLinearEqPred888 := by
  rintro m0 k abs_exists_lem_148 matrixLinearDef_1292 sp matrix_linear_le_lem_2338 mvpolyPolyIdealDef_138 S D g U ρ σ y y' u τ τ' v ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, r, val_fld_864, prop_fld_2136⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  obtain ⟨T, t, ex⟩ := matrix_linear_le_lem_2338 g E _ π s
  obtain ⟨w, submodule_eq_lem_196, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, core_arithmetic_le_lem_14 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.matrix_linear_exists_lem_398 (matrix_linear_le_lem_1950 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ matrixLinearDef_666 U, core_arithmetic_le_lem_14 ℝ b (submoduleMatrixMatrixDef_2 α *ᵥ z) = r z := fun z => matrix_linear_eq_lem_8380 (f := core_arithmetic_le_lem_14 ℝ b ∘ₗ (submoduleMatrixMatrixDef_2 α).mulVecLin) fun x p => by
    rw [val_fld_864, ← e x p, inj_eq_lem_406, matrix_eq_lem_522]; rfl
  obtain ⟨U', β, ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, -⟩ := matrixLinearDef_1292 D E (matrixLinearDef_1564 (S.C D)) T σ U α y y' u _ _ w (mvpolyPolyIdealDef_138 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.lin_indep_inj_eq_lem_2 (by rw [h.matrix_linear_le_of_matrix_lem_2, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (matrix_linear_le_lem_1950 x p).2 x' p']),
      h.lin_indep_inj_eq_lem_2 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← prop_fld_2136 _ o, h.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_522, e' _ o, h.artinGaloisDef_132 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m submodule_eq_lem_196
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w submodule_eq_lem_196).1
  have i : Set.InjOn β.mulVecLin U' := (finrank_iff_lem _ _).2 (core_arithmetic_exists_lem_1208.trans_le (((finrank_iff_lem α.mulVecLin U).1 fun x p x' p' z =>
    matrix_linear_le_lem_238 p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((abs_exists_lem_148 D E u u' w w' α wf wf').2 U U' β polynomial_rings_eq_lem_2634 matrix_linear_ne_zero_lem_334).1 ((k D u u' wf U U' matrix_linear_ne_zero_lem_334).2.2.2.2 core_arithmetic_exists_lem_1208.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := polynomial_rings_eq_lem_2634
  refine ⟨U', core_arithmetic_le_lem_14 ℚ b ∘ₗ β.mulVecLin, ⟨witt_subspace_eq_lem_336, m'.tgt, fun x p x' p' z => i p p' (h.lin_indep_inj_eq_lem_2 z), fun x p => ⟨h.complexAnalyticDef_30 _, fun x' p' =>
    (congrArg (core_arithmetic_le_lem_14 ℚ b) ((core_arithmetic_exists_lem_182 x p).1 x' p')).trans (h.matrix_linear_le_of_matrix_lem_2 _ _)⟩, core_arithmetic_le_lem_14 ℝ b ∘ₗ (submoduleMatrixMatrixDef_2 β).mulVecLin,
    fun x => (congrArg (core_arithmetic_le_lem_14 ℝ b) (matrix_eq_lem_522 β x).symm).trans (inj_eq_lem_406 _).symm, fun x p => ?_⟩, matrix_linear_ne_zero_lem_334, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * core_arithmetic_le_lem_14 ℝ b (submoduleMatrixMatrixDef_2 β *ᵥ x) - core_arithmetic_le_lem_14 ℝ b (submoduleMatrixMatrixDef_2 β *ᵥ x) * _ = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b (submoduleMatrixMatrixDef_2 β *ᵥ _)
    rw [h.artinGaloisDef_132 τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.matrix_linear_le_of_matrix_lem_2]
    exact congrArg (fun y => (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b y) (matrix_linear_eq_lem_8380 (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (submoduleMatrixMatrixDef_2 β).mulVecLin)
      (f' := (submoduleMatrixMatrixDef_2 β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (matrix_eq_lem_522 β x).symm).trans (core_arithmetic_exists_lem_182 x p).2) p)
  · refine MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_dvd_lem_58 (a N o (A₀ *ᵥ x) A _ (by rw [hA, matrix_linear_eq_of_matrix_lem_368 eA, map_smul, e _ p]) (matrix_linear_eq_lem_8846 _))
      (MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_prop_of_matrix_lem_262 ?_ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_eq_lem_5264 _ _))
    obtain rfl : B = core_arithmetic_le_lem_14 ℤ b (B₀ *ᵥ x') := core_arithmetic_exists_lem_626 (by rw [hB, matrix_linear_eq_lem_8846, matrix_linear_eq_of_matrix_lem_368 eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.core_arithmetic_ne_zero_lem_468 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, witt_subspace_eq_lem_3044, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
