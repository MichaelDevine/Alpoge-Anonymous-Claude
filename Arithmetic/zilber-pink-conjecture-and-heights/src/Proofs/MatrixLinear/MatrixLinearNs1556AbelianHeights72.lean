import Proofs.MatrixLinear.MatrixLinearNs1556MatrixLinearNs1734
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1556
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636 MatrixLinearNs2740
variable {D : PolynomialRingsNs280} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → CoreArithmeticNs1920 D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def abelianHeightsDef_72 (Θ : ∀ i, Fin (n i) → CoreArithmeticNs1920 D.n R) : CoreArithmeticNs1920 D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem matrix_lt_lem_114 (f : R →+* S) (Θ) : f.mapMatrix (abelianHeightsDef_72 C Θ) = abelianHeightsDef_72 C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [abelianHeightsDef_72, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← abs_eq_lem_1280 f, ← matrix_sum_eq_lem_132]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem matrix_linear_eq_of_sum_lem_38 [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (MatrixLinearNs996 : 0 < N) (hC : ∀ i j, matrixMatrixDef_106 ℚ (C i j) = (N * c i j) • (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → CoreArithmeticNs1920 D.n R} {v : CoreArithmeticNs1920 D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • abelianHeightsDef_72 C Θ = v := by
  have k : mvpolyPolyMvpolyDef_106 R (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * matrix_linear_mem_lem_2370 D.L R = 1 := by
    rw [show matrix_linear_mem_lem_2370 D.L R = mvpolyPolyMvpolyDef_106 R (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, abelianHeightsDef_72, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := matrix_linear_eq_lem_12614 (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (matrix_linear_mem_lem_2370 D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show mvpolyPolyMvpolyDef_106 R (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ a l = algebraMap ℚ R ((matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem matrix_linear_eq_lem_4000 (f : R →+* S) (a : IsPolynomialRingsEqPred490 D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem matrix_linear_eq_lem_9926 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (absDef_436 : IsFinrankInjEqZeroPred) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) : PolynomialRingsNs526 := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  obtain ⟨π, h, polynomial_rings_eq_lem_3886⟩ := idealSumDef core_arithmetic_le_lem_6338 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (polynomial_rings_eq_lem_3886 (Pi.single i 1)))
  choose γ h_mem_hyp_2934 h_step_hyp_49720 using fun i j => (g i j).2
  obtain ⟨⟨b, matrix_linear_eq_lem_4104⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have MatrixLinearNs996 : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero matrix_linear_eq_lem_4104))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → CoreArithmeticNs1920 D.n ℤ, ∀ i j, matrixMatrixDef_106 ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at MatrixLinearNs996 hC
  refine ⟨N₀, MatrixLinearNs996, fun M ν M0 LinearRecurrenceNs110 T H => ?_⟩
  have MatrixLinearNs2180 := mul_pos MatrixLinearNs996 M0
  have PolynomialRingsNs1402 : 3 ∣ N₀ * M := dvd_mul_of_dvd_right LinearRecurrenceNs110 _
  have gi : ∀ {A B : CoreArithmeticNs1920 D.n ℤ}, matrixMatrixDef_106 ℚ A = matrixMatrixDef_106 ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N MatrixLinearNs996 MatrixLinearNs1366 γ m => (T.int N MatrixLinearNs996 MatrixLinearNs1366 γ m).1
  have WittSubspaceNs1172 : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β : matrixLinearDef_768 D.n, ν N (submoduleDef_162 γ) = submoduleDef_162 β → MatrixLinearNs774 N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [matrix_zmod_iff_lem_18, gi (d2.trans (map_mul (matrixMatrixDef_106 ℚ) _ _).symm), map_mul, core_arithmetic_mem_lem_1012 d1, one_mul]
  have SchemesCurvesNs650 : ∀ N, 0 < N → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ t : CoreArithmeticNs1920 D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := H γ m
    have := matrix_zmod_iff_lem_18.1 (WittSubspaceNs1172 _ _ (mul_pos MatrixLinearNs2180 a) PolynomialRingsNs1402 (dvd_mul_right _ N) γ m _ polynomial_rings_eq_lem_4406)
    rw [Units.val_mul, map_mul, core_arithmetic_mem_lem_1012 mvpoly_poly_eq_lem_1986, one_mul, ← matrix_zmod_iff_lem_18] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using SchemesCurvesNs650
  obtain ⟨u, hu⟩ : ∃ u : ℕ → CoreArithmeticNs1920 D.n ℤ, ∀ N, u N = 1 + M • abelianHeightsDef_72 C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [matrix_zmod_iff_lem_18, hu, hu, map_add, map_add, map_nsmul, map_nsmul, matrix_lt_lem_114, matrix_lt_lem_114]
    congr 3
    funext i j
    refine (matrix_zmod_iff_lem_18.1 fun k l => ?_).symm
    have := WittSubspaceNs1172 _ _ (mul_pos MatrixLinearNs2180 a) (PolynomialRingsNs1402.mul_right N) (mul_dvd_mul_left _ d) _ (h_mem_hyp_2934 i j) _
      (hB _ (mul_pos MatrixLinearNs2180 a') (PolynomialRingsNs1402.mul_right N) _ (h_mem_hyp_2934 i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (h_mem_hyp_2934 i j), hτ N' a _ (h_mem_hyp_2934 i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 MatrixLinearNs2180.ne') this
  have linear_recurrence_eq_lem_96 : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := val_lt_lem_128 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el fx absDef_436 val_fld_3346 abs_subset_lem h t s polynomial_rings_eq_lem_3886 T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos MatrixLinearNs2180 m.factorial_pos, PolynomialRingsNs1402.mul_right _⟩) fun N a => (linear_recurrence_eq_lem_96 N a).mono fun m d => d.mul_left _
  have complexAnalyticDef_66 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixDetDef_42.mapMatrix (IsMatrixEqPred42 fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * matrixMatrixDef_106 SchemesCurvesNs4 γ.1 := fun γ m =>
    (complexAnalyticDef_128 _ ((el D).2.2.1 γ m) (IsPolynomialRingsIffPred36.mapMatrix (IsMatrixEqPred42 _)) fun k => (hB _ (mul_pos MatrixLinearNs2180 k.factorial_pos) (PolynomialRingsNs1402.mul_right _) γ m).symm).trans
      (congrArg _ (matrix_eventually_lem_2 (algebraMap ℚ SchemesCurvesNs4) _))
  have sq : ∀ {A A' : CoreArithmeticNs1920 D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : matrixDetDef_42.mapMatrix (IsMatrixEqPred42 fun m => u m.factorial) = w := by
    rw [show (IsMatrixEqPred42 fun m => u m.factorial) = 1 + M • abelianHeightsDef_72 C fun i j => IsMatrixEqPred42 fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, matrix_lt_lem_114]; exact hu _, map_add, map_one, map_nsmul, matrix_lt_lem_114,
      matrix_linear_eq_of_sum_lem_38 C MatrixLinearNs996 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (mvpolyPolyMvpolyDef_106 SchemesCurvesNs4) (hg i)
    rw [matrix_linear_mem_lem_1034, ← sum_eq_lem_322, abs_eq_lem_1280, map_sum] at e1
    have e2 : (w - 1) * mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at complexAnalyticDef_38
      rw [sub_mul, one_mul, complexAnalyticDef_38]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996]
    refine (det_eq_lem_154 abelianHeightsDef_260).mul_right_cancel ?_
    rw [sub_mul, ← abelianHeightsDef_260.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (IsMatrixEqPred42 fun m => τ m.factorial (γ i j)) = (IsMatrixEqPred42 fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      matrixMatrixDef_106 _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, matrix_eventually_lem_2]; exact (hτ _ m.factorial_pos _ (h_mem_hyp_2934 i j)).symm,
      map_sub, matrix_eventually_lem_2, map_smul, ← h_step_hyp_49720, map_sub, map_one, show mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 (submoduleDef_162 (γ i j)) = _ from matrix_eventually_lem_2 (algebraMap ℚ SchemesCurvesNs4) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, complexAnalyticDef_66 _ (h_mem_hyp_2934 i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (separable_eq_lem_16 N m).mapMatrix (IsMatrixEqPred42 fun m => u m.factorial) = matrixMatrixDef_106 (ZMod N) (u N) :=
    (linear_recurrence_eq_lem_96 N a).mono fun m d => (matrix_zmod_iff_lem_18.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β MatrixLinearNs1366 k => ?_⟩
  · have := abelianHeightsDef_260.2 (matrixDetDef_42 ∘ Int.castRingHom _ ∘ x)
    rw [sum_eq_lem_322, ← matrix_sum_eq_lem_132 matrixDetDef_42, ← matrix_sum_eq_lem_132 matrixDetDef_42, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (mvpolyPolyDef_950 this a)).exists
    rw [map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← sum_eq_lem_322, a1, matrix_linear_eq_lem_4000] at a2
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← sum_eq_lem_322, a2]
  · have e1 : mvpolyPolyMvpolyDef_106 SchemesCurvesNs4 π *ᵥ (matrixDetDef_42 ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [matrix_linear_eq_lem_4000, ← matrix_linear_eq_lem_4000 (algebraMap ℚ SchemesCurvesNs4)]
      exact (sum_eq_lem_322 _ _ _).trans ((congrArg (algebraMap ℚ SchemesCurvesNs4 ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (matrixDetDef_42 ∘ Int.castRingHom _ ∘ x)) complexAnalyticDef_38
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, sum_eq_lem_322] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (ideal_zmod_eventually_lem (congrFun this i) a)).exists
    have a3 := congrFun (sum_eq_lem_322 (separable_eq_lem_16 N m) (IsMatrixEqPred42 fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, matrix_linear_eq_lem_4000, sum_eq_lem_322] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 abelianHeightsDef_260.2 (mul_nonsing_inv _ abelianHeightsDef_260.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← matrixDetDef_42.map_det, ← map_mul,
      show matrix_linear_mem_lem_2370 D.L SchemesCurvesNs4 = (algebraMap ℚ SchemesCurvesNs4).mapMatrix (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ SchemesCurvesNs4) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (ideal_zmod_eventually_lem (y := 1) ((((det_ne_zero_lem_14 D.mem).isUnit.map (algebraMap ℚ SchemesCurvesNs4)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one matrixDetDef_42).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [matrix_zmod_iff_lem_18, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := complexAnalyticDef_66 γ m
    rw [← matrix_eventually_lem_2 matrixDetDef_42, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((linear_recurrence_eq_lem_96 N a).and f1).and (mvpolyPolyDef_950 this a)).exists
    rw [map_mul, map_mul, a1, matrix_eventually_lem_2] at a2
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, ← a2, ← matrix_zmod_iff_lem_18.1 (WittSubspaceNs1172 N _ (mul_pos MatrixLinearNs2180 l.factorial_pos) MatrixLinearNs1366 (a0.mul_left _) γ m β k)]
    rfl

end PureShimura.MatrixLinearNs826.MatrixLinearNs1556
