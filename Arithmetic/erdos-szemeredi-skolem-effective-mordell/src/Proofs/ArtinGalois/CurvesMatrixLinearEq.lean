module
public import Proofs.ArtinGalois.CurvesCardStruct24

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section IsMatrixDetExistsPred34
variable {F L : Type} [Field F] [Field L]

private lemma matrix_linear_eq_lem_10 (z : CoreArithmeticNs62 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [CoreArithmeticNs62.val]

private lemma sum_mem_lem_1576 (z : CoreArithmeticNs62 L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, matrix_linear_eq_lem_10, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← matrix_linear_eq_lem_10 z, ← matrix_linear_eq_lem_10 z]

private lemma polynomial_rings_mem_of_matrix_det_lem (z : CoreArithmeticNs62 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (diff_det_eq_of_matrix_lem_6 : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let tensorLiouvilleDef_40 : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = tensorLiouvilleDef_40.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = tensorLiouvilleDef_40.map z.φ := by
    ext c e
    exact matrix_linear_eq_lem_10 z ⟨V c e, hV c e⟩
  have h_matrix_eq_hyp_32 : (tensorLiouvilleDef_40.map z.φ).det = z.φ tensorLiouvilleDef_40.det := (RingHom.map_det z.φ tensorLiouvilleDef_40).symm
  have h_eq_hyp_5316 : (tensorLiouvilleDef_40.map z.φ).adjugate = tensorLiouvilleDef_40.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ tensorLiouvilleDef_40).symm
  have h_step_hyp_44282 : V.det = (tensorLiouvilleDef_40.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype tensorLiouvilleDef_40).symm
  have h_step_hyp_34290 : V.adjugate = tensorLiouvilleDef_40.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype tensorLiouvilleDef_40).symm
  have hd : z.φ tensorLiouvilleDef_40.det ≠ 0 := by rwa [hW, h_matrix_eq_hyp_32] at diff_det_eq_of_matrix_lem_6
  have core_arithmetic_exists_lem_828 : (tensorLiouvilleDef_40.det : L) ≠ 0 := fun h =>
    hd (by rw [show tensorLiouvilleDef_40.det = 0 from Subtype.ext h, map_zero])
  have hmem : (tensorLiouvilleDef_40.det : L)⁻¹ ∈ z.A := hinv _ tensorLiouvilleDef_40.det.2 (by rwa [matrix_linear_eq_lem_10])
  let e : z.A := ⟨(tensorLiouvilleDef_40.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ tensorLiouvilleDef_40.det)⁻¹ := by
    have h1 : e * tensorLiouvilleDef_40.det = 1 := Subtype.ext (by simp [e, core_arithmetic_exists_lem_828])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * tensorLiouvilleDef_40.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, h_step_hyp_44282, h_step_hyp_34290, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, matrix_linear_eq_lem_10, map_mul, he, hW, Matrix.inv_def, h_matrix_eq_hyp_32, h_eq_hyp_5316, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def matrixDetDef_60 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma artin_galois_eq_of_matrix_det_lem_26 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : matrixDetDef_60 W hW b = fun a => W a b := by
  ext a
  simp [matrixDetDef_60, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma sum_eq_of_matrix_det_lem_24 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (matrixDetDef_60 W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [matrixDetDef_60, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end IsMatrixDetExistsPred34

theorem matrix_eq_lem_2018 : IsMatrixDetExistsPred34 := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz diff_det_eq_of_matrix_lem_6
  classical
  set W : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 F := Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have abelianHeightsDef_556 : ∀ i b,
      suppCoeffDef P (.inr i) b ∈ z.A ∧ z.val (suppCoeffDef P (.inr i) b) = value_2 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (abelianHeightsDef_556 _ _).2
  have hinv := polynomial_rings_mem_of_matrix_det_lem z hz.inv V (fun b c => (abelianHeightsDef_556 _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨matrixDetDef_60 W diff_det_eq_of_matrix_lem_6, fun b => artin_galois_eq_of_matrix_det_lem_26 W diff_det_eq_of_matrix_lem_6 b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [sum_eq_of_matrix_det_lem_24]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := sum_mem_lem_1576 z (fun b => matrixDef_28 P j a b) (fun b => suppCoeffDef P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (abelianHeightsDef_556 i b).1)
    refine ⟨h.1, ?_⟩
    rw [combinatoricsGraphDef_376, h.2, sum_eq_of_matrix_det_lem_24]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (abelianHeightsDef_556 i b).2

end Corollaries.Curves
