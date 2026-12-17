module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section numberFieldMatrixDetDef_15
variable {F L : Type} [Field F] [Field L]

private lemma aux_sym_12 (z : AuxStruct13 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [AuxStruct13.val]

private lemma sum_eq_lem_679 (z : AuxStruct13 L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, aux_sym_12, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← aux_sym_12 z, ← aux_sym_12 z]

private lemma aux_eq_lem_4258 (z : AuxStruct13 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (aux_sym_6395 : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let aux_sym_1603 : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = aux_sym_1603.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = aux_sym_1603.map z.φ := by
    ext c e
    exact aux_sym_12 z ⟨V c e, hV c e⟩
  have h_step_53622 : (aux_sym_1603.map z.φ).det = z.φ aux_sym_1603.det := (RingHom.map_det z.φ aux_sym_1603).symm
  have h_step_30682 : (aux_sym_1603.map z.φ).adjugate = aux_sym_1603.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ aux_sym_1603).symm
  have h_step_39123 : V.det = (aux_sym_1603.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype aux_sym_1603).symm
  have h_step_30221 : V.adjugate = aux_sym_1603.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype aux_sym_1603).symm
  have hd : z.φ aux_sym_1603.det ≠ 0 := by rwa [hW, h_step_53622] at aux_sym_6395
  have aux_sym_6653 : (aux_sym_1603.det : L) ≠ 0 := fun h =>
    hd (by rw [show aux_sym_1603.det = 0 from Subtype.ext h, map_zero])
  have hmem : (aux_sym_1603.det : L)⁻¹ ∈ z.A := hinv _ aux_sym_1603.det.2 (by rwa [aux_sym_12])
  let e : z.A := ⟨(aux_sym_1603.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ aux_sym_1603.det)⁻¹ := by
    have h1 : e * aux_sym_1603.det = 1 := Subtype.ext (by simp [e, aux_sym_6653])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * aux_sym_1603.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, h_step_39123, h_step_30221, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, aux_sym_12, map_mul, he, hW, Matrix.inv_def, h_step_53622, h_step_30682, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def matrixDetLinearMapDef_5 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma eq_of_matrix_det_lem_91 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : matrixDetLinearMapDef_5 W hW b = fun a => W a b := by
  ext a
  simp [matrixDetLinearMapDef_5, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma sum_eq_of_matrix_det_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (matrixDetLinearMapDef_5 W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [matrixDetLinearMapDef_5, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end numberFieldMatrixDetDef_15

theorem aux_lem_22015 : numberFieldMatrixDetDef_15 := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz aux_sym_6395
  classical
  set W : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 F := Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have aux_sym_7047 : ∀ i b,
      aux_sym_317 P (.inr i) b ∈ z.A ∧ z.val (aux_sym_317 P (.inr i) b) = aux_sym_42 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (aux_sym_7047 _ _).2
  have hinv := aux_eq_lem_4258 z hz.inv V (fun b c => (aux_sym_7047 _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨matrixDetLinearMapDef_5 W aux_sym_6395, fun b => eq_of_matrix_det_lem_91 W aux_sym_6395 b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [sum_eq_of_matrix_det_lem_8]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := sum_eq_lem_679 z (fun b => matrixDef_7 P j a b) (fun b => aux_sym_317 P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (aux_sym_7047 i b).1)
    refine ⟨h.1, ?_⟩
    rw [aux_sym_5765, h.2, sum_eq_of_matrix_det_lem_8]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (aux_sym_7047 i b).2

end AuxNs3019.AuxNs6255
