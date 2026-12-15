module
public import Proofs.MatrixLinear.CorollariesMatrixDet32

@[expose] public section

namespace Corollaries

open CongruenceSubgroup Matrix Matrix.GeneralLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

private lemma matrix_linear_exists_lem_86 {G ι : Type*} [Group G] [Finite ι] (Γ : Subgroup G)
    (S : Set G) (α : ι → G) (X X' : G) (hα : ∀ i, α i ∈ S)
    (hcomp : ∀ β ∈ S, ∃ i, ∃ γ ∈ Γ, β = γ * α i)
    (hdisj : ∀ i k, ∀ γ ∈ Γ, α i = γ * α k → i = k)
    (h_mem_hyp_1448 : ∀ β ∈ S, ∃ β' ∈ S, X * β = β' * X')
    (h_mem_hyp_846 : ∀ β ∈ S, ∃ β' ∈ S, X * β' = β * X')
    (hnorm : ∀ β ∈ S, ∀ γ ∈ Γ, γ * β ∈ S → ∃ γ' ∈ Γ, X * γ = γ' * X) :
    ∃ π : ι ≃ ι, ∀ i, ∃ γ ∈ Γ, X * α i = γ * α (π i) * X' := by
  have key : ∀ i, ∃ k, ∃ γ ∈ Γ, X * α i = γ * α k * X' := by
    intro i
    obtain ⟨β, hβ, h_step_hyp_16986⟩ := h_mem_hyp_1448 _ (hα i)
    obtain ⟨k, γ, hγ, rfl⟩ := hcomp β hβ
    exact ⟨k, γ, hγ, h_step_hyp_16986⟩
  choose π γ hγ hπ using key
  have hsurj : Function.Surjective π := by
    intro k
    obtain ⟨β, hβ, h_step_hyp_16986⟩ := h_mem_hyp_846 _ (hα k)
    obtain ⟨i, δ, hδ, rfl⟩ := hcomp β hβ
    obtain ⟨δ', prop_fld_1140, h_le_hyp_10272⟩ := hnorm _ (hα i) δ hδ hβ
    have h1 : α k * X' = δ' * γ i * α (π i) * X' :=
      calc α k * X' = X * (δ * α i) := h_step_hyp_16986.symm
        _ = (X * δ) * α i := (mul_assoc _ _ _).symm
        _ = δ' * (X * α i) := by rw [h_le_hyp_10272, mul_assoc]
        _ = δ' * γ i * α (π i) * X' := by rw [hπ i]; simp only [mul_assoc]
    exact ⟨i, (hdisj k (π i) (δ' * γ i) (Γ.mul_mem prop_fld_1140 (hγ i)) (mul_right_cancel h1)).symm⟩
  exact ⟨Equiv.ofBijective π (Finite.surjective_iff_bijective.mp hsurj),
    fun i => ⟨γ i, hγ i, hπ i⟩⟩

private lemma sum_dvd_lem_20 {ι : Type*} [Fintype ι] (Γ : Subgroup (GL (Fin 2) ℝ))
    (F : ℍ → ℂ) (hF : ∀ γ ∈ Γ, F ∣[(2 : ℤ)] γ = F) (α : ι → GL (Fin 2) ℝ)
    (X X' : GL (Fin 2) ℝ) (π : ι ≃ ι) (hπ : ∀ i, ∃ γ ∈ Γ, X * α i = γ * α (π i) * X') :
    ∑ i, (F ∣[(2 : ℤ)] X) ∣[(2 : ℤ)] α i = (∑ i, F ∣[(2 : ℤ)] α i) ∣[(2 : ℤ)] X' := by
  have h1 : ∀ i, (F ∣[(2 : ℤ)] X) ∣[(2 : ℤ)] α i = (F ∣[(2 : ℤ)] α (π i)) ∣[(2 : ℤ)] X' := by
    intro i
    obtain ⟨γ, hγ, he⟩ := hπ i
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, SlashAction.slash_mul, hF γ hγ]
  simp_rw [h1]
  rw [Equiv.sum_comp π (fun i => (F ∣[(2 : ℤ)] α i) ∣[(2 : ℤ)] X')]
  rw [SlashAction.sum_slash]

private def IsMatrixZmodMatrixDvdPred (h t : ℕ) (e : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 = e ∧ (h : ℤ) ^ 3 * t ∣ A 1 0 ∧ ((A 0 0 : ℤ) : ZMod h) = 1 ∧
    ((A 1 1 : ℤ) : ZMod h) = e

private noncomputable def matrixDef_842 (h : ℕ) (r : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (r : ℝ) / h; 0, 1]

private noncomputable def matrixDetDef_52 (h t : ℕ) (p : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; (p : ℝ) * ((h : ℝ) ^ 2 * t), 1]

private lemma matrix_linear_exists_of_matrix_lem_16 (h t : ℕ) (hh : h ≠ 0) (e r : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : IsMatrixZmodMatrixDvdPred h t e A) :
    ∃ B, IsMatrixZmodMatrixDvdPred h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_842 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * matrixDef_842 h (r * e) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨diff_det_eq_of_matrix_lem_6, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at diff_det_eq_of_matrix_lem_6; change c = (h : ℤ) ^ 3 * t * m at hm
  change ((a : ℤ) : ZMod h) = 1 at ha; change ((d : ℤ) : ZMod h) = e at hd
  obtain ⟨w, hw⟩ : (h : ℤ) ∣ d - e * a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ha, hd]; ring
  obtain rfl : d = e * a + h * w := by linear_combination hw
  subst hm
  refine ⟨!![a + r * (h ^ 2 * t * m), b + r * w - r ^ 2 * e * (h * t * m);
    h ^ 3 * t * m, e * a + h * w - r * e * (h ^ 2 * t * m)], ⟨?_, ⟨m, rfl⟩, ?_, ?_⟩,
    ⟨r * m, ?_⟩, ?_⟩
  · change (a + r * (h ^ 2 * t * m)) * (e * a + h * w - r * e * (h ^ 2 * t * m)) -
      (b + r * w - r ^ 2 * e * (h * t * m)) * (h ^ 3 * t * m) = e
    linear_combination diff_det_eq_of_matrix_lem_6
  · change (((a + r * (h ^ 2 * t * m) : ℤ)) : ZMod h) = 1
    push_cast; simp [ha]
  · change (((e * a + h * w - r * e * (h ^ 2 * t * m) : ℤ)) : ZMod h) = e
    push_cast; simp [ha]
  · change a + r * (h ^ 2 * t * m) - a = _; ring
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixDef_842, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private lemma matrix_linear_exists_of_matrix_zmod_lem_12 (h t : ℕ) (e e' p : ℤ) (hee : ((e * e' : ℤ) : ZMod h) = 1)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsMatrixZmodMatrixDvdPred h t e A) :
    ∃ B, IsMatrixZmodMatrixDvdPred h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDetDef_52 h t p * A.map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * matrixDetDef_52 h t (p * e') := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨diff_det_eq_of_matrix_lem_6, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at diff_det_eq_of_matrix_lem_6; change c = (h : ℤ) ^ 3 * t * m at hm
  change ((a : ℤ) : ZMod h) = 1 at ha; change ((d : ℤ) : ZMod h) = e at hd
  obtain ⟨z, hz⟩ : (h : ℤ) ∣ a - e' * d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; push_cast at hee; rw [ha, hd]
    linear_combination -hee
  subst hm
  refine ⟨!![a - p * e' * (h ^ 2 * t) * b, b;
      h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b,
      d + p * (h ^ 2 * t) * b], ⟨?_, ⟨m + p * z - p ^ 2 * e' * h * t * b, ?_⟩, ?_, ?_⟩,
    ⟨-(p * e' * b), ?_⟩, ?_⟩
  · change (a - p * e' * (h ^ 2 * t) * b) * (d + p * (h ^ 2 * t) * b) -
      b * (h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b) = e
    linear_combination diff_det_eq_of_matrix_lem_6
  · change h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b = _
    linear_combination (p * h ^ 2 * t) * hz
  · change ((a - p * e' * (h ^ 2 * t) * b : ℤ) : ZMod h) = 1
    push_cast; simp [ha]
  · change ((d + p * (h ^ 2 * t) * b : ℤ) : ZMod h) = e
    push_cast; simp [hd]
  · change a - p * e' * (h ^ 2 * t) * b - a = _; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixDetDef_52, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma matrix_linear_exists_of_matrix_zmod_lem (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsMatrixZmodMatrixDvdPred h t e A) :
    ∃ B, IsMatrixZmodMatrixDvdPred h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_842 h r * matrixDetDef_52 h t p * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (matrixDef_842 h (r * e) * matrixDetDef_52 h t (p * e')) := by
  obtain ⟨B₁, hB₁, h_step_hyp_47182, h_step_hyp_60860⟩ := matrix_linear_exists_of_matrix_zmod_lem_12 h t e e' p hee A hA
  obtain ⟨B₂, hB₂, h_step_hyp_24640, h_step_hyp_5172⟩ := matrix_linear_exists_of_matrix_lem_16 h t hh e r B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_step_hyp_24640 h_step_hyp_47182; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_step_hyp_60860, ← mul_assoc, h_step_hyp_5172, mul_assoc]

private lemma matrix_linear_exists_of_matrix_zmod_lem_8 (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsMatrixZmodMatrixDvdPred h t e A) :
    ∃ B, IsMatrixZmodMatrixDvdPred h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDetDef_52 h t p * matrixDef_842 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (matrixDetDef_52 h t (p * e') * matrixDef_842 h (r * e)) := by
  obtain ⟨B₁, hB₁, h_step_hyp_47182, h_step_hyp_60860⟩ := matrix_linear_exists_of_matrix_lem_16 h t hh e r A hA
  obtain ⟨B₂, hB₂, h_step_hyp_24640, h_step_hyp_5172⟩ := matrix_linear_exists_of_matrix_zmod_lem_12 h t e e' p hee B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_step_hyp_24640 h_step_hyp_47182; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_step_hyp_60860, ← mul_assoc, h_step_hyp_5172, mul_assoc]

private lemma matrix_linear_eq_lem_7140 (h t : ℕ) (hh : h ≠ 0) (r p : ℤ) :
    matrixDef_842 h r * matrixDetDef_52 h t p * (matrixDetDef_52 h t (-p) * matrixDef_842 h (-r)) =
      1 ∧ matrixDetDef_52 h t (-p) * matrixDef_842 h (-r) *
        (matrixDef_842 h r * matrixDetDef_52 h t p) = 1 := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp [matrixDef_842, matrixDetDef_52, Matrix.mul_apply,
      Fin.sum_univ_two]; try field_simp; try ring)

private lemma matrix_zmod_iff_lem_14 (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma matrix_eq_lem_1766 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; ext i j; simp

private lemma matrix_linear_eq_of_matrix_lem_536 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map (↑) * B.map (↑) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_eq_lem_422 (h j : ℕ) :
    ((upperRightHom ((h : ℝ)⁻¹) ^ j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_842 h j := by
  rw [← AddChar.map_nsmul_eq_pow, upperRightHom_apply]
  ext i k; fin_cases i <;> fin_cases k <;> simp [matrixDef_842, div_eq_mul_inv]

private lemma matrix_eq_lem_2150 (h t k : ℕ) :
    (((matrixDetDef_74 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = matrixDetDef_52 h t k := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDetDef_52]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih, show ((matrixDetDef_74 (h ^ 2 * t) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = _ from matrix_eq_lem_1766 _]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [matrixDetDef_52, matrixDetDef_74, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private def matrixMatrixAbsDef (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![l * g 0 0, g 0 1; l * g 1 0, g 1 1]
  | some x => !![1, h * x; 0, l]

private noncomputable def matrixAbsDef_8 (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → GL (Fin 2) ℝ
  | none => (g : GL (Fin 2) ℝ) * matrixDetDef_32 l 0 1
  | some x => matrixDetDef_32 1 ((h * x : ℕ) : ℝ) l

private lemma matrix_eq_lem_1238 (h l : ℕ) (hl : l ≠ 0) (g : SL(2, ℤ)) (o : Option (Fin l)) :
    ((matrixAbsDef_8 h l g o : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (matrixMatrixAbsDef h l g o).map ((↑) : ℤ → ℝ) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  cases o with
  | none =>
    rw [matrixAbsDef_8, Units.val_mul,
      show ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _ from matrix_eq_lem_1766 g]
    simp only [matrixMatrixAbsDef, matrixDetDef_32,
      show ¬ (l : ℝ) * 1 = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | some x =>
    simp only [matrixAbsDef_8, matrixMatrixAbsDef, matrixDetDef_32,
      show ¬ (1 : ℝ) * l = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkOfDetNeZero]

private def IsMatrixAbsExistsPred (h t l : ℕ) : Set (GL (Fin 2) ℝ) :=
  {β | ∃ A : Matrix (Fin 2) (Fin 2) ℤ, IsMatrixZmodMatrixDvdPred h t l A ∧ (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) ∧
    (β : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ)}

private noncomputable def matrixDetMatrixDef_2 (A : Matrix (Fin 2) (Fin 2) ℤ) : GL (Fin 2) ℝ :=
  if hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 then 1 else
    mkOfDetNeZero (A.map ((↑) : ℤ → ℝ)) (by
      rw [Matrix.det_fin_two]; simp only [Fin.isValue, map_apply, ne_eq]; exact_mod_cast hA)

private lemma matrix_eq_lem_616 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) :
    ((matrixDetMatrixDef_2 A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ) := by
  simp only [matrixDetMatrixDef_2, hA, ↓reduceDIte]; rfl

private lemma matrix_linear_mem_of_prime_zmod_lem_2 (h t l l' : ℕ) (hl : l.Prime) (hll' : ((l * l' : ℕ) : ZMod h) = 1)
    (g : SL(2, ℤ)) (hg : g ∈ Gamma0 (h ^ 3 * t)) (hgl : ((g 0 0 : ℤ) : ZMod h) = l')
    (o : Option (Fin l)) (ho : o = none → ¬ l ∣ h ^ 3 * t) : matrixAbsDef_8 h l g o ∈ IsMatrixAbsExistsPred h t l := by
  refine ⟨matrixMatrixAbsDef h l g o, ?_, ?_, matrix_eq_lem_1238 h l hl.ne_zero g o⟩
  · cases o with
    | none =>
      have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
      have hc : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (matrix_zmod_iff_lem_14 _ g).1 hg
      have hc' : ((g 1 0 : ℤ) : ZMod h) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hc
      have h1 : ((l' : ℕ) : ZMod h) * ((g 1 1 : ℤ) : ZMod h) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod h) diff_det_eq_of_matrix_lem_6
        push_cast at this; rw [hc', mul_zero, sub_zero, hgl] at this; exact this
      push_cast at hll'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change l * g 0 0 * g 1 1 - g 0 1 * (l * g 1 0) = l; linear_combination (l : ℤ) * diff_det_eq_of_matrix_lem_6
      · change _ ∣ (l : ℤ) * g 1 0; exact dvd_mul_of_dvd_right hc _
      · change (((l : ℤ) * g 0 0 : ℤ) : ZMod h) = 1; push_cast; rw [hgl]; exact hll'
      · change ((g 1 1 : ℤ) : ZMod h) = ((l : ℤ) : ZMod h)
        push_cast
        linear_combination (-((g 1 1 : ℤ) : ZMod h)) * hll' + (l : ZMod h) * h1
    | some x =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 1 * (l : ℤ) - h * x * 0 = l; ring
      · change _ ∣ (0 : ℤ); exact dvd_zero _
      · change ((1 : ℤ) : ZMod h) = 1; simp
      · rfl
  · intro h_log_le_hyp_124
    cases o with
    | none => exact absurd h_log_le_hyp_124 (ho rfl)
    | some x =>
      change ¬ (l : ℤ) ∣ 1
      exact_mod_cast hl.not_dvd_one

private lemma matrix_exists_of_prime_lem (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (hg : g ∈ Gamma0 (h ^ 3 * t)) (β : GL (Fin 2) ℝ) (hβ : β ∈ IsMatrixAbsExistsPred h t l) :
    ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ),
        β = γ * matrixAbsDef_8 h l g o := by
  obtain ⟨A, hA, hA', h_le_hyp_6160⟩ := hβ
  have hg' : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (matrix_zmod_iff_lem_14 _ g).1 hg
  suffices H : ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 ∧
        (h : ℤ) ^ 3 * t ∣ G 1 0 ∧ A = G * matrixMatrixAbsDef h l g o by
    obtain ⟨o, ho, G, hG, h_cont_hyp_150, h_subset_hyp_140⟩ := H
    have h_det_le_hyp_4 : (G : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hG
    refine ⟨o, ho, Matrix.SpecialLinearGroup.mapGL ℝ (⟨G, h_det_le_hyp_4⟩ : SL(2, ℤ)),
      Subgroup.mem_map.2 ⟨(⟨G, h_det_le_hyp_4⟩ : SL(2, ℤ)),
        (matrix_zmod_iff_lem_14 _ _).2 (by push_cast; exact h_cont_hyp_150), rfl⟩,
      ?_⟩
    apply Units.ext
    rw [Units.val_mul, h_le_hyp_6160, matrix_eq_lem_1238 h l hl.ne_zero g o, h_subset_hyp_140, matrix_linear_eq_of_matrix_lem_536]
    congr 1
  have := Fact.mk hl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨diff_det_eq_of_matrix_lem_6, hc, -, -⟩ := hA
  change a * d - b * c = l at diff_det_eq_of_matrix_lem_6
  change (h : ℤ) ^ 3 * t ∣ c at hc
  change l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ a at hA'
  have h_ne_zero_hyp_608 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  by_cases hac : (l : ℤ) ∣ a ∧ (l : ℤ) ∣ c
  · obtain ⟨⟨a₁, rfl⟩, ⟨c₁, rfl⟩⟩ := hac
    have h_log_le_hyp_124 : ¬ l ∣ h ^ 3 * t := fun h_log_le_hyp_124 => hA' h_log_le_hyp_124 (dvd_mul_right _ _)
    have hc₁ : (h : ℤ) ^ 3 * t ∣ c₁ := by
      have hcop : IsCoprime ((h : ℤ) ^ 3 * t) (l : ℤ) := by
        rw [show ((h : ℤ) ^ 3 * t) = ((h ^ 3 * t : ℕ) : ℤ) by push_cast; ring,
          Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 h_log_le_hyp_124)
      exact hcop.dvd_of_dvd_mul_left hc
    have h_le_hyp_12580 : a₁ * d - b * c₁ = 1 := by
      apply mul_left_cancel₀ h_ne_zero_hyp_608; linear_combination diff_det_eq_of_matrix_lem_6
    have hg1 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
    refine ⟨none, fun _ => h_log_le_hyp_124, !![a₁ * g 1 1 - b * g 1 0, -(a₁ * g 0 1) + b * g 0 0;
      c₁ * g 1 1 - d * g 1 0, -(c₁ * g 0 1) + d * g 0 0], ?_, ?_, ?_⟩
    · change (a₁ * g 1 1 - b * g 1 0) * (-(c₁ * g 0 1) + d * g 0 0) -
        (-(a₁ * g 0 1) + b * g 0 0) * (c₁ * g 1 1 - d * g 1 0) = 1
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * h_le_hyp_12580 + hg1
    · change _ ∣ c₁ * g 1 1 - d * g 1 0
      exact dvd_sub (dvd_mul_of_dvd_left hc₁ _) (dvd_mul_of_dvd_right hg' _)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixMatrixAbsDef, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-((l : ℤ) * a₁)) * hg1
      · linear_combination (-b) * hg1
      · linear_combination (-((l : ℤ) * c₁)) * hg1
      · linear_combination (-d) * hg1
  · have infPlaceFinPlaceDiscrDef : (h : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hlh
    have h_zmod_eq_zero_hyp : (a : ZMod l) * d - b * c = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod l) diff_det_eq_of_matrix_lem_6
      push_cast at this; rw [this]; exact ZMod.natCast_self l
    obtain ⟨z, hxb, hxd⟩ : ∃ z : ZMod l, (b : ZMod l) = h * z * a ∧ (d : ZMod l) = h * z * c := by
      by_cases ha : (a : ZMod l) = 0
      · have hc0 : (c : ZMod l) ≠ 0 := by
          intro hc0; apply hac
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd c l).1 hc0⟩
        refine ⟨d / (h * c), ?_, ?_⟩
        · rw [ha, mul_zero]; rw [ha, zero_mul, zero_sub, neg_eq_zero] at h_zmod_eq_zero_hyp
          exact (mul_eq_zero.1 h_zmod_eq_zero_hyp).resolve_right hc0
        · field_simp
      · refine ⟨b / (h * a), ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination h_zmod_eq_zero_hyp
    have hxl := ZMod.val_lt z
    obtain ⟨b₁, hb₁⟩ : (l : ℤ) ∣ b - h * (z.val : ℤ) * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxb]; ring
    obtain ⟨d₁, hd₁⟩ : (l : ℤ) ∣ d - h * (z.val : ℤ) * c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxd]; ring
    generalize z.val = x at hxl hb₁ hd₁
    refine ⟨some ⟨x, hxl⟩, by simp, !![a, b₁; c, d₁], ?_, hc, ?_⟩
    · change a * d₁ - b₁ * c = 1
      apply mul_left_cancel₀ h_ne_zero_hyp_608
      linear_combination diff_det_eq_of_matrix_lem_6 - a * hd₁ + c * hb₁
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixMatrixAbsDef, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hb₁
      · linear_combination hd₁

private lemma matrix_linear_eq_of_matrix_prime_lem_6 (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (o o' : Option (Fin l)) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (h_step_hyp_41958 : matrixAbsDef_8 h l g o = γ * matrixAbsDef_8 h l g o') : o = o' := by
  obtain ⟨G', -, rfl⟩ := Subgroup.mem_map.1 hγ
  set G : Matrix (Fin 2) (Fin 2) ℤ := G'.1 with h_step_hyp_17858
  have hG : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G'.det_coe
  have he : matrixMatrixAbsDef h l g o = G * matrixMatrixAbsDef h l g o' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    have := congrArg (fun β : GL (Fin 2) ℝ => (β : Matrix (Fin 2) (Fin 2) ℝ)) h_step_hyp_41958
    simp only [Units.val_mul, matrix_eq_lem_1238 h l hl.ne_zero, matrix_eq_lem_1766] at this
    dsimp only
    rw [this, matrix_linear_eq_of_matrix_lem_536]
  clear_value G
  have matrix_linear_eq_lem_8896 := congrFun (congrFun he 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun he 0) 1
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun he 1) 0
  have val_fld_1682 : ¬ (l : ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y =>
      simp only [matrixMatrixAbsDef, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828
      exact absurd ⟨g 0 0 * G 1 1 - G 0 1 * g 1 0,
        by linear_combination -hG - G 1 1 * matrix_linear_eq_lem_8896 + G 0 1 * artin_galois_ne_zero_lem_828⟩ val_fld_1682
  | some x =>
    cases o' with
    | none =>
      simp only [matrixMatrixAbsDef, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, cons_val_one] at matrix_linear_eq_lem_8896
      exact absurd ⟨G 0 0 * g 0 0 + G 0 1 * g 1 0, by linear_combination matrix_linear_eq_lem_8896⟩ val_fld_1682
    | some y =>
      simp only [matrixMatrixAbsDef, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at matrix_linear_eq_lem_8896 h_eq_hyp_6922
      have hdvd : (l : ℤ) ∣ (h : ℤ) * ((x : ℤ) - y) :=
        ⟨G 0 1, by linear_combination h_eq_hyp_6922 - (h * y : ℤ) * matrix_linear_eq_lem_8896⟩
      have hp := Nat.prime_iff_prime_int.mp hl
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact absurd (Int.natCast_dvd_natCast.mp h1) hlh
      · have := x.isLt; have := y.isLt
        have h2 : ((x : ℤ) - y) = 0 :=
          Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
        congr 1
        exact Fin.ext (by omega)

private lemma matrix_linear_exists_of_matrix_prime_lem (h t l : ℕ) (hh : h ≠ 0) (hl : l.Prime) (hlh : ¬ l ∣ h) (e' r p : ℤ)
    (hee : (((l : ℤ) * e' : ℤ) : ZMod h) = 1) (X X' : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_842 h r * matrixDetDef_52 h t p)
    (hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_842 h (r * l) * matrixDetDef_52 h t (p * e')) :
    (∀ β ∈ IsMatrixAbsExistsPred h t l, ∃ β' ∈ IsMatrixAbsExistsPred h t l, X * β = β' * X') ∧
      ∀ β ∈ IsMatrixAbsExistsPred h t l, ∃ β' ∈ IsMatrixAbsExistsPred h t l, X * β' = β * X' := by
  have mk : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) →
      IsMatrixZmodMatrixDvdPred h t l B → (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 →
        matrixDetMatrixDef_2 B ∈ IsMatrixAbsExistsPred h t l ∧ ((matrixDetMatrixDef_2 B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          B.map ((↑) : ℤ → ℝ) := by
    intro A B hA' hB hBA
    have hB0 : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by rw [hB.1]; exact_mod_cast hl.ne_zero
    refine ⟨⟨B, hB, fun h_log_le_hyp_124 hdvd => hA' h_log_le_hyp_124 ?_, matrix_eq_lem_616 B hB0⟩, matrix_eq_lem_616 B hB0⟩
    have hlt : (l : ℤ) ∣ t := by
      exact_mod_cast ((Nat.Prime.dvd_mul hl).1 h_log_le_hyp_124).resolve_left
        (fun h3 => hlh (hl.dvd_of_dvd_pow h3))
    simpa using dvd_sub hdvd ((dvd_mul_of_dvd_right hlt _).trans hBA)
  refine ⟨fun β ⟨A, hA, hA', h_le_hyp_6160⟩ => ?_, fun β ⟨A, hA, hA', h_le_hyp_6160⟩ => ?_⟩
  · obtain ⟨B, hB, hBA, hBe⟩ := matrix_linear_exists_of_matrix_zmod_lem h t hh l e' r p hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨matrixDetMatrixDef_2 B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, h_le_hyp_6160, hX', hcoe, hBe]
  · obtain ⟨B, hB, hBA, hBe⟩ := matrix_linear_exists_of_matrix_zmod_lem_8 h t hh l e' (-r) (-p) hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨matrixDetMatrixDef_2 B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, h_le_hyp_6160, hX', hcoe]
    rw [neg_mul, neg_mul] at hBe
    have e := congrArg (fun N => matrixDef_842 h r * matrixDetDef_52 h t p * N *
      (matrixDef_842 h (r * l) * matrixDetDef_52 h t (p * e'))) hBe
    have c1 := (matrix_linear_eq_lem_7140 h t hh r p).1
    have c2 := (matrix_linear_eq_lem_7140 h t hh (r * l) (p * e')).2
    simp only [mul_assoc] at e c1 c2
    have h_eq_hyp_2988 : ∀ N, matrixDef_842 h r * (matrixDetDef_52 h t p * (matrixDetDef_52 h t (-p) *
        (matrixDef_842 h (-r) * N))) = N := fun N => by
      simp only [← mul_assoc] at c1 ⊢; rw [c1, one_mul]
    rw [h_eq_hyp_2988, c2, mul_one] at e
    simpa only [mul_assoc] using e.symm

private lemma matrix_exists_lem_246 (h t l : ℕ) (hh : h ≠ 0) (r p : ℤ) (X : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_842 h r * matrixDetDef_52 h t p)
    (β : GL (Fin 2) ℝ) (hβ : β ∈ IsMatrixAbsExistsPred h t l) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (h_step_hyp_3288 : γ * β ∈ IsMatrixAbsExistsPred h t l) :
    ∃ γ' ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ), X * γ = γ' * X := by
  obtain ⟨A, hA, -, h_le_hyp_6160⟩ := hβ
  obtain ⟨A', hA', -, h_step_hyp_1170⟩ := h_step_hyp_3288
  obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
  have h_cont_hyp_150 : (h : ℤ) ^ 3 * t ∣ G 1 0 := by simpa using (matrix_zmod_iff_lem_14 _ G).1 hG
  have h_mem_hyp_440 : (G : Matrix (Fin 2) (Fin 2) ℤ) * A = A' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    dsimp only
    rw [matrix_linear_eq_of_matrix_lem_536, ← h_le_hyp_6160, ← h_step_hyp_1170, Units.val_mul, matrix_eq_lem_1766]
  have h_det_eq_hyp_22 : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G.det_coe
  have h_step_hyp_6374 : ∀ z : ℤ, (h : ℤ) ^ 3 * t ∣ z → ((z : ℤ) : ZMod h) = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hz)
  have h_le_hyp_13034 := h_step_hyp_6374 _ h_cont_hyp_150
  have h_ne_zero_hyp_138 := h_step_hyp_6374 _ hA.2.1
  have h_step_hyp_49946 : ((G 0 0 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => ((M 0 0 : ℤ) : ZMod h)) h_mem_hyp_440
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    push_cast at e
    rw [hA.2.2.1, h_ne_zero_hyp_138, hA'.2.2.1] at e
    simpa using e
  have h_step_hyp_13094 : ((G 1 1 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (Int.cast : ℤ → ZMod h) h_det_eq_hyp_22
    push_cast at e
    rw [h_step_hyp_49946, h_le_hyp_13034] at e
    simpa using e
  have h_eq_hyp_7670 : IsMatrixZmodMatrixDvdPred h t 1 G := ⟨h_det_eq_hyp_22, h_cont_hyp_150, h_step_hyp_49946, by push_cast; exact h_step_hyp_13094⟩
  obtain ⟨B, hB, -, hBe⟩ := matrix_linear_exists_of_matrix_zmod_lem h t hh 1 1 r p (by simp) G h_eq_hyp_7670
  rw [mul_one, mul_one] at hBe
  have h_det_le_hyp_12 : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hB.1
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ (⟨B, h_det_le_hyp_12⟩ : SL(2, ℤ)),
    Subgroup.mem_map.2 ⟨(⟨B, h_det_le_hyp_12⟩ : SL(2, ℤ)),
      (matrix_zmod_iff_lem_14 _ _).2 (by push_cast; exact hB.2.1), rfl⟩,
    ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hX]
  exact hBe

private lemma zmod_exists_of_coprime_lem (M h l' : ℕ) (hM : 1 ≤ M) (h_le_hyp_3720 : h ∣ M) (hcop : l'.Coprime h) :
    ∃ g ∈ Gamma0 M, ((g 0 0 : ℤ) : ZMod h) = l' := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective h_le_hyp_3720 (ZMod.unitOfCoprime l' hcop)
  have matrix_det_le_of_cont_lem : (M : ℤ) ∣ ((x : ZMod M).val : ℤ) * (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨b, hb⟩ := matrix_det_le_of_cont_lem
  refine ⟨(⟨!![((x : ZMod M).val : ℤ), b; (M : ℤ), (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ)],
    ?_⟩ : SL(2, ℤ)), (matrix_zmod_iff_lem_14 _ _).2 (dvd_refl _), ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hb
  · change ((((x : ZMod M).val : ℤ)) : ZMod h) = l'
    have h1 : ((ZMod.unitsMap h_le_hyp_3720 x : (ZMod h)ˣ) : ZMod h) = (l' : ZMod h) := by
      rw [hx, ZMod.coe_unitOfCoprime]
    rw [ZMod.unitsMap_def, Units.coe_map] at h1
    change ZMod.cast (x : ZMod M) = (l' : ZMod h) at h1
    rw [ZMod.cast_eq_val] at h1
    exact_mod_cast h1

theorem matrix_linear_eq_lem_4326 : IsPrimeExistsPred12 := by
  intro M h l l' hM h3 hl hlh hll'
  obtain ⟨t, rfl⟩ := h3
  have hh : h ≠ 0 := by rintro rfl; simp at hM
  have h_step_hyp_33772 : h ^ 3 * t / h = h ^ 2 * t := by
    rw [show h ^ 3 * t = h * (h ^ 2 * t) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [h_step_hyp_33772]
  have h_zmod_eq_hyp_26 : ((l * l' : ℕ) : ZMod h) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hll']; simp
  have hcop : l'.Coprime h := by
    rw [← ZMod.isUnit_iff_coprime]
    push_cast at h_zmod_eq_hyp_26
    exact ⟨⟨_, _, by rw [mul_comm]; exact h_zmod_eq_hyp_26, h_zmod_eq_hyp_26⟩, rfl⟩
  obtain ⟨g, hg, hgl⟩ := zmod_exists_of_coprime_lem (h ^ 3 * t) h l' hM
    (dvd_mul_of_dvd_left (dvd_pow_self h (by norm_num)) t) hcop
  refine ⟨g, hg, fun F hF j k => ?_⟩
  set Γ : Subgroup (GL (Fin 2) ℝ) :=
    (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ) with hΓ
  have h_mem_hyp_4018 : ∀ γ ∈ Γ, F ∣[(2 : ℤ)] γ = F := by
    intro γ hγ
    obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
    have := hF G hG
    rwa [ModularForm.SL_slash] at this
  have hee : (((l : ℤ) * (l' : ℤ) : ℤ) : ZMod h) = 1 := by push_cast; exact_mod_cast h_zmod_eq_hyp_26
  set X : GL (Fin 2) ℝ :=
    upperRightHom ((h : ℝ)⁻¹) ^ j * (matrixDetDef_74 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k with h_step_hyp_53260
  set X' : GL (Fin 2) ℝ := upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
    (matrixDetDef_74 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ (k * l') with h_step_hyp_40104
  have hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_842 h j * matrixDetDef_52 h t k := by
    rw [h_step_hyp_53260, Units.val_mul, matrix_eq_lem_422, matrix_eq_lem_2150]
  have hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_842 h ((j : ℤ) * l) * matrixDetDef_52 h t ((k : ℤ) * l') := by
    rw [h_step_hyp_40104, Units.val_mul, matrix_eq_lem_422, matrix_eq_lem_2150]
    simp only [Nat.cast_mul]
  obtain ⟨h_mem_hyp_1448, h_mem_hyp_846⟩ := matrix_linear_exists_of_matrix_prime_lem h t l hh hl hlh l' j k hee X X' hX hX'
  have hnorm := matrix_exists_lem_246 h t l hh j k X hX
  by_cases h_log_le_hyp_124 : l ∣ h ^ 3 * t
  · obtain ⟨π, hπ⟩ := matrix_linear_exists_lem_86 Γ (IsMatrixAbsExistsPred h t l)
      (fun x : Fin l => matrixAbsDef_8 h l g (some x)) X X'
      (fun x => matrix_linear_mem_of_prime_zmod_lem_2 h t l l' hl h_zmod_eq_hyp_26 g hg hgl (some x) (by simp))
      (fun β hβ => by
        obtain ⟨o, ho, γ, hγ, he⟩ := matrix_exists_of_prime_lem h t l hl hlh g hg β hβ
        cases o with
        | none => exact absurd h_log_le_hyp_124 (ho rfl)
        | some x => exact ⟨x, γ, hγ, he⟩)
      (fun x y γ hγ he => Option.some_injective _ (matrix_linear_eq_of_matrix_prime_lem_6 h t l hl hlh g _ _ γ hγ he))
      h_mem_hyp_1448 h_mem_hyp_846 hnorm
    have key := sum_dvd_lem_20 Γ F h_mem_hyp_4018 _ X X' π hπ
    simp only [sumDef_366, h_log_le_hyp_124, ↓reduceIte, add_zero, Finset.sum_range]
    exact key
  · obtain ⟨π, hπ⟩ := matrix_linear_exists_lem_86 Γ (IsMatrixAbsExistsPred h t l) (matrixAbsDef_8 h l g) X X'
      (fun o => matrix_linear_mem_of_prime_zmod_lem_2 h t l l' hl h_zmod_eq_hyp_26 g hg hgl o (fun _ => h_log_le_hyp_124))
      (fun β hβ => by
        obtain ⟨o, -, γ, hγ, he⟩ := matrix_exists_of_prime_lem h t l hl hlh g hg β hβ
        exact ⟨o, γ, hγ, he⟩)
      (fun o o' γ hγ he => matrix_linear_eq_of_matrix_prime_lem_6 h t l hl hlh g o o' γ hγ he)
      h_mem_hyp_1448 h_mem_hyp_846 hnorm
    have key := sum_dvd_lem_20 Γ F h_mem_hyp_4018 _ X X' π hπ
    rw [Fintype.sum_option, Fintype.sum_option] at key
    simp only [sumDef_366, h_log_le_hyp_124, ↓reduceIte, Finset.sum_range]
    rw [add_comm, add_comm (∑ x : Fin l, _)]
    exact key

end Corollaries
