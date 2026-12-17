module
public import Proofs.Matrix.MatrixZmodPrime29

@[expose] public section

namespace AuxNs3019

open CongruenceSubgroup Matrix Matrix.GeneralLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

private lemma eq_of_subgroup_lem_3 {G ι : Type*} [Group G] [Finite ι] (Γ : Subgroup G)
    (S : Set G) (α : ι → G) (X X' : G) (hα : ∀ i, α i ∈ S)
    (hcomp : ∀ β ∈ S, ∃ i, ∃ γ ∈ Γ, β = γ * α i)
    (hdisj : ∀ i k, ∀ γ ∈ Γ, α i = γ * α k → i = k)
    (h_step_17912 : ∀ β ∈ S, ∃ β' ∈ S, X * β = β' * X')
    (h_step_10368 : ∀ β ∈ S, ∃ β' ∈ S, X * β' = β * X')
    (hnorm : ∀ β ∈ S, ∀ γ ∈ Γ, γ * β ∈ S → ∃ γ' ∈ Γ, X * γ = γ' * X) :
    ∃ π : ι ≃ ι, ∀ i, ∃ γ ∈ Γ, X * α i = γ * α (π i) * X' := by
  have key : ∀ i, ∃ k, ∃ γ ∈ Γ, X * α i = γ * α k * X' := by
    intro i
    obtain ⟨β, hβ, h_step_14973⟩ := h_step_17912 _ (hα i)
    obtain ⟨k, γ, hγ, rfl⟩ := hcomp β hβ
    exact ⟨k, γ, hγ, h_step_14973⟩
  choose π γ hγ hπ using key
  have hsurj : Function.Surjective π := by
    intro k
    obtain ⟨β, hβ, h_step_14973⟩ := h_step_10368 _ (hα k)
    obtain ⟨i, δ, hδ, rfl⟩ := hcomp β hβ
    obtain ⟨δ', aux_sym_5513, h_step_36622⟩ := hnorm _ (hα i) δ hδ hβ
    have h1 : α k * X' = δ' * γ i * α (π i) * X' :=
      calc α k * X' = X * (δ * α i) := h_step_14973.symm
        _ = (X * δ) * α i := (mul_assoc _ _ _).symm
        _ = δ' * (X * α i) := by rw [h_step_36622, mul_assoc]
        _ = δ' * γ i * α (π i) * X' := by rw [hπ i]; simp only [mul_assoc]
    exact ⟨i, (hdisj k (π i) (δ' * γ i) (Γ.mul_mem aux_sym_5513 (hγ i)) (mul_right_cancel h1)).symm⟩
  exact ⟨Equiv.ofBijective π (Finite.surjective_iff_bijective.mp hsurj),
    fun i => ⟨γ i, hγ i, hπ i⟩⟩

private lemma sum_eq_of_subgroup_complex_lem_3 {ι : Type*} [Fintype ι] (Γ : Subgroup (GL (Fin 2) ℝ))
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

private def matrixZmodDef_35 (h t : ℕ) (e : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 = e ∧ (h : ℤ) ^ 3 * t ∣ A 1 0 ∧ ((A 0 0 : ℤ) : ZMod h) = 1 ∧
    ((A 1 1 : ℤ) : ZMod h) = e

private noncomputable def matrixDef_323 (h : ℕ) (r : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (r : ℝ) / h; 0, 1]

private noncomputable def matrixDef_228 (h t : ℕ) (p : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; (p : ℝ) * ((h : ℝ) ^ 2 * t), 1]

private lemma exists_of_matrix_lem_4 (h t : ℕ) (hh : h ≠ 0) (e r : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : matrixZmodDef_35 h t e A) :
    ∃ B, matrixZmodDef_35 h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_323 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * matrixDef_323 h (r * e) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨aux_sym_6395, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at aux_sym_6395; change c = (h : ℤ) ^ 3 * t * m at hm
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
    linear_combination aux_sym_6395
  · change (((a + r * (h ^ 2 * t * m) : ℤ)) : ZMod h) = 1
    push_cast; simp [ha]
  · change (((e * a + h * w - r * e * (h ^ 2 * t * m) : ℤ)) : ZMod h) = e
    push_cast; simp [ha]
  · change a + r * (h ^ 2 * t * m) - a = _; ring
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixDef_323, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private lemma eq_of_matrix_zmod_lem_73 (h t : ℕ) (e e' p : ℤ) (hee : ((e * e' : ℤ) : ZMod h) = 1)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrixZmodDef_35 h t e A) :
    ∃ B, matrixZmodDef_35 h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_228 h t p * A.map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * matrixDef_228 h t (p * e') := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨aux_sym_6395, ⟨m, hm⟩, ha, hd⟩ := hA
  change a * d - b * c = e at aux_sym_6395; change c = (h : ℤ) ^ 3 * t * m at hm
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
    linear_combination aux_sym_6395
  · change h ^ 3 * t * m + p * (h ^ 2 * t) * (a - e' * d) - p ^ 2 * e' * (h ^ 2 * t) ^ 2 * b = _
    linear_combination (p * h ^ 2 * t) * hz
  · change ((a - p * e' * (h ^ 2 * t) * b : ℤ) : ZMod h) = 1
    push_cast; simp [ha]
  · change ((d + p * (h ^ 2 * t) * b : ℤ) : ZMod h) = e
    push_cast; simp [hd]
  · change a - p * e' * (h ^ 2 * t) * b - a = _; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixDef_228, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma exists_of_matrix_zmod_lem (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrixZmodDef_35 h t e A) :
    ∃ B, matrixZmodDef_35 h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_323 h r * matrixDef_228 h t p * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (matrixDef_323 h (r * e) * matrixDef_228 h t (p * e')) := by
  obtain ⟨B₁, hB₁, h_step_41704, h_step_53850⟩ := eq_of_matrix_zmod_lem_73 h t e e' p hee A hA
  obtain ⟨B₂, hB₂, h_step_21807, h_step_4554⟩ := exists_of_matrix_lem_4 h t hh e r B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_step_21807 h_step_41704; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_step_53850, ← mul_assoc, h_step_4554, mul_assoc]

private lemma exists_of_matrix_zmod_lem_5 (h t : ℕ) (hh : h ≠ 0) (e e' r p : ℤ)
    (hee : ((e * e' : ℤ) : ZMod h) = 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : matrixZmodDef_35 h t e A) :
    ∃ B, matrixZmodDef_35 h t e B ∧ (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 ∧
      matrixDef_228 h t p * matrixDef_323 h r * A.map ((↑) : ℤ → ℝ) =
        B.map ((↑) : ℤ → ℝ) * (matrixDef_228 h t (p * e') * matrixDef_323 h (r * e)) := by
  obtain ⟨B₁, hB₁, h_step_41704, h_step_53850⟩ := exists_of_matrix_lem_4 h t hh e r A hA
  obtain ⟨B₂, hB₂, h_step_21807, h_step_4554⟩ := eq_of_matrix_zmod_lem_73 h t e e' p hee B₁ hB₁
  refine ⟨B₂, hB₂, by have := dvd_add h_step_21807 h_step_41704; rwa [sub_add_sub_cancel] at this, ?_⟩
  rw [mul_assoc, h_step_53850, ← mul_assoc, h_step_4554, mul_assoc]

private lemma aux_eq_lem_8309 (h t : ℕ) (hh : h ≠ 0) (r p : ℤ) :
    matrixDef_323 h r * matrixDef_228 h t p * (matrixDef_228 h t (-p) * matrixDef_323 h (-r)) =
      1 ∧ matrixDef_228 h t (-p) * matrixDef_323 h (-r) *
        (matrixDef_323 h r * matrixDef_228 h t p) = 1 := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp [matrixDef_323, matrixDef_228, Matrix.mul_apply,
      Fin.sum_univ_two]; try field_simp; try ring)

private lemma aux_iff_lem_752 (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma matrix_lem_84 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; ext i j; simp

private lemma aux_eq_lem_6163 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map (↑) * B.map (↑) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_lem_19 (h j : ℕ) :
    ((upperRightHom ((h : ℝ)⁻¹) ^ j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_323 h j := by
  rw [← AddChar.map_nsmul_eq_pow, upperRightHom_apply]
  ext i k; fin_cases i <;> fin_cases k <;> simp [matrixDef_323, div_eq_mul_inv]

private lemma matrix_eq_lem_247 (h t k : ℕ) :
    (((aux_sym_9510 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_228 h t k := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDef_228]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih, show ((aux_sym_9510 (h ^ 2 * t) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = _ from matrix_lem_84 _]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [matrixDef_228, aux_sym_9510, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private def matrixOptionDef_6 (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![l * g 0 0, g 0 1; l * g 1 0, g 1 1]
  | some x => !![1, h * x; 0, l]

private noncomputable def optionDef_81 (h l : ℕ) (g : SL(2, ℤ)) : Option (Fin l) → GL (Fin 2) ℝ
  | none => (g : GL (Fin 2) ℝ) * matrixDef_103 l 0 1
  | some x => matrixDef_103 1 ((h * x : ℕ) : ℝ) l

private lemma matrix_of_option_lem (h l : ℕ) (hl : l ≠ 0) (g : SL(2, ℤ)) (o : Option (Fin l)) :
    ((optionDef_81 h l g o : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (matrixOptionDef_6 h l g o).map ((↑) : ℤ → ℝ) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  cases o with
  | none =>
    rw [optionDef_81, Units.val_mul,
      show ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _ from matrix_lem_84 g]
    simp only [matrixOptionDef_6, matrixDef_103,
      show ¬ (l : ℝ) * 1 = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | some x =>
    simp only [optionDef_81, matrixOptionDef_6, matrixDef_103,
      show ¬ (1 : ℝ) * l = 0 by simpa using hl', ↓reduceDIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkOfDetNeZero]

private def matrixDef_10 (h t l : ℕ) : Set (GL (Fin 2) ℝ) :=
  {β | ∃ A : Matrix (Fin 2) (Fin 2) ℤ, matrixZmodDef_35 h t l A ∧ (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) ∧
    (β : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ)}

private noncomputable def matrixDef_144 (A : Matrix (Fin 2) (Fin 2) ℤ) : GL (Fin 2) ℝ :=
  if hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 then 1 else
    mkOfDetNeZero (A.map ((↑) : ℤ → ℝ)) (by
      rw [Matrix.det_fin_two]; simp only [Fin.isValue, map_apply, ne_eq]; exact_mod_cast hA)

private lemma matrix_eq_lem_71 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) :
    ((matrixDef_144 A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = A.map ((↑) : ℤ → ℝ) := by
  simp only [matrixDef_144, hA, ↓reduceDIte]; rfl

private lemma mem_of_zmod_prime_lem_3 (h t l l' : ℕ) (hl : l.Prime) (hll' : ((l * l' : ℕ) : ZMod h) = 1)
    (g : SL(2, ℤ)) (hg : g ∈ Gamma0 (h ^ 3 * t)) (hgl : ((g 0 0 : ℤ) : ZMod h) = l')
    (o : Option (Fin l)) (ho : o = none → ¬ l ∣ h ^ 3 * t) : optionDef_81 h l g o ∈ matrixDef_10 h t l := by
  refine ⟨matrixOptionDef_6 h l g o, ?_, ?_, matrix_of_option_lem h l hl.ne_zero g o⟩
  · cases o with
    | none =>
      have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
      have hc : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (aux_iff_lem_752 _ g).1 hg
      have hc' : ((g 1 0 : ℤ) : ZMod h) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hc
      have h1 : ((l' : ℕ) : ZMod h) * ((g 1 1 : ℤ) : ZMod h) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod h) aux_sym_6395
        push_cast at this; rw [hc', mul_zero, sub_zero, hgl] at this; exact this
      push_cast at hll'
      refine ⟨?_, ?_, ?_, ?_⟩
      · change l * g 0 0 * g 1 1 - g 0 1 * (l * g 1 0) = l; linear_combination (l : ℤ) * aux_sym_6395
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
  · intro h_step_5770
    cases o with
    | none => exact absurd h_step_5770 (ho rfl)
    | some x =>
      change ¬ (l : ℤ) ∣ 1
      exact_mod_cast hl.not_dvd_one

private lemma matrix_option_eq_of_prime_lem (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (hg : g ∈ Gamma0 (h ^ 3 * t)) (β : GL (Fin 2) ℝ) (hβ : β ∈ matrixDef_10 h t l) :
    ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ),
        β = γ * optionDef_81 h l g o := by
  obtain ⟨A, hA, hA', h_step_22145⟩ := hβ
  have hg' : (h : ℤ) ^ 3 * t ∣ g 1 0 := by simpa using (aux_iff_lem_752 _ g).1 hg
  suffices H : ∃ o : Option (Fin l), (o = none → ¬ l ∣ h ^ 3 * t) ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 ∧
        (h : ℤ) ^ 3 * t ∣ G 1 0 ∧ A = G * matrixOptionDef_6 h l g o by
    obtain ⟨o, ho, G, hG, h_step_32086, h_step_26352⟩ := H
    have h_step_23295 : (G : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hG
    refine ⟨o, ho, Matrix.SpecialLinearGroup.mapGL ℝ (⟨G, h_step_23295⟩ : SL(2, ℤ)),
      Subgroup.mem_map.2 ⟨(⟨G, h_step_23295⟩ : SL(2, ℤ)),
        (aux_iff_lem_752 _ _).2 (by push_cast; exact h_step_32086), rfl⟩,
      ?_⟩
    apply Units.ext
    rw [Units.val_mul, h_step_22145, matrix_of_option_lem h l hl.ne_zero g o, h_step_26352, aux_eq_lem_6163]
    congr 1
  have := Fact.mk hl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, A = !![a, b; c, d] :=
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, Matrix.eta_fin_two A⟩
  obtain ⟨aux_sym_6395, hc, -, -⟩ := hA
  change a * d - b * c = l at aux_sym_6395
  change (h : ℤ) ^ 3 * t ∣ c at hc
  change l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ a at hA'
  have h_step_17229 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  by_cases hac : (l : ℤ) ∣ a ∧ (l : ℤ) ∣ c
  · obtain ⟨⟨a₁, rfl⟩, ⟨c₁, rfl⟩⟩ := hac
    have h_step_5770 : ¬ l ∣ h ^ 3 * t := fun h_step_5770 => hA' h_step_5770 (dvd_mul_right _ _)
    have hc₁ : (h : ℤ) ^ 3 * t ∣ c₁ := by
      have hcop : IsCoprime ((h : ℤ) ^ 3 * t) (l : ℤ) := by
        rw [show ((h : ℤ) ^ 3 * t) = ((h ^ 3 * t : ℕ) : ℤ) by push_cast; ring,
          Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 h_step_5770)
      exact hcop.dvd_of_dvd_mul_left hc
    have h_step_45134 : a₁ * d - b * c₁ = 1 := by
      apply mul_left_cancel₀ h_step_17229; linear_combination aux_sym_6395
    have hg1 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.det_coe
    refine ⟨none, fun _ => h_step_5770, !![a₁ * g 1 1 - b * g 1 0, -(a₁ * g 0 1) + b * g 0 0;
      c₁ * g 1 1 - d * g 1 0, -(c₁ * g 0 1) + d * g 0 0], ?_, ?_, ?_⟩
    · change (a₁ * g 1 1 - b * g 1 0) * (-(c₁ * g 0 1) + d * g 0 0) -
        (-(a₁ * g 0 1) + b * g 0 0) * (c₁ * g 1 1 - d * g 1 0) = 1
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * h_step_45134 + hg1
    · change _ ∣ c₁ * g 1 1 - d * g 1 0
      exact dvd_sub (dvd_mul_of_dvd_left hc₁ _) (dvd_mul_of_dvd_right hg' _)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixOptionDef_6, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-((l : ℤ) * a₁)) * hg1
      · linear_combination (-b) * hg1
      · linear_combination (-((l : ℤ) * c₁)) * hg1
      · linear_combination (-d) * hg1
  · have aux_sym_8602 : (h : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hlh
    have h_step_14491 : (a : ZMod l) * d - b * c = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod l) aux_sym_6395
      push_cast at this; rw [this]; exact ZMod.natCast_self l
    obtain ⟨z, hxb, hxd⟩ : ∃ z : ZMod l, (b : ZMod l) = h * z * a ∧ (d : ZMod l) = h * z * c := by
      by_cases ha : (a : ZMod l) = 0
      · have hc0 : (c : ZMod l) ≠ 0 := by
          intro hc0; apply hac
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd c l).1 hc0⟩
        refine ⟨d / (h * c), ?_, ?_⟩
        · rw [ha, mul_zero]; rw [ha, zero_mul, zero_sub, neg_eq_zero] at h_step_14491
          exact (mul_eq_zero.1 h_step_14491).resolve_right hc0
        · field_simp
      · refine ⟨b / (h * a), ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination h_step_14491
    have hxl := ZMod.val_lt z
    obtain ⟨b₁, hb₁⟩ : (l : ℤ) ∣ b - h * (z.val : ℤ) * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxb]; ring
    obtain ⟨d₁, hd₁⟩ : (l : ℤ) ∣ d - h * (z.val : ℤ) * c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hxd]; ring
    generalize z.val = x at hxl hb₁ hd₁
    refine ⟨some ⟨x, hxl⟩, by simp, !![a, b₁; c, d₁], ?_, hc, ?_⟩
    · change a * d₁ - b₁ * c = 1
      apply mul_left_cancel₀ h_step_17229
      linear_combination aux_sym_6395 - a * hd₁ + c * hb₁
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixOptionDef_6, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hb₁
      · linear_combination hd₁

private lemma eq_of_matrix_prime_lem_3 (h t l : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) (g : SL(2, ℤ))
    (o o' : Option (Fin l)) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (h_step_37012 : optionDef_81 h l g o = γ * optionDef_81 h l g o') : o = o' := by
  obtain ⟨G', -, rfl⟩ := Subgroup.mem_map.1 hγ
  set G : Matrix (Fin 2) (Fin 2) ℤ := G'.1 with h_step_15761
  have hG : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G'.det_coe
  have he : matrixOptionDef_6 h l g o = G * matrixOptionDef_6 h l g o' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    have := congrArg (fun β : GL (Fin 2) ℝ => (β : Matrix (Fin 2) (Fin 2) ℝ)) h_step_37012
    simp only [Units.val_mul, matrix_of_option_lem h l hl.ne_zero, matrix_lem_84] at this
    dsimp only
    rw [this, aux_eq_lem_6163]
  clear_value G
  have aux_sym_6981 := congrFun (congrFun he 0) 0
  have h_step_39727 := congrFun (congrFun he 0) 1
  have aux_sym_10327 := congrFun (congrFun he 1) 0
  have aux_sym_2961 : ¬ (l : ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y =>
      simp only [matrixOptionDef_6, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at aux_sym_6981 aux_sym_10327
      exact absurd ⟨g 0 0 * G 1 1 - G 0 1 * g 1 0,
        by linear_combination -hG - G 1 1 * aux_sym_6981 + G 0 1 * aux_sym_10327⟩ aux_sym_2961
  | some x =>
    cases o' with
    | none =>
      simp only [matrixOptionDef_6, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, cons_val_one] at aux_sym_6981
      exact absurd ⟨G 0 0 * g 0 0 + G 0 1 * g 1 0, by linear_combination aux_sym_6981⟩ aux_sym_2961
    | some y =>
      simp only [matrixOptionDef_6, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero] at aux_sym_6981 h_step_39727
      have hdvd : (l : ℤ) ∣ (h : ℤ) * ((x : ℤ) - y) :=
        ⟨G 0 1, by linear_combination h_step_39727 - (h * y : ℤ) * aux_sym_6981⟩
      have hp := Nat.prime_iff_prime_int.mp hl
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact absurd (Int.natCast_dvd_natCast.mp h1) hlh
      · have := x.isLt; have := y.isLt
        have h2 : ((x : ℤ) - y) = 0 :=
          Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
        congr 1
        exact Fin.ext (by omega)

private lemma eq_of_matrix_zmod_lem_27 (h t l : ℕ) (hh : h ≠ 0) (hl : l.Prime) (hlh : ¬ l ∣ h) (e' r p : ℤ)
    (hee : (((l : ℤ) * e' : ℤ) : ZMod h) = 1) (X X' : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_323 h r * matrixDef_228 h t p)
    (hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_323 h (r * l) * matrixDef_228 h t (p * e')) :
    (∀ β ∈ matrixDef_10 h t l, ∃ β' ∈ matrixDef_10 h t l, X * β = β' * X') ∧
      ∀ β ∈ matrixDef_10 h t l, ∃ β' ∈ matrixDef_10 h t l, X * β' = β * X' := by
  have mk : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, (l ∣ h ^ 3 * t → ¬ (l : ℤ) ∣ A 0 0) →
      matrixZmodDef_35 h t l B → (h : ℤ) ^ 2 * t ∣ B 0 0 - A 0 0 →
        matrixDef_144 B ∈ matrixDef_10 h t l ∧ ((matrixDef_144 B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          B.map ((↑) : ℤ → ℝ) := by
    intro A B hA' hB hBA
    have hB0 : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by rw [hB.1]; exact_mod_cast hl.ne_zero
    refine ⟨⟨B, hB, fun h_step_5770 hdvd => hA' h_step_5770 ?_, matrix_eq_lem_71 B hB0⟩, matrix_eq_lem_71 B hB0⟩
    have hlt : (l : ℤ) ∣ t := by
      exact_mod_cast ((Nat.Prime.dvd_mul hl).1 h_step_5770).resolve_left
        (fun h3 => hlh (hl.dvd_of_dvd_pow h3))
    simpa using dvd_sub hdvd ((dvd_mul_of_dvd_right hlt _).trans hBA)
  refine ⟨fun β ⟨A, hA, hA', h_step_22145⟩ => ?_, fun β ⟨A, hA, hA', h_step_22145⟩ => ?_⟩
  · obtain ⟨B, hB, hBA, hBe⟩ := exists_of_matrix_zmod_lem h t hh l e' r p hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨matrixDef_144 B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, h_step_22145, hX', hcoe, hBe]
  · obtain ⟨B, hB, hBA, hBe⟩ := exists_of_matrix_zmod_lem_5 h t hh l e' (-r) (-p) hee A hA
    obtain ⟨hmem, hcoe⟩ := mk A B hA' hB hBA
    refine ⟨matrixDef_144 B, hmem, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hX, h_step_22145, hX', hcoe]
    rw [neg_mul, neg_mul] at hBe
    have e := congrArg (fun N => matrixDef_323 h r * matrixDef_228 h t p * N *
      (matrixDef_323 h (r * l) * matrixDef_228 h t (p * e'))) hBe
    have c1 := (aux_eq_lem_8309 h t hh r p).1
    have c2 := (aux_eq_lem_8309 h t hh (r * l) (p * e')).2
    simp only [mul_assoc] at e c1 c2
    have h_step_17152 : ∀ N, matrixDef_323 h r * (matrixDef_228 h t p * (matrixDef_228 h t (-p) *
        (matrixDef_323 h (-r) * N))) = N := fun N => by
      simp only [← mul_assoc] at c1 ⊢; rw [c1, one_mul]
    rw [h_step_17152, c2, mul_one] at e
    simpa only [mul_assoc] using e.symm

private lemma matrix_eq_lem_277 (h t l : ℕ) (hh : h ≠ 0) (r p : ℤ) (X : GL (Fin 2) ℝ)
    (hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_323 h r * matrixDef_228 h t p)
    (β : GL (Fin 2) ℝ) (hβ : β ∈ matrixDef_10 h t l) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    (h_step_2848 : γ * β ∈ matrixDef_10 h t l) :
    ∃ γ' ∈ (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ), X * γ = γ' * X := by
  obtain ⟨A, hA, -, h_step_22145⟩ := hβ
  obtain ⟨A', hA', -, h_step_990⟩ := h_step_2848
  obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
  have h_step_32086 : (h : ℤ) ^ 3 * t ∣ G 1 0 := by simpa using (aux_iff_lem_752 _ G).1 hG
  have h_step_5078 : (G : Matrix (Fin 2) (Fin 2) ℤ) * A = A' := by
    apply Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective
    dsimp only
    rw [aux_eq_lem_6163, ← h_step_22145, ← h_step_990, Units.val_mul, matrix_lem_84]
  have h_step_52140 : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact G.det_coe
  have h_step_5576 : ∀ z : ℤ, (h : ℤ) ^ 3 * t ∣ z → ((z : ℤ) : ZMod h) = 0 := fun z hz =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans ⟨(h : ℤ) ^ 2 * t, by ring⟩ hz)
  have h_step_46964 := h_step_5576 _ h_step_32086
  have h_step_4266 := h_step_5576 _ hA.2.1
  have h_step_44196 : ((G 0 0 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => ((M 0 0 : ℤ) : ZMod h)) h_step_5078
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    push_cast at e
    rw [hA.2.2.1, h_step_4266, hA'.2.2.1] at e
    simpa using e
  have h_step_11541 : ((G 1 1 : ℤ) : ZMod h) = 1 := by
    have e := congrArg (Int.cast : ℤ → ZMod h) h_step_52140
    push_cast at e
    rw [h_step_44196, h_step_46964] at e
    simpa using e
  have h_step_43943 : matrixZmodDef_35 h t 1 G := ⟨h_step_52140, h_step_32086, h_step_44196, by push_cast; exact h_step_11541⟩
  obtain ⟨B, hB, -, hBe⟩ := exists_of_matrix_zmod_lem h t hh 1 1 r p (by simp) G h_step_43943
  rw [mul_one, mul_one] at hBe
  have h_step_51131 : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hB.1
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ (⟨B, h_step_51131⟩ : SL(2, ℤ)),
    Subgroup.mem_map.2 ⟨(⟨B, h_step_51131⟩ : SL(2, ℤ)),
      (aux_iff_lem_752 _ _).2 (by push_cast; exact hB.2.1), rfl⟩,
    ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hX]
  exact hBe

private lemma zmod_eq_of_coprime_lem (M h l' : ℕ) (hM : 1 ≤ M) (h_step_13490 : h ∣ M) (hcop : l'.Coprime h) :
    ∃ g ∈ Gamma0 M, ((g 0 0 : ℤ) : ZMod h) = l' := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective h_step_13490 (ZMod.unitOfCoprime l' hcop)
  have aux_sym_5150 : (M : ℤ) ∣ ((x : ZMod M).val : ℤ) * (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨b, hb⟩ := aux_sym_5150
  refine ⟨(⟨!![((x : ZMod M).val : ℤ), b; (M : ℤ), (((x⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℤ)],
    ?_⟩ : SL(2, ℤ)), (aux_iff_lem_752 _ _).2 (dvd_refl _), ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hb
  · change ((((x : ZMod M).val : ℤ)) : ZMod h) = l'
    have h1 : ((ZMod.unitsMap h_step_13490 x : (ZMod h)ˣ) : ZMod h) = (l' : ZMod h) := by
      rw [hx, ZMod.coe_unitOfCoprime]
    rw [ZMod.unitsMap_def, Units.coe_map] at h1
    change ZMod.cast (x : ZMod M) = (l' : ZMod h) at h1
    rw [ZMod.cast_eq_val] at h1
    exact_mod_cast h1

theorem aux_lem_10290 : primeComplexDef_4 := by
  intro M h l l' hM h3 hl hlh hll'
  obtain ⟨t, rfl⟩ := h3
  have hh : h ≠ 0 := by rintro rfl; simp at hM
  have h_step_29749 : h ^ 3 * t / h = h ^ 2 * t := by
    rw [show h ^ 3 * t = h * (h ^ 2 * t) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [h_step_29749]
  have h_step_26594 : ((l * l' : ℕ) : ZMod h) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hll']; simp
  have hcop : l'.Coprime h := by
    rw [← ZMod.isUnit_iff_coprime]
    push_cast at h_step_26594
    exact ⟨⟨_, _, by rw [mul_comm]; exact h_step_26594, h_step_26594⟩, rfl⟩
  obtain ⟨g, hg, hgl⟩ := zmod_eq_of_coprime_lem (h ^ 3 * t) h l' hM
    (dvd_mul_of_dvd_left (dvd_pow_self h (by norm_num)) t) hcop
  refine ⟨g, hg, fun F hF j k => ?_⟩
  set Γ : Subgroup (GL (Fin 2) ℝ) :=
    (Gamma0 (h ^ 3 * t)).map (Matrix.SpecialLinearGroup.mapGL ℝ) with hΓ
  have h_step_51716 : ∀ γ ∈ Γ, F ∣[(2 : ℤ)] γ = F := by
    intro γ hγ
    obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.1 hγ
    have := hF G hG
    rwa [ModularForm.SL_slash] at this
  have hee : (((l : ℤ) * (l' : ℤ) : ℤ) : ZMod h) = 1 := by push_cast; exact_mod_cast h_step_26594
  set X : GL (Fin 2) ℝ :=
    upperRightHom ((h : ℝ)⁻¹) ^ j * (aux_sym_9510 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ k with h_step_47152
  set X' : GL (Fin 2) ℝ := upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
    (aux_sym_9510 (h ^ 2 * t) : GL (Fin 2) ℝ) ^ (k * l') with h_step_35387
  have hX : (X : Matrix (Fin 2) (Fin 2) ℝ) = matrixDef_323 h j * matrixDef_228 h t k := by
    rw [h_step_47152, Units.val_mul, matrix_lem_19, matrix_eq_lem_247]
  have hX' : (X' : Matrix (Fin 2) (Fin 2) ℝ) =
      matrixDef_323 h ((j : ℤ) * l) * matrixDef_228 h t ((k : ℤ) * l') := by
    rw [h_step_35387, Units.val_mul, matrix_lem_19, matrix_eq_lem_247]
    simp only [Nat.cast_mul]
  obtain ⟨h_step_17912, h_step_10368⟩ := eq_of_matrix_zmod_lem_27 h t l hh hl hlh l' j k hee X X' hX hX'
  have hnorm := matrix_eq_lem_277 h t l hh j k X hX
  by_cases h_step_5770 : l ∣ h ^ 3 * t
  · obtain ⟨π, hπ⟩ := eq_of_subgroup_lem_3 Γ (matrixDef_10 h t l)
      (fun x : Fin l => optionDef_81 h l g (some x)) X X'
      (fun x => mem_of_zmod_prime_lem_3 h t l l' hl h_step_26594 g hg hgl (some x) (by simp))
      (fun β hβ => by
        obtain ⟨o, ho, γ, hγ, he⟩ := matrix_option_eq_of_prime_lem h t l hl hlh g hg β hβ
        cases o with
        | none => exact absurd h_step_5770 (ho rfl)
        | some x => exact ⟨x, γ, hγ, he⟩)
      (fun x y γ hγ he => Option.some_injective _ (eq_of_matrix_prime_lem_3 h t l hl hlh g _ _ γ hγ he))
      h_step_17912 h_step_10368 hnorm
    have key := sum_eq_of_subgroup_complex_lem_3 Γ F h_step_51716 _ X X' π hπ
    simp only [complexFinsetSumDef_5, h_step_5770, ↓reduceIte, add_zero, Finset.sum_range]
    exact key
  · obtain ⟨π, hπ⟩ := eq_of_subgroup_lem_3 Γ (matrixDef_10 h t l) (optionDef_81 h l g) X X'
      (fun o => mem_of_zmod_prime_lem_3 h t l l' hl h_step_26594 g hg hgl o (fun _ => h_step_5770))
      (fun β hβ => by
        obtain ⟨o, -, γ, hγ, he⟩ := matrix_option_eq_of_prime_lem h t l hl hlh g hg β hβ
        exact ⟨o, γ, hγ, he⟩)
      (fun o o' γ hγ he => eq_of_matrix_prime_lem_3 h t l hl hlh g o o' γ hγ he)
      h_step_17912 h_step_10368 hnorm
    have key := sum_eq_of_subgroup_complex_lem_3 Γ F h_step_51716 _ X X' π hπ
    rw [Fintype.sum_option, Fintype.sum_option] at key
    simp only [complexFinsetSumDef_5, h_step_5770, ↓reduceIte, Finset.sum_range]
    rw [add_comm, add_comm (∑ x : Fin l, _)]
    exact key

end AuxNs3019
