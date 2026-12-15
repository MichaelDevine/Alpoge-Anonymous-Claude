module
public import Proofs.AbelianHeights.CoreArithmeticNs2034LinIndepMatrix

public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma core_arithmetic_eq_lem_20442 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 1 1 = -J 0 0 := by
  have h := matrix_eq_zero_lem_168.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma det_ne_zero_lem_48 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 0 1 ≠ 0 := by
  intro h
  apply matrix_eq_zero_lem_168.2 (J 0 0)
  rw [det_fin_two, h, core_arithmetic_eq_lem_20442 matrix_eq_zero_lem_168]
  ring

private lemma matrix_det_zmod_ne_zero_lem_4 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 1 0 ≠ 0 := by
  intro h
  apply matrix_eq_zero_lem_168.2 (J 0 0)
  rw [det_fin_two, h, core_arithmetic_eq_lem_20442 matrix_eq_zero_lem_168]
  ring

private lemma card_prod_exists_lem (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma core_arithmetic_eq_of_matrix_zmod_lem_2 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ IsMatrixAbsZmodExistsPred J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma matrix_linear_prop_lem_2228 {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ IsMatrixAbsZmodExistsPred J)
    (hh : h ∈ IsMatrixAbsZmodExistsPred J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((core_arithmetic_eq_of_matrix_zmod_lem_2 hh).smul_left t)

private lemma det_ne_zero_of_fin_place_matrix_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have h_step_hyp_13094 := core_arithmetic_eq_lem_20442 matrix_eq_zero_lem_168
  rw [det_fin_two]
  simp only [card_prod_exists_lem, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h_step_hyp_13094]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro diff_det_eq_of_matrix_lem_6
    apply matrix_eq_zero_lem_168.2 (s / t)
    rw [det_fin_two, h_step_hyp_13094]
    field_simp
    linear_combination diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_ne_zero_lem_174 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply core_arithmetic_eq_lem_15176
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (det_ne_zero_lem_48 matrix_eq_zero_lem_168))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply matrix_eq_zero_lem_168.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, core_arithmetic_eq_lem_20442 matrix_eq_zero_lem_168]
    field_simp
    linear_combination J 0 1 * hD

private lemma core_arithmetic_exists_of_zmod_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ k ∈ IsMatrixAbsZmodExistsPred J, v ᵥ* k = zmodDef_12 p := by
  obtain ⟨D, h_step_hyp_47186⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := h_step_hyp_47186 ▸ matrix_linear_ne_zero_lem_174 matrix_eq_zero_lem_168 core_arithmetic_eq_lem_15176
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [zmodDef_12, vecMul, dotProduct, Fin.sum_univ_two, core_arithmetic_eq_lem_20442 matrix_eq_zero_lem_168] <;>
    field_simp <;> rw [h_step_hyp_47186] <;> ring

private lemma core_arithmetic_prop_of_matrix_zmod_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ IsMatrixAbsZmodExistsPred J) (h_step_hyp_11634 : v ᵥ* k = zmodDef_12 p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine det_ne_zero_of_fin_place_matrix_lem matrix_eq_zero_lem_168 fun h => ?_
  rw [h, vecMul_zero] at h_step_hyp_11634
  have h0 := congrFun h_step_hyp_11634 0
  simp [zmodDef_12] at h0

private noncomputable def matrixZmodMatrixDef_6 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma core_arithmetic_eq_lem_4556 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : zmodDef_12 p ᵥ* matrixZmodMatrixDef_6 J = Pi.single 1 1 := by
  have h := det_ne_zero_lem_48 matrix_eq_zero_lem_168
  ext i
  fin_cases i <;> simp [zmodDef_12, matrixZmodMatrixDef_6, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma core_arithmetic_prop_of_matrix_zmod_lem_4 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ IsMatrixAbsZmodExistsPred J) :
    Commute (matrixZmodMatrixDef_6 J) g :=
  ((core_arithmetic_eq_of_matrix_zmod_lem_2 hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def matrixZmodMatrixDef_8 (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* matrixZmodMatrixDef_6 J

private lemma sum_eq_of_matrix_lem_266 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma matrix_zmod_eq_zero_lem (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma core_arithmetic_eq_zero_of_matrix_zmod_lem_2 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ IsMatrixAbsZmodExistsPred J) :
    matrixZmodMatrixDef_8 J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = zmodDef_12 p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [matrixZmodMatrixDef_8, sub_eq_zero, h1, h0, ← core_arithmetic_eq_lem_4556 matrix_eq_zero_lem_168, vecMul_vecMul, vecMul_vecMul,
    (core_arithmetic_prop_of_matrix_zmod_lem_4 ha).eq]

private lemma core_arithmetic_eq_of_matrix_zmod_lem_18 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ IsMatrixAbsZmodExistsPred J) : matrixZmodMatrixDef_8 J (m + a) = matrixZmodMatrixDef_8 J m := by
  have h := core_arithmetic_eq_zero_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168 ha
  rw [matrixZmodMatrixDef_8, sub_eq_zero] at h
  rw [matrixZmodMatrixDef_8, matrixZmodMatrixDef_8, matrix_zmod_eq_zero_lem, matrix_zmod_eq_zero_lem, add_vecMul, h]
  abel

private lemma core_arithmetic_eq_of_matrix_zmod_lem_12 (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ IsMatrixAbsZmodExistsPred J) : matrixZmodMatrixDef_8 J (m * g) = matrixZmodMatrixDef_8 J m ᵥ* g := by
  rw [matrixZmodMatrixDef_8, matrixZmodMatrixDef_8, sum_eq_of_matrix_lem_266, sum_eq_of_matrix_lem_266, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (core_arithmetic_prop_of_matrix_zmod_lem_4 hg).eq]

private lemma matrix_ncard_zmod_eq_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : (IsMatrixAbsZmodExistsPred J).ncard = p ^ 2 := by
  have h_closed_hyp_32 : IsMatrixAbsZmodExistsPred J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h_step_hyp_48100 := congrFun (congrFun h 1) 0
    have h_step_hyp_49946 := congrFun (congrFun h 0) 0
    simp only [card_prod_exists_lem, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h_step_hyp_48100 h_step_hyp_49946
    have ht : t = t' := by
      have h := matrix_det_zmod_ne_zero_lem_4 matrix_eq_zero_lem_168
      simpa [h] using h_step_hyp_48100
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination h_step_hyp_49946
  rw [h_closed_hyp_32, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma core_arithmetic_eq_of_inj_zmod_lem {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def matrixZmodZmodDef_4 (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma core_arithmetic_eq_of_zmod_lem_142 (w : Fin 2 → ZMod p) : matrixZmodMatrixDef_8 J (matrixZmodZmodDef_4 w) = w := by
  change w - 0 ᵥ* matrixZmodMatrixDef_6 J = w
  rw [zero_vecMul, sub_zero]

theorem zmod_ne_zero_lem_128 : IsMatrixPrimeNcardExistsPred := by
  intro p _ J _ matrix_eq_zero_lem_168
  choose k h_le_hyp_14672 hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => core_arithmetic_exists_of_zmod_lem matrix_eq_zero_lem_168 v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => core_arithmetic_prop_of_matrix_zmod_lem matrix_eq_zero_lem_168 (h_le_hyp_14672 v) (hk v)
  refine ⟨fun v m => ({matrixZmodMatrixDef_8 J m ᵥ* k v} : Finset _).erase 0, fun w => matrixZmodZmodDef_4 w.1,
    matrix_ncard_zmod_eq_lem matrix_eq_zero_lem_168, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [core_arithmetic_eq_of_matrix_zmod_lem_18 matrix_eq_zero_lem_168 m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [core_arithmetic_eq_of_inj_zmod_lem (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), core_arithmetic_eq_of_matrix_zmod_lem_12 m hg,
      vecMul_vecMul, vecMul_vecMul, (matrix_linear_prop_lem_2228 hg (h_le_hyp_14672 v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [core_arithmetic_eq_of_zmod_lem_142, core_arithmetic_eq_of_zmod_lem_142]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [core_arithmetic_eq_of_zmod_lem_142, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [zmodDef_12] using (congrFun h 0).symm

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
