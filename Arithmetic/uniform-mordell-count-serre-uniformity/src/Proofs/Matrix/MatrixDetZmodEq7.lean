module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma aux_eq_lem_13188 (aux_sym_5952 : AuxNs6298 J) : J 1 1 = -J 0 0 := by
  have h := aux_sym_5952.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma aux_ne_zero_lem_398 (aux_sym_5952 : AuxNs6298 J) : J 0 1 ≠ 0 := by
  intro h
  apply aux_sym_5952.2 (J 0 0)
  rw [det_fin_two, h, aux_eq_lem_13188 aux_sym_5952]
  ring

private lemma aux_ne_zero_lem_168 (aux_sym_5952 : AuxNs6298 J) : J 1 0 ≠ 0 := by
  intro h
  apply aux_sym_5952.2 (J 0 0)
  rw [det_fin_two, h, aux_eq_lem_13188 aux_sym_5952]
  ring

private lemma aux_decl_546 (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma of_matrix_zmod_lem {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZmodDef_17 J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma aux_lem_29027 {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZmodDef_17 J)
    (hh : h ∈ matrixZmodDef_17 J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((of_matrix_zmod_lem hh).smul_left t)

private lemma det_ne_zero_lem (aux_sym_5952 : AuxNs6298 J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have h_step_11541 := aux_eq_lem_13188 aux_sym_5952
  rw [det_fin_two]
  simp only [aux_decl_546, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h_step_11541]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro aux_sym_6395
    apply aux_sym_5952.2 (s / t)
    rw [det_fin_two, h_step_11541]
    field_simp
    linear_combination aux_sym_6395

private lemma aux_ne_zero_lem_216 (aux_sym_5952 : AuxNs6298 J) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply aux_sym_6589
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (aux_ne_zero_lem_398 aux_sym_5952))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply aux_sym_5952.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, aux_eq_lem_13188 aux_sym_5952]
    field_simp
    linear_combination J 0 1 * hD

private lemma eq_of_zmod_lem_69 (aux_sym_5952 : AuxNs6298 J) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    ∃ k ∈ matrixZmodDef_17 J, v ᵥ* k = zmodDef_9 p := by
  obtain ⟨D, h_step_41706⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := h_step_41706 ▸ aux_ne_zero_lem_216 aux_sym_5952 aux_sym_6589
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [zmodDef_9, vecMul, dotProduct, Fin.sum_univ_two, aux_eq_lem_13188 aux_sym_5952] <;>
    field_simp <;> rw [h_step_41706] <;> ring

private lemma of_matrix_zmod_lem_12 (aux_sym_5952 : AuxNs6298 J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ matrixZmodDef_17 J) (h_step_10227 : v ᵥ* k = zmodDef_9 p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine det_ne_zero_lem aux_sym_5952 fun h => ?_
  rw [h, vecMul_zero] at h_step_10227
  have h0 := congrFun h_step_10227 0
  simp [zmodDef_9] at h0

private noncomputable def auxDef_4222 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma aux_eq_lem_3094 (aux_sym_5952 : AuxNs6298 J) : zmodDef_9 p ᵥ* auxDef_4222 J = Pi.single 1 1 := by
  have h := aux_ne_zero_lem_398 aux_sym_5952
  ext i
  fin_cases i <;> simp [zmodDef_9, auxDef_4222, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma of_matrix_zmod_lem_17 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZmodDef_17 J) :
    Commute (auxDef_4222 J) g :=
  ((of_matrix_zmod_lem hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def matrixZmodDef_18 (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* auxDef_4222 J

private lemma eq_of_matrix_lem_798 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma eq_of_matrix_zmod_lem_8 (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma eq_zero_of_matrix_zmod_lem_7 (aux_sym_5952 : AuxNs6298 J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixZmodDef_17 J) :
    matrixZmodDef_18 J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = zmodDef_9 p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [matrixZmodDef_18, sub_eq_zero, h1, h0, ← aux_eq_lem_3094 aux_sym_5952, vecMul_vecMul, vecMul_vecMul,
    (of_matrix_zmod_lem_17 ha).eq]

private lemma eq_of_matrix_zmod_lem_76 (aux_sym_5952 : AuxNs6298 J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixZmodDef_17 J) : matrixZmodDef_18 J (m + a) = matrixZmodDef_18 J m := by
  have h := eq_zero_of_matrix_zmod_lem_7 aux_sym_5952 ha
  rw [matrixZmodDef_18, sub_eq_zero] at h
  rw [matrixZmodDef_18, matrixZmodDef_18, eq_of_matrix_zmod_lem_8, eq_of_matrix_zmod_lem_8, add_vecMul, h]
  abel

private lemma eq_of_matrix_zmod_lem_62 (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ matrixZmodDef_17 J) : matrixZmodDef_18 J (m * g) = matrixZmodDef_18 J m ᵥ* g := by
  rw [matrixZmodDef_18, matrixZmodDef_18, eq_of_matrix_lem_798, eq_of_matrix_lem_798, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (of_matrix_zmod_lem_17 hg).eq]

private lemma aux_eq_lem_3013 (aux_sym_5952 : AuxNs6298 J) : (matrixZmodDef_17 J).ncard = p ^ 2 := by
  have h_step_10179 : matrixZmodDef_17 J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h_step_42554 := congrFun (congrFun h 1) 0
    have h_step_44196 := congrFun (congrFun h 0) 0
    simp only [aux_decl_546, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h_step_42554 h_step_44196
    have ht : t = t' := by
      have h := aux_ne_zero_lem_168 aux_sym_5952
      simpa [h] using h_step_42554
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination h_step_44196
  rw [h_step_10179, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma finset_eq_of_zmod_lem_3 {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def matrixZmodDef_20 (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma eq_of_zmod_lem_206 (w : Fin 2 → ZMod p) : matrixZmodDef_18 J (matrixZmodDef_20 w) = w := by
  change w - 0 ᵥ* auxDef_4222 J = w
  rw [zero_vecMul, sub_zero]

theorem aux_lem_29419 : matrixZmodPrimeDef_3 := by
  intro p _ J _ aux_sym_5952
  choose k h_step_53081 hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => eq_of_zmod_lem_69 aux_sym_5952 v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => of_matrix_zmod_lem_12 aux_sym_5952 (h_step_53081 v) (hk v)
  refine ⟨fun v m => ({matrixZmodDef_18 J m ᵥ* k v} : Finset _).erase 0, fun w => matrixZmodDef_20 w.1,
    aux_eq_lem_3013 aux_sym_5952, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [eq_of_matrix_zmod_lem_76 aux_sym_5952 m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [finset_eq_of_zmod_lem_3 (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), eq_of_matrix_zmod_lem_62 m hg,
      vecMul_vecMul, vecMul_vecMul, (aux_lem_29027 hg (h_step_53081 v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [eq_of_zmod_lem_206, eq_of_zmod_lem_206]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [eq_of_zmod_lem_206, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [zmodDef_9] using (congrFun h 0).symm

end AuxNs3019.AuxNs6114.AuxNs3489
