module

public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Polynomial.PolyMatrixDetEq23
public import Proofs.Polynomial.PolyMatrixDet46

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249

section Frame
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def auxDef_11922 (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  aux_sym_10033.aux_sym_3244 fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem aux_iff_lem_2077 {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (auxDef_11922 z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  aux_sym_10033.aux_iff_lem_857 _ _

theorem aux_lt_lem_930 (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    aux_sym_47 M.W (aux_sym_10033.auxDef_4167 α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [aux_sym_9294]
  simp only [aux_sym_10033.auxDef_4167, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section AuxNs896
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_mem_lem_1877 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem aux_mem_lem_2758 {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem aux_mem_lem_1928 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem aux_mem_lem_997 (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem aux_mem_lem_2790 (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  AuxStruct26.Sub.aux_iff_lem_16.1 (z.anti h) hu

theorem aux_le_lem_10078 (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    auxDef_11922 z c e ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 α β e) (auxDef_11922 z c (e + 1)) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [aux_iff_lem_2077] at hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_2077]
  intro i
  rw [aux_lt_lem_930]
  apply aux_mem_lem_1877
  · split_ifs with h
    · apply aux_mem_lem_2758
      refine aux_mem_lem_2790 z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact aux_mem_lem_997 _
  · split_ifs with h
    · exact aux_mem_lem_2758 β (hx ⟨i, h⟩)
    · exact aux_mem_lem_997 _

theorem aux_eq_lem_2010 (z : M.F) (c : ℤ) (e : ℕ) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 (1 : K) 0 e) (auxDef_11922 z (c + 1) (e + 1)) = auxDef_11922 z c e := by
  apply le_antisymm
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_2077] at hx
    rw [aux_iff_lem_2077]
    intro j
    have aux_sym_6589 : aux_sym_47 M.W (aux_sym_10033.auxDef_4167 (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [aux_lt_lem_930, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [aux_sym_6589] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [aux_iff_lem_2077] at hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_2077]
    intro i
    rw [aux_lt_lem_930]
    apply aux_mem_lem_1877
    · split_ifs with h
      · apply aux_mem_lem_2758
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact aux_mem_lem_997 _
    · split_ifs with h
      · rw [zero_smul]; exact aux_mem_lem_997 _
      · exact aux_mem_lem_997 _

end AuxNs896

section aux_sym_10349
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_13957 (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 α β e) (auxDef_11922 z c (e + 1)) = auxDef_11922 z c e := by
  refine le_antisymm ?_ (aux_le_lem_10078 z c e α β)
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_iff_lem_2077] at hx
  rw [aux_iff_lem_2077]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [aux_lt_lem_930, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := aux_mem_lem_2758 β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [aux_lt_lem_930, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have h_step_22851 : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply aux_mem_lem_2758
        refine aux_mem_lem_2790 z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := aux_mem_lem_1928 h1 h_step_22851
        have aux_sym_755 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [aux_sym_755]
        exact h4
      have h5 := aux_mem_lem_2758 β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end aux_sym_10349

section Transport
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem of_matrix_det_lem_59 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 α β e) (AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 g (e + 1)) D) =
      AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 g e)
        (AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [aux_sym_10033.AuxNs6545.eq_of_det_lem_6 hg, aux_sym_10033.AuxNs6545.eq_of_det_lem_6 hg, AuxStruct26.Sub.aux_eq_lem_255,
    AuxStruct26.Sub.aux_eq_lem_255, aux_sym_10033.AuxNs1519.aux_lem_32570]

end Transport

end aux_sym_9833
