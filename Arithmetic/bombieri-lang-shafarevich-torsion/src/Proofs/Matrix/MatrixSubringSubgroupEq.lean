import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.aux_sym_83
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem aux_eq_lem_14325 (R : Type) [Ring R] : aux_sym_364 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem iff_of_matrix_lem_15 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a ∧ ∀ s ∈ Δ, aux_sym_364 aux_sym_6885 a * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 a := Iff.rfl

theorem mem_of_matrix_subgroup_lem {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {L'' : aux_sym_10109 Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [iff_of_matrix_lem_15] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem aux_lem_13797 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := iff_of_matrix_lem_15.2 ⟨(iff_of_matrix_lem_15.1 ha).1, fun s _ => (iff_of_matrix_lem_15.1 ha).2 s (Subgroup.mem_top s)⟩

def aux_sym_8038 (L : aux_sym_10109 Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := mem_of_matrix_subgroup_lem (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := iff_of_matrix_lem_15.2 ⟨by rw [aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem iff_of_matrix_subgroup_lem {L : aux_sym_10109 Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ aux_sym_8038 L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem aux_lem_30828 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : aux_sym_270 X S) (hXY : X ≤ Y) : aux_sym_270 Y S := by
  unfold aux_sym_270 at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem of_matrix_subring_lem_3 {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨aux_lem_30828 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem aux_sym_2298 {R n : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (hn : n ≤ R) : (n + 1).factorial ≤ aux_sym_3620.E 1 R :=
  aux_sym_3620.aux_sym_10407 hR ((aux_sym_3620.Le.aux_lem_357 (aux_sym_3620.Le.add (aux_sym_3620.Le.aux_decl_256 (j := 0) hn) aux_sym_3620.Le.aux_sym_373)).mono)

theorem aux_decl_21 (h1 : aux_sym_8266) (h2 : auxDef_3765) (h3 : auxDef_12687) (h4 : matrixCardDef_7) (h5 : auxDef_11107) (aux_sym_10106 : AuxNs1720) : auxDef_6686 := by
  intro Γ ι _ _ _ L R X χ Δ hR hn aux_sym_10215 h_step_27684
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ aux_sym_10215
  have hiso : AuxNs4167 L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := h_step_27684 L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (aux_sym_3620.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (aux_sym_2298 hR hn)
  have hS := h4 ι (aux_sym_3620.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hn)
    hc hc' hw hadj hP
  rw [(aux_sym_10106.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (aux_sym_8038 L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, aux_sym_8038 L₁ Δ, of_matrix_subring_lem_3 hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine aux_sym_10106.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold aux_sym_9569
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact mem_of_matrix_subgroup_lem (aux_lem_13797 hγ') (mem_of_matrix_subgroup_lem (iff_of_matrix_subgroup_lem.1 ha) (aux_lem_13797 hγ))
  · have h := mem_of_matrix_subgroup_lem (aux_lem_13797 hγ) (mem_of_matrix_subgroup_lem ha (aux_lem_13797 hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact iff_of_matrix_subgroup_lem.2 h

end aux_sym_9716.P.aux_sym_83

theorem aux_sym_9716.P.aux_sym_61 (h1 : aux_sym_9716.aux_sym_8266) (h2 : aux_sym_9716.auxDef_3765) (h3 : aux_sym_9716.auxDef_12687) (h4 : aux_sym_9716.matrixCardDef_7) (h5 : aux_sym_9716.auxDef_11107) (aux_sym_10106 : aux_sym_9716.AuxNs1720) : aux_sym_9716.auxDef_6686 :=
  aux_sym_9716.P.aux_sym_83.aux_decl_21 h1 h2 h3 h4 h5 aux_sym_10106
