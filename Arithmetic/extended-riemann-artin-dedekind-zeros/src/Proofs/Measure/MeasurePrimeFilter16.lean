module
public import Proofs.Measure.MeasurePrimeFilterLt2
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurePrimeFilterEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem of_nnreal_lem_432 {C : ℝ≥0} (aux_sym_9176 : C ≠ 0) {x y : M.F} {e : AuxNs723 (M.Sub Unit)} {c : ℝ}
    (h : aux_sym_4249.AuxNs4096.aux_sym_7087 x (e • C⁻¹ • y) c) : aux_sym_4249.AuxNs4096.aux_sym_7087 (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast aux_sym_9176
  have h_step_38903 : C⁻¹ ≠ 0 := inv_ne_zero aux_sym_9176
  unfold aux_sym_4249.AuxNs4096.aux_sym_7087 at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [aux_sym_6440.aux_sym_10291 aux_sym_9176, AuxNs723.aux_sym_10291]
    rw [AuxNs723.aux_sym_10291, aux_sym_6440.aux_sym_10291 h_step_38903] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [aux_sym_6440.aux_sym_10291 aux_sym_9176, AuxNs723.aux_sym_10291]
    rw [AuxNs723.aux_sym_10291, aux_sym_6440.aux_sym_10291 h_step_38903] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have aux_sym_7858 : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [aux_sym_7858]
    exact h2

theorem aux_eq_lem_12760 (D : ℕ) (s : (aux_sym_7932 p)ˣ) :
    ((aux_sym_10207.AuxNs2450.auxDef_10369 D s : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (aux_sym_7932 p) p D).apply_symm_apply (s : aux_sym_7932 p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem aux_le_lem_3569 {w : M.F} (hn : aux_sym_2804 (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)) = aux_sym_2804 w)
    (aux_sym_10764 : aux_sym_6129 (AuxNs4528.aux_sym_2745 _ N.up) (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)) = aux_sym_6129 N.up w)
    (hdn : aux_sym_6129 (AuxNs4528.aux_sym_2745 _ N.aux_sym_9054) (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)) = aux_sym_6129 N.aux_sym_9054 w) :
    AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)) = -aux_sym_6129 N.aux_sym_9054 w ∧
      AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)) = -aux_sym_6129 N.up w ∧
      (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)).aux_sym_92 ≤ -aux_sym_6129 N.up w - aux_sym_6129 N.aux_sym_9054 w := by
  set h := aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054) with hh
  have H := aux_lem_17755 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054)
  rw [← hh] at H
  have aux_sym_3145 : ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ≠ ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by simp
  have h_step_45449 : ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_step_36359 : ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_step_19063 : N.up ⊞₂ N.aux_sym_9054 = 0 := N.aux_sym_2786
  have h_step_768 : N.aux_sym_9054 ⊞₂ N.up = 0 := N.aux_sym_2786.symm
  have u0 := AuxNs4528.aux_le_lem_10053 (ξ := h) (s := ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (z := N.up) (z' := N.aux_sym_9054)
  rw [h_step_19063, AuxNs4528.aux_eq_zero_lem_1836, hdn] at u0
  have aux_sym_6996 := AuxNs4528.aux_le_lem_10053 (ξ := h) (s := OnePoint.infty) (z := N.aux_sym_9054) (z' := N.up)
  rw [h_step_768, AuxNs4528.aux_eq_zero_lem_1836, aux_sym_10764] at aux_sym_6996
  have aux_sym_7933 := aux_sym_1955 p h_step_45449 N.up 0 H.fin
  rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_4274, aux_sym_876, aux_sym_10764] at aux_sym_7933
  have li := aux_sym_1955 p h_step_45449 0 N.aux_sym_9054 H.fin
  rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_3680, aux_sym_876, hdn] at li
  have c1 := AuxNs4528.aux_le_lem_9326 (ξ := h) (s := ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (z := w)
  have c2 := (le_abs_self _).trans (aux_le_lem_2748 w (h.aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))))
  rw [AuxNs4528.aux_eq_lem_8989, hn] at c2
  have hE := H.eq
  have hsum : AuxNs4528.AuxNs6552 (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054) h =
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up h + AuxNs4528.aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) w h +
        AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 h - h.aux_sym_92 := by
    classical
    unfold AuxNs4528.AuxNs6552 aux_sym_4249.AuxNs4096.auxDef_8627
    rw [Finset.sum_insert (by simp [aux_sym_3145, h_step_45449]), Finset.sum_insert (by simp [h_step_36359]), Finset.sum_singleton]
    simp [aux_sym_4249.AuxNs4096.aux_sym_8347, aux_sym_3145.symm, h_step_45449.symm, h_step_36359.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : aux_sym_2804 w ^ 2 = aux_sym_2804 w * aux_sym_2804 w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem aux_le_lem_946 (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) (h_step_3933 : N.up.aux_sym_181 = 0)
    (h_step_3918 : N.aux_sym_9054.aux_sym_181 = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.aux_sym_122 p D c y) :
    ∃ ξ : aux_sym_3096 p M, ξ.AuxNs1207 ∧
      (∃ K : ℝ, ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → ∀ D : ℕ,
        aux_sym_4249.AuxNs4096.aux_sym_7087 (ξ.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
          (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) N.up ξ = -aux_sym_6129 N.aux_sym_9054 y ∧
      AuxNs4528.aux_sym_281 OnePoint.infty N.aux_sym_9054 ξ = -aux_sym_6129 N.up y ∧
      ξ.aux_sym_92 ≤ -aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y := by
  obtain ⟨C, h_step_9145, h_step_42453⟩ := nnreal_lt_lem_4 aux_sym_6054 htop hbot hfp
  have aux_sym_9176 : C ≠ 0 := h_step_9145.ne'
  have h_step_2826 : (C : ℝ) ≠ 0 := by exact_mod_cast aux_sym_9176
  set h := aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054) with hh
  have h_step_23817 : ∀ s : OnePoint (aux_sym_7932 p), h.aux_sym_347 s = auxDef_13127 N (C⁻¹ • y) s := fun s =>
    aux_eq_lem_14502 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054) s
  have h_step_13461 : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → ∀ D : ℕ,
      aux_sym_4249.AuxNs4096.aux_sym_7087 (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
        (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := h_step_42453 D (aux_sym_10207.AuxNs2450.auxDef_10369 D s) (by rw [aux_eq_lem_12760]; exact hs)
    rw [aux_eq_lem_12760] at h1
    rw [h_step_23817]
    exact h1
  obtain ⟨hn, aux_sym_10764, hdn⟩ := AuxNs5848.aux_lem_11219 aux_sym_6054 h_step_3933 h_step_3918 htop hbot h_step_9145 h_step_13461
  obtain ⟨aux_sym_5270, aux_sym_5736, aux_sym_5284⟩ := aux_le_lem_3569 hn aux_sym_10764 hdn
  have H := aux_lem_17755 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054)
  rw [← hh] at H
  have hiu : aux_sym_6129 N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * aux_sym_6129 N.up y := eq_of_nnreal_lem_359 _ _ _
  have aux_sym_8526 : aux_sym_6129 N.aux_sym_9054 (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * aux_sym_6129 N.aux_sym_9054 y := eq_of_nnreal_lem_359 _ _ _
  rw [NNReal.coe_inv] at hiu aux_sym_8526
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [AuxNs4528.aux_eq_lem_6979]
    have h2 := of_nnreal_lem_432 aux_sym_9176 (h_step_13461 s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [AuxNs4528.eq_of_nnreal_lem_86, aux_sym_5270, aux_sym_8526]
    field_simp
  · rw [AuxNs4528.eq_of_nnreal_lem_86, aux_sym_5736, hiu]
    field_simp
  · have aux_sym_4448 : (C • h).aux_sym_92 = C * h.aux_sym_92 := by
      unfold AuxNs4528.aux_sym_92
      rw [AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [aux_sym_4448]
    have aux_sym_9197 : (0 : ℝ) ≤ C := C.2
    have e : -aux_sym_6129 N.up y - aux_sym_6129 N.aux_sym_9054 y = C * ((C : ℝ)⁻¹ * -aux_sym_6129 N.up y - (C : ℝ)⁻¹ * aux_sym_6129 N.aux_sym_9054 y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ aux_sym_9197
    rw [hiu, aux_sym_8526] at aux_sym_5284
    linarith

end aux_sym_10207.AuxNs829.AuxNs5758
