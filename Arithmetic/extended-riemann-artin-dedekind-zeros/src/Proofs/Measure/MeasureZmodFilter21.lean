module
public import Proofs.Measure.MeasureZmodFilter43
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem finset_of_zmod_nnreal_lem_8 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ℕ → ℝ → ℝ≥0) (ha : AuxNs5949 n a) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o α => E α o) (c : ℝ≥0) :
    (w.core P).aux_decl_62 (c • aux_sym_4518 Finset.univ fun k : Fin κ =>
        aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o)) =
      c • aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => w.aux_decl_194 P n a (E α) := by
  classical
  rw [Core.eq_of_nnreal_lem_250]
  congr 1
  have h_step_23314 := aux_lem_23252 hE
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_722 hE) (x := fun α => zmodPrimeNnrealDef_6 (w.sys P h7) n a (E α))
    fun α => ⟨(aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) ha).aux_sym_3123 _ (h_step_23314 α), (aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) ha).eqv.aux_sym_35 (h_step_23314 α)⟩
  simp only [AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
  rw [← Core.eq_of_finset_lem_235]
  congr 1
  rw [AuxNs938.finset_eq_lem_2 hK (w := fun α : AuxStruct196 κ m => zmodPrimeNnrealDef_6 (w.sys P h7) n a (E α)) hmem]
  rfl

private theorem log_le_lem_805 {G e Λ T N : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (h_step_38920 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans h_step_41943
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have h_step_33784 : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := h_step_38920.trans (h_step_41943.trans hGX)
  have aux_sym_6804 : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_step_38412 : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have h_step_6083 : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have h_step_44574 : 0 ≤ 2000 * N * S := by positivity
  have h_step_42719 : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL h_step_44574
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX h_step_38412 hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have aux_sym_4271 : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ aux_sym_6804 hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) aux_sym_4271 (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have h_step_37854 : 0 ≤ 8 * S * N ^ 3 := by positivity
  have aux_sym_8200 : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left h_step_42719 h_step_37854).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have h_step_9279 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right aux_sym_8200 h_step_9279.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) h_step_33784 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem zmod_dist_le_lem_40 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a)
      (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q), AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
        AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.auxDef_6224 P ((AuxStruct302.smul ((5 * m : ℕ) : ℝ≥0)
            (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302)).Y B))
          ((w.core P).aux_decl_62 (((5 * m : ℕ) : ℝ≥0) • aux_sym_4518 Finset.univ fun k : Fin κ =>
            aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) sc.n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o))) ≤
          aux_sym_7357.aux_decl_302 sc 3 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g h_step_31412 Θ hΘ aux_sym_7601 κ m hm hκ Q _ a J B hB
  have ha : AuxNs5949 sc.n a := (J 0).aux_sym_3831
  have h_step_8147 : ∀ α : AuxStruct196 κ m, AuxNs2909 fun o => B o α := (aux_iff_lem_1763.mp hB).1
  set x : AuxStruct196 κ m → w.A.M.F := fun α => (J α.2).Y (fun o => B o α) with h_step_5469
  set N : ℕ := Fintype.card (AuxStruct196 κ m) + 1 with h_step_50861
  have aux_sym_3331 : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [h_step_50861]; push_cast; rw [hc]; nlinarith
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have h_step_24773 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_step_31412.aux_sym_7415.1.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_25277 : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_step_24773 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h_step_49754 : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have h_step_38920 : (N : ℝ) ≤ sc.T := aux_sym_3331.trans (h_step_49754.trans aux_sym_7601)
  have hN1 : (1 : ℝ) ≤ N := by rw [h_step_50861]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (AuxStruct196 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_26251 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α.2).mean _ (h_step_8147 α)) (fun α _ => (J α.2).approx _ (h_step_8147 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (log_le_lem_805 hT h_step_41943 hep he1 hN1 h_step_38920 sc.fld_1990)
  simp only [one_smul] at h_step_455
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ : Finset (AuxStruct196 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 fun o => B o α) →
      dist (w.A.auxDef_6224 P (x α)) (w.aux_decl_194 P sc.n a E) ≤ sc.e)
    fun α _ => (J α.2).names _ (h_step_8147 α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_step_33781
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = N - 1 := by rw [h_step_50861]; push_cast; ring
  have h_step_29987 : (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_38920 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_455) h_step_29987 ?_
  rintro P _ ⟨hn, hm'⟩ h7 E hE
  have h_step_23314 : ∀ α, AuxNs2909 (E α) := aux_lem_23252 hE.1
  rw [finset_of_zmod_nnreal_lem_8 w P h7 sc.n a ha E hE.1]
  show dist (w.A.auxDef_6224 P (((5 * m : ℕ) : ℝ≥0) • aux_sym_4518 Finset.univ fun α => x α)) _ ≤ _
  rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
  have hsum : dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => x α))
      (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => w.aux_decl_194 P sc.n a (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => x α)) (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P (x α)) +
          dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P (x α))
            (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => w.aux_decl_194 P sc.n a (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : AuxStruct196 κ m, dist (w.A.auxDef_6224 P (x α)) (w.aux_decl_194 P sc.n a (E α)) :=
          add_le_add hm' (dist_sum_le_of_finset_lem_2 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : AuxStruct196 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨h_step_23314 α, hE.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hc : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have h_step_7507 : 210 * Θ ^ 3 ≤ Θ ^ 6 := by
    have : (210 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 3]
    nlinarith [pow_pos (show (0:ℝ) < Θ by linarith) 3]
  have hfin : (((5 * m : ℕ) : ℝ≥0) : ℝ) * dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => x α))
      (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => w.aux_decl_194 P sc.n a (E α)) ≤ sc.T * sc.e := by
    calc _ ≤ (5 * Θ) * (21 * N * sc.e) := mul_le_mul hc hsum dist_nonneg (by linarith)
      _ ≤ (5 * Θ) * (21 * (2 * Θ ^ 2) * sc.e) := by gcongr
      _ = 210 * Θ ^ 3 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h_step_7507 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right aux_sym_7601 hep.le
  refine hfin.trans ?_
  have h_step_47183 : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ aux_sym_4786]
    nlinarith
  unfold aux_sym_7357.aux_decl_302
  refine h_step_47183.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end aux_sym_10207.Filter.AuxNs4733
