module
public import Proofs.NumberField.NumberFieldPlaceFinrankLe42
public import Proofs.NumberField.NumberFieldLogFinset3
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.NumberField.NumberFieldLogSumLe

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : aux_sym_2482 g d}

theorem aux_sym_2482.AuxNs154.aux_lem_1419 (hG : aux_sym_8606 G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.AuxNs154 B) : ∃ e, X.AuxNs63 ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', h_step_53604, hf, hf', hloc, hΛ, hN, hmul, aux_sym_6910, h_step_4369⟩ := h
  have h_step_24489 := of_place_submodule_lem hB hf hf' hΛ hN hmul aux_sym_6910 h_step_4369
  obtain ⟨N₀, hN₀, h_step_22475, hidx⟩ := hf.index
  obtain ⟨P, hP, h_step_26873, h_step_48141⟩ := submodule_log_le_of_number_field_lem hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (aux_le_lem_5056 hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (hG.up (hG.aux_lem_490 hg) (by omega))) (by omega)
  have h_step_256 : 9 ≤ L := hG.up (hG.aux_le_lem_107 (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.aux_sym_351 (le_refl T) (hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have h_step_2826 : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have h_step_37784 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have h_step_32481 : (9 : ℝ) ≤ L := by exact_mod_cast h_step_256
  have hsize : 1 ≤ X.size := le_of_finset_lem_147 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := log_le_of_finset_lem_5 _
  have aux_sym_5417 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_step_22475
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h_step_14704 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have h_step_35357 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_step_904 : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) h_step_14704])
  have he := AuxNs5886.aux_lem_23831 (i := i + 10) hG (h_step_24489.mono h_step_35357) hm hn (by positivity) h_step_904
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨h_step_48141.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg h_step_14704 hB, mul_nonneg h_step_14704 (by linarith : (0 : ℝ) ≤ X.size)]
    have aux_sym_4786 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 aux_sym_4786
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_2826 (by linarith)
  · obtain ⟨hle, h_step_28353⟩ := hloc l hl
    exact eq_of_submodule_lem_5 h_step_26873 hle (fun c hc h hh => (X.place l hl).aux_mem_lem_152 hc hh) h_step_28353

theorem AuxNs2762.aux_lem_1419 (hG : aux_sym_8606 G) (h : AuxNs2762 G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.auxDef_12194 (auxDef_3974 g)) (he : ∃ J e, X.AuxNs63 J e) :
    ∃ e, X.AuxNs63 ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, h_step_42711⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have h_step_41454 : 1 ≤ C₀ := hG.up (hG.aux_sym_95 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have h_step_7003 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have h_step_41687 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.aux_sym_3857 (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := le_of_finset_lem_147 _
  have h_step_41466 : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.aux_sym_95 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have h_step_16030 : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast h_step_41687
  have h_step_8422 : (1 : ℝ) ≤ C₀ := by exact_mod_cast h_step_41454
  obtain ⟨J', hJ', e', aux_sym_7719⟩ := aux_le_lem_431 (P := fun J => ∃ e, X.AuxNs63 J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, h_step_42711⟩ fun J ⟨e, he⟩ aux_sym_5952 => by
      have h_step_29992 : (G b' : ℝ) * X.size ≤ J := by rw [h_step_7003]; exact aux_sym_5952
      have h_step_43223 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he h_step_29992
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at h_step_16030
        nlinarith
      have h_step_35628 : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', aux_sym_7719⟩ := aux_sym_2482.AuxNs154.aux_lem_1419 hG hg hd (by positivity) h_step_43223
      refine ⟨e', aux_sym_7719.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', aux_sym_7719.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.aux_sym_3857 (by omega) le_rfl

end aux_sym_5167.aux_sym_3096
