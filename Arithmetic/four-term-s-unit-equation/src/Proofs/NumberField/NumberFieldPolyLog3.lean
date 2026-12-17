module
public import Proofs.NumberField.NumberFieldPolyFinrank24
public import Proofs.NumberField.NumberFieldPolyLog5
public import Proofs.NumberField.NumberFieldValuationPoly17
public import Proofs.NumberField.NumberFieldPolyAlgHom7
public import Proofs.NumberField.NumberFieldPolyFinsetLe4
public import Proofs.NumberField.NumberFieldValuationPolyLe16

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def aux_decl_733 (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (auxDef_5893 s.1, auxDef_8460 s.1 s.2.1, s.1 * (s.2.2 + 1))

def aux_sym_4489 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => aux_sym_3557 s.1 s.2.1 s.2.2
  | k + 1, s => max (aux_sym_3557 s.1 s.2.1 s.2.2) (aux_sym_4489 k (aux_decl_733 s))

def auxDef_3162 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => aux_sym_8073 s.1 s.2.1 s.2.2
  | k + 1, s => max (aux_sym_8073 s.1 s.2.1 s.2.2)
      (auxDef_3162 k (aux_decl_733 s) + auxDef_9121 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1) +
        auxDef_2057 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1 + s.2.1))

private theorem of_number_field_poly_lem_3 {f : ℚ[X]} (hf : f.Separable) (h0 : aux_sym_3658 f = 0)
    {s : ℕ × ℕ × ℕ} (hs : AuxNs2898 f s.1 s.2.1) (D : ℕ) (hD : aux_sym_3557 s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : numberFieldDef_147 F (1 / ((D : ℝ) + 1)) B) :
    numberFieldDef_225 F f (1 / ((s.2.2 : ℝ) + 1)) (B + aux_sym_8073 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := poly_finset_ne_zero_lem hf h0 hs
  refine poly_prod_mem_of_number_field_lem hc hle hl hs s.2.2 F B (of_number_field_lem_40 (by positivity) ?_ hB)
  have : (aux_sym_3557 s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem of_number_field_poly_lem_7 (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : aux_sym_3658 f ≤ k) (hs : AuxNs2898 f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : numberFieldDef_147 F (1 / ((aux_sym_4489 k s : ℝ) + 1)) B) :
    numberFieldDef_225 F f (1 / ((s.2.2 : ℝ) + 1)) (B + auxDef_3162 k s) := by
  induction k generalizing s f with
  | zero => exact of_number_field_poly_lem_3 hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have h_step_26794 : aux_sym_8073 e H n ≤ auxDef_3162 (k + 1) (e, H, n) := le_max_left _ _
    have h_step_27528 : auxDef_3162 k (aux_decl_733 (e, H, n)) + auxDef_9121 (auxDef_5893 e) (auxDef_8460 e H) +
        auxDef_2057 (auxDef_5893 e) (auxDef_8460 e H + H) ≤ auxDef_3162 (k + 1) (e, H, n) := le_max_right _ _
    have h_step_24206 : aux_sym_3557 e H n ≤ aux_sym_4489 (k + 1) (e, H, n) := le_max_left _ _
    have h_step_13634 : aux_sym_4489 k (aux_decl_733 (e, H, n)) ≤ aux_sym_4489 (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (aux_sym_3658 f) with h0 | hpos
    · refine of_number_field_poly_lem_10 ?_ (of_number_field_poly_lem_3 (s := (e, H, n)) hf h0 hs _ h_step_24206 F B hB)
      have : (aux_sym_8073 e H n : ℝ) ≤ auxDef_3162 (k + 1) (e, H, n) := by exact_mod_cast h_step_26794
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, h_step_41509, hN, hfG, hps, hgs, h_step_22058⟩ := poly_ne_zero_lem_26 hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, h_step_39551, -⟩ := hs; omega
    have h_step_6656 : 1 ≤ auxDef_8460 e H := hH.trans (aux_le_lem_734 e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, h_step_51707, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at h_step_51707
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : numberFieldDef_147 F (1 / ((aux_sym_4489 k (aux_decl_733 (e, H, n)) : ℝ) + 1)) B := by
      refine of_number_field_lem_40 (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (aux_sym_4489 k (aux_decl_733 (e, H, n)) : ℝ) ≤ aux_sym_4489 (k + 1) (e, H, n) := by
        exact_mod_cast h_step_13634
      linarith
    have hlg := ih (aux_decl_733 (e, H, n)) g hg (by omega) (hgs.of_poly_lem_202 h_step_6656) hBg
    have hε : 1 / (((aux_decl_733 (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have aux_sym_1538 : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [aux_decl_733]
      push_cast
      nlinarith
    have aux_sym_3785 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h_step_52231 : -log 2 ≤ B := aux_lem_10198 F _ B (by positivity) hB
    have h_step_40934 := of_number_field_poly_lem hp1 hcomp h_step_41509 hN hps hgs h_step_22058 (by positivity) (Nat.cast_nonneg _) F B h_step_52231
      (of_number_field_poly_lem_9 hε hlg)
    have h_step_17067 : AuxNs2898 G (auxDef_5893 e) (auxDef_8460 e H + H) := (h_step_22058.of_poly_lem_202 h_step_6656).mono le_rfl (by omega)
    have hfq : AuxNs2898 f (auxDef_5893 e) (auxDef_8460 e H + H) := hs.mono (aux_le_lem_8503 e) (by omega)
    have aux_sym_6075 := of_number_field_poly_lem_4 h_step_41509 hfG h_step_17067 hfq (by positivity) aux_sym_3785 F _
      (by have : (0 : ℝ) ≤ (auxDef_3162 k (aux_decl_733 (e, H, n)) : ℝ) + auxDef_9121 (auxDef_5893 e) (auxDef_8460 e H) :=
            by positivity
          linarith) h_step_40934
    refine of_number_field_poly_lem_10 ?_ aux_sym_6075
    have : ((auxDef_3162 k (aux_decl_733 (e, H, n)) + auxDef_9121 (auxDef_5893 e) (auxDef_8460 e H) +
        auxDef_2057 (auxDef_5893 e) (auxDef_8460 e H + H) : ℕ) : ℝ) ≤ auxDef_3162 (k + 1) (e, H, n) := by
      exact_mod_cast h_step_27528
    push_cast at this
    linarith

end AuxNs3019
