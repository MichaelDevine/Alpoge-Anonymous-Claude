import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem of_linear_map_lem {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ} (hI : AlgHomFinsuppStruct L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    linearMapDef_14 L Ω B (aux_sym_205 s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [aux_sym_205, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.aux_sym_3640 _

theorem aux_sym_10187 : AuxNs6505 := by
  intro k aux_sym_3262 aux_sym_8265 aux_sym_3644 aux_sym_3 hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.fld_761 ha0
  obtain ⟨aux_sym_2720, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', aux_sym_7719⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := aux_sym_3644 L Ω K t x hb hK _ _ G e aux_sym_2720
  obtain ⟨M', hM'⟩ := aux_sym_3644 L Ω K t x hb hK _ _ G e' aux_sym_2720
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z hI hn ε e M hε he hM
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h B z hI hn 1 e' M' (by simp) aux_sym_7719 hM'
  have s1 := (hT L Ω t hb _ ν h.fld_761 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.fld_761 1 (by simp)).2.1
  set δ := aux_sym_2348 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : linearMapDef_14 L Ω B (aux_sym_347 K t) := of_linear_map_lem hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have aux_sym_2217 := hn.aux_sym_2217
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have aux_sym_2439 : (0 : ℝ) < q := hδ.trans_lt aux_sym_1386
  have ev : ∀ N, B (aux_sym_9593 + q • aux_sym_347 K t) N = B aux_sym_9593 N + q * B (aux_sym_347 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (aux_sym_9593 + q • aux_sym_347 K t) (aux_sym_9593 + q • aux_sym_347 K t) = B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 := by
    rw [ev, hI.symm aux_sym_9593, hI.symm (aux_sym_347 K t) (_ + _), ev, ev, hn.aux_sym_5926, hI.symm aux_sym_9593 (aux_sym_347 K t)]
    ring
  have Hc : B (aux_sym_9593 + q • aux_sym_347 K t) (∑ i, (M i - D)) = B aux_sym_9593 aux_sym_9593 + (q + δ) * B (aux_sym_347 K t) aux_sym_9593 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (aux_sym_838 i).1, (aux_sym_838 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 := by positivity
  have key := aux_sym_3 L Ω K t x hb hK B hI _ _ G e e' M M' D (aux_sym_9593 + q • aux_sym_347 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D aux_sym_9593 aux_sym_4950 h)
  · rw [HH, Hc] at key
    have aux_sym_5336 : (B aux_sym_9593 aux_sym_9593 + (q + δ) * B (aux_sym_347 K t) aux_sym_9593) ^ 2 ≤ (B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have aux_sym_5555 := aux_sym_2364 a hg ha
    have aux_sym_3657 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B aux_sym_9593 aux_sym_9593 + 2 * q * B (aux_sym_347 K t) aux_sym_9593 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have aux_sym_9236 := mul_lt_mul_of_pos_right aux_sym_5010 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at aux_sym_9236
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [aux_sym_1323, aux_sym_1492]
      positivity
    · rw [(aux_sym_4257 i).1, (aux_sym_4257 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.fld_1249 N hN') (mul_nonneg aux_sym_2439.le (hf N hN'))

end aux_sym_5167.AuxNs6225.AuxNs18
