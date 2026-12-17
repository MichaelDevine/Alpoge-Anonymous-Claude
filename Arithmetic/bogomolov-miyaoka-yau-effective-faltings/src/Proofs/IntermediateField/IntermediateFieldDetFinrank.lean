import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLt2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_15747 : auxDef_3828 := by
  intro hp aux_sym_8154 aux_sym_6979 en aux_sym_6786 aux_sym_5026 aux_sym_10943 le g L
  obtain ⟨A, hA, aux_sym_5026⟩ := aux_sym_5026 L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : AuxNs146 X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en aux_sym_7787 K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := aux_sym_6979 aux_sym_7787 K X s b hb L 1 M Q g f one_pos hL hQ (AuxNs146.aux_sym_208 hf)
  obtain ⟨r1, r2⟩ := aux_sym_8154 aux_sym_7787 (Fin M) g (aux_sym_5600 Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, aux_sym_5944⟩ := aux_lem_23551 hp
    (insert ((aux_sym_5600 Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_6786 E T
  have hr (j : Fin g) : auxDef_241 T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.aux_sym_134 (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, aux_sym_10106⟩ : Q (σ j) ∈ aux_sym_7090 X b L := hQ ▸ ⟨_, rfl⟩
    exact aux_sym_5026 E T s b i i' l _ (by unfold AuxNs3805 at hL; omega) h5 (fun i => aux_sym_5944 _ (by simp)) aux_sym_10106 h4
  obtain ⟨a1, a2⟩ := aux_sym_9858 _ (aux_sym_5944 _ (Finset.mem_insert_self _ _))
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := aux_sym_7098 (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ aux_sym_8407 c1
  have key (v : AbsoluteValue aux_sym_7787 ℝ) : -Real.log (iSupDef_4 v X b L 1 f) ≤ -1 * Real.log (v ((aux_sym_5600 Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← aux_sym_10943 aux_sym_7787 K X s b hb L 1 M Q g f one_pos hL hQ (AuxNs146.aux_sym_208 hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => aux_sym_5944 a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => aux_sym_5944 a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, aux_sym_6691, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end aux_sym_5167.AuxNs6225.AuxStruct29
