import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly71
import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_5773 (aux_sym_8905 : derivationLinearMapDef_4) (aux_sym_7413 : aux_sym_170.AuxNs263) (aux_sym_6979 : AuxNs395) (co : auxDef_110) : auxDef_3403 := by
  intro S k K _ _ _ _ D hD v aux_sym_6589 h1 ν n
  obtain ⟨c1, c2, aux_sym_10146⟩ := co S k K D hD v aux_sym_6589 ν n
  choose ξ hξ using (aux_sym_8905 k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_lem_21222 S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := auxDef_245 v (aux_sym_5600 D.Q (D.G ν w)) (wt v D.b D.aux_sym_373.ξ w)
  have key (w) (hw : w ∈ aux_decl_303 S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → aux_sym_7087 v D.X D.b w (D.G ν w) δ) ∧
      (aux_sym_7087 v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_le_lem_923 hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := aux_sym_6979 k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.aux_sym_3124.1.mono aux_sym_2416)
      hD.aux_sym_7090.1 (AuxNs146.aux_sym_208 (bas w hw))
    obtain ⟨p2, aux_sym_838⟩ := p2 v
    replace aux_sym_838 := aux_sym_838 aux_sym_6589 h1
    have pos (j) : 0 < wt v D.b D.aux_sym_373.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (aux_sym_7413.aux_sym_6674 k _ _ (aux_sym_5600 D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := aux_sym_7413.aux_sym_3781 k _ _ v (aux_sym_5600 D.Q (D.G ν w)) (wt v D.b D.aux_sym_373.ξ w) aux_sym_6589 fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [aux_sym_838]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [aux_sym_838, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ aux_decl_334 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (aux_sym_352 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, aux_sym_10587 v ((D.aux_decl_164 ν).auxDef_10440 n) ((D.aux_decl_164 ν).auxDef_9817 v n) ((D.aux_decl_164 ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : aux_sym_352 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.aux_decl_164 ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (AuxNs146.aux_sym_208 (bas 2 m1) i)]; rfl
    have o := (aux_sym_7413.fld_2268 k _ _ v _ _ aux_sym_6589 c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((aux_sym_10146 _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (aux_sym_10146 η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have aux_sym_5336 := (key _ m1).1
  have aux_sym_5555 := (key _ aux_sym_1112).1
  have aux_sym_3657 := (key _ aux_sym_9946).1
  have aux_sym_9236 := (key _ aux_sym_3185).1
  have aux_sym_4183 := (key _ aux_sym_8362).1
  have aux_sym_9019 {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, aux_sym_10587 v ((D.aux_decl_164 ν).auxDef_10440 n) ((D.aux_decl_164 ν).auxDef_9817 v n) ((D.aux_decl_164 ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [aux_sym_9019 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [aux_sym_9019 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183], by linarith [aux_sym_9019 aux_sym_5555 aux_sym_5336 aux_sym_3657 aux_sym_9236 aux_sym_4183], by linarith [aux_sym_9019 aux_sym_3657 aux_sym_5555 aux_sym_5336 aux_sym_9236 aux_sym_4183],
      by linarith [aux_sym_9019 aux_sym_9236 aux_sym_5555 aux_sym_3657 aux_sym_5336 aux_sym_4183], by linarith [aux_sym_9019 aux_sym_4183 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_5336]]
  · rw [AuxNs204.aux_sym_153, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.aux_sym_3679 _ m1), (key _ aux_sym_1112).2.2 (h.aux_sym_3679 _ aux_sym_1112), (key _ aux_sym_9946).2.2 (h.aux_sym_3679 _ aux_sym_9946),
      (key _ aux_sym_3185).2.2 (h.aux_sym_3679 _ aux_sym_3185), (key _ aux_sym_8362).2.2 (h.aux_sym_3679 _ aux_sym_8362)]
    simp
  · rw [AuxNs204.aux_sym_153, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585
