import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.Submodule.SubmoduleLinIndepAlgHomEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField AuxNs2967
open scoped NNReal

theorem aux_lem_10285 : auxDef_9146 := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli aux_sym_8683 h_step_6662
  have hML := hM L Ω t hb
  have hU := AuxNs4580.aux_lem_23884 h_step_6662
  have aux_sym_3753 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.AuxNs3684 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, h_step_31126, h_step_43967⟩ := hML.level N s
    obtain ⟨w, h_step_35341, hw⟩ := (hML.aux_sym_4795 N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, h_step_27897, -, h_step_5757, -, -, h_step_48882⟩ := hML.aux_sym_939 N N' b w h_step_35341 hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have aux_sym_5060 := (normal_iff_forall_map_le (K := N'.1)).mp h_step_43967.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, h_step_31126, h_step_27897, fun a ha => aux_sym_5060 ⟨a, ha, rfl⟩, h_step_5757, h_step_48882⟩
  obtain ⟨g, h_step_26496, -, hgne, h_step_46016⟩ :=
    aux_lem_4568 N b (ν b) e hU (fun U hUW y hy => aux_lem_23328 (hN Ω V V b.1) h_step_6662 hUW hy) hli
      (fun γ hγ a => aux_sym_8683 γ b b hγ a) aux_sym_3753 happ r le_rfl
  have aux_sym_1515 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, h_step_2341⟩ := h_step_6662
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := AuxNs3290.aux_sym_143 _ hmem
    have aux_sym_8036 : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 fun l => b.1 (a l)
    have aux_sym_8854 : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, h_step_2341, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, h_step_2341, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr aux_sym_8854)]
  choose c hc using aux_sym_1515
  refine ⟨g, c, h_step_26496, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, h_step_46016]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end aux_sym_5167.AuxNs6291
