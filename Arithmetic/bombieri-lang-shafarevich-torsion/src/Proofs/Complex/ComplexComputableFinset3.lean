module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Calculus.TracePrimeDeriv

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

theorem aux_lem_17932 {g M s s' : ℕ} (hs : s ≤ s') (h : matrixComplexDef_8 g M s) : matrixComplexDef_8 g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, AuxNs2918 s H F → AuxNs2918 s' H F :=
    fun ⟨P, hP, hB, aux_sym_6589⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, aux_sym_6589⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem finset_sum_mem_lem_76 (hT : AuxNs210) (R : ℕ → ℕ) :
    aux_sym_8606 fun b => auxDef_11990 b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computable_lem_740 (hT : AuxNs210) (aux_sym_5952 : computableDef_3) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (finsetSumDef_94 R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => auxDef_11990 b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [finsetSumDef_94, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact aux_sym_5952 _ (aux_sym_5952 _ (aux_sym_5952 _ h₀))

theorem aux_lem_25243 (hT : AuxNs210) (aux_sym_5952 : computableDef_3) (h_step_16375 : subfieldDef_6)
    (h_step_55675 : auxDef_4399) (hpres : AuxNs2311) (h_step_16059 : auxDef_3377) (hcone : auxDef_12898) (h_step_17180 : auxDef_4416)
    (aux_sym_9871 : auxDef_3998) (h_step_6366 : auxDef_2929) (h_step_15399 : auxDef_134) (hbelow : auxDef_4849) : computableDef_60 := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computable_lem_740 hT aux_sym_5952⟩
  have h₀ := finset_sum_mem_lem_76 hT R
  have hR₀ : ∀ j, R j ≤ (fun b => auxDef_11990 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, auxDef_11990 j ≤ (fun b => auxDef_11990 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold finsetSumDef_94
  generalize (fun b => auxDef_11990 b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.aux_sym_1727
  have aux_sym_4070 : ∀ G', (∀ b, G₀ b ≤ G' b) → auxDef_3832 G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : AuxNs5983 (aux_sym_1727 G₀)^[99 ^ 0] auxDef_3832 := fun G' h => aux_sym_4070 G' fun b => (h₀.aux_sym_5424 b).trans (by simpa using h b)
  have va : AuxNs5983 (aux_sym_1727 G₀)^[99 ^ 0] idealLocalizationRingHomDef :=
    fun G' h => h_step_17180 _ G' ⟨h₀, fun b => by simpa using h b⟩ (aux_sym_4070 _ fun _ => le_rfl)
  have fa := hH.aux_lem_28837 0 fun _ h => aux_sym_9871 _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.aux_lem_28837 0 fun _ h => h_step_16059 _ _ h (tt.at hH 0)
  have fn := hH.aux_lem_28837 1 fun _ h => h_step_55675 _ _ h
  have pr := hH.aux_lem_28837 1 fun _ h => hpres h_step_16375 _ _ h (tt.at hH 1)
  have co := hH.aux_lem_28837 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have aux_sym_3644 := hH.aux_lem_28837 1 fun _ h => h_step_6366 _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (aux_sym_1727 G₀)^[99 ^ 2] b := fun b => by
    have h := hH.aux_sym_3857 (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.aux_sym_5424 b).trans h
  have re : auxDef_6994 M₂ (aux_sym_1727 G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => aux_lem_17932 ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (aux_sym_1727 G₀)^[99 ^ 2] (aux_sym_1727^[3] G₀) := hH.aux_sym_1034 2 fun b =>
    (hH.aux_sym_1554 (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.aux_sym_4452 2 1 b)
  exact hbelow h_step_15399 M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (aux_sym_3644.at hH 2)

end aux_sym_5167.aux_sym_6953.AuxNs5683
