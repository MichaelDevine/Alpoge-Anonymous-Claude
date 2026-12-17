import Proofs.General.AuxDefs29

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open Set Filter aux_sym_5167.aux_sym_7962.Order AuxNs102 AuxNs5779
open AuxNs3501 (AuxStruct191)

private theorem eq_of_complex_lem_444 {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem aux_lem_3127 (hw : cardDef_3) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : aux_sym_223 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : aux_sym_160 (∅ : Finset (Fin (m + 2))) = 1 := by simp [aux_sym_160, aux_sym_133]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem aux_lem_24940 : auxDef_6308 := by
  intro aux_sym_3265 aux_sym_8724 aux_sym_5943 aux_sym_5658 aux_sym_4118 k d n Q u₀ L a β h_step_26491
  obtain ⟨O₁, h_step_26234, h₁⟩ := aux_sym_5943 k d n Q u₀ L a β h_step_26491
  obtain ⟨O₂, h_step_28282, h₂⟩ := aux_sym_5658 k d n Q u₀ L a β h_step_26491
  obtain ⟨h_step_39147, h_step_44020, h₃⟩ := aux_sym_4118 k d n Q u₀ L a β h_step_26491
  refine ⟨O₁ ∩ O₂ ∩ h_step_39147, inter_mem (inter_mem h_step_26234 h_step_28282) h_step_44020, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have h_step_3386 := h₂ u hu₂
  have h_step_46459 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have h_step_838 : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine aux_sym_8724.aux_sym_8153 d (d + n) (Fin k) (Q.j u) (Q.ε u.aux_sym_5632) (Q.ε' u) (Q.extend u) (aux_sym_55 col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [aux_sym_55]
    · intro p' hp' q' hq' hpj h_step_12684 w hw g hg h_step_29316
      obtain ⟨i, rfl⟩ := h_step_838 p' hpj
      obtain ⟨i', rfl⟩ := h_step_838 q' h_step_12684
      simp only [aux_sym_55, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (h_step_3386 col (col p) i i' hcol hp' hq' w hw g hg h_step_29316))
  · intro hgen aux_sym_3246
    have hN : u₀.1.AuxNs285 := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases aux_sym_8036 : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := aux_sym_8036
          obtain ⟨π, σ, -, -, h_step_4737, hπ⟩ :=
            aux_sym_8724.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.aux_sym_5632) (Q.ε' u) (Q.extend u)
          obtain ⟨N, aux_sym_6804, hN1⟩ := aux_sym_3246 (Q.j u i) w
          have hclosed : aux_sym_223 (Q.ε u.aux_sym_5632) {i' | Q.j u i' ∈ aux_sym_55 col (Q.j u i)} w := by
            refine ⟨N, aux_sym_6804, ?_⟩
            rw [← h_step_4737, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [aux_sym_55, hi]
        · push Not at aux_sym_8036
          convert aux_lem_3127 aux_sym_3265.aux_sym_3050.aux_sym_7360 (Q.ε u.aux_sym_5632) w using 2
          simp [aux_sym_8036 _]
      · push Not at hT
        exact (aux_sym_3265.aux_sym_8824 k d Q.toAuxStruct41 u₀.1 L a β h_step_26491.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra aux_sym_8036
    have hε := h_step_46459 i i' (hgen hN i) h
    obtain ⟨-, v, -, aux_sym_6589⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      eq_of_complex_lem_444 h_step_26491.1.1 h_step_26491.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact aux_sym_8724.aux_sym_9693 (d + n) (Fin k) (Q.ε' u) (aux_sym_55 col (Q.m u i)) v (Q.m u i) (by simp [aux_sym_55])
      (Q.m u i') (by simp [aux_sym_55, ht]) (fun e => aux_sym_8036 (hm e)) aux_sym_6589 (hε.symm.trans aux_sym_6589) (aux_sym_3246 _ v)

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
