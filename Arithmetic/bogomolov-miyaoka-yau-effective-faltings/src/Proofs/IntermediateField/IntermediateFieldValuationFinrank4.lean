import Proofs.Valuation.ValuationMatrixDetEq9

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs1779

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem of_nnreal_lem_65 {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : aux_sym_309 N ν e) : aux_sym_309 N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem aux_eq_lem_13777 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem aux_lem_29431 (h_step_51424 : valuationNnrealDef_6) (hC : AuxNs2638) (hS : submoduleNnrealDef_10) (hB : linIndepNnrealDef) (hb : AuxNs311 L t)
    (hM : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : aux_sym_309 N ν e) (ha : AuxNs1126 ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : AuxNs84 L N.1, 0 ≤ D.aux_sym_377 ∧
      (D.aux_sym_377 : ℝ) ≤ finrank L⟮t⟯ N.1 * (aux_sym_2348 ν (.span Ω (Set.range e)) -
        aux_sym_2348 ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ aux_sym_2217 L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with h_step_39918
  obtain ⟨h_step_30410, π, hsurj, h_step_44515, h_step_26621, hsum, -⟩ := hM.aux_sym_7738 N
  have := h_step_30410
  have hloc : ∀ b : aux_sym_3292 L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < aux_sym_10069 Ω (ν b) e' ∧
      aux_sym_10069 Ω (ν b) e = aux_sym_10069 Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    nnreal_sum_le_of_matrix_lem (h_step_51424 Ω V V b.1).sub (h_step_51424 Ω V V b.1).aux_sym_3275 e he (ha.1 b)
  choose β h_step_49034 h_step_33717 hvol aux_sym_8976 h_step_19212 using hloc
  have h_step_3022 : ∀ b b', aux_sym_3292.aux_sym_7859 N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := h_step_19212 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, h_step_39918]
    rw [sum_eq_lem_526, h4, one_smul] at h2
    have h5 := aux_sym_8976 b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have h_step_9423 : ∀ b b', aux_sym_3292.aux_sym_7859 N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (h_step_3022 b b' hs) (h_step_3022 b' b fun a ha => (hs a ha).symm)
  have h_step_10953 : ∀ b, β b ≤ 1 := by
    intro b
    have h := aux_sym_8976 b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have h_step_50345 : ∀ b, 0 ≤ aux_sym_6360 (β b) := fun b => by
    rw [← aux_sym_1385]
    exact aux_sym_6850 (h_step_49034 b) (h_step_10953 b)
  have hκ : ∀ b, aux_sym_6360 (β b) = aux_sym_6360 (aux_sym_10069 Ω (ν b) e) - aux_sym_6360 (aux_sym_10069 Ω (ν b) e') := by
    intro b
    rw [hvol b, aux_lem_10854 (h_step_33717 b).ne' (h_step_49034 b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : AuxNs1126 ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have aux_sym_7719 : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have h_step_27725 := hB L Ω t hb V V V ν n e' ha' aux_sym_7719
  have h_step_32982 : AuxNs46 fun b => aux_sym_6360 (β b) := by
    rw [funext hκ]
    exact AuxNs46.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 h_step_27725.1
  have h_step_47938 : aux_sym_181 (fun b => aux_sym_6360 (β b)) =
      aux_sym_2348 ν (Submodule.span Ω (Set.range e)) - aux_sym_2348 ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, h_step_27725.2.1]
    exact hM.fld_1035.aux_sym_60 hM.both hBe.1 h_step_27725.1
  set aux_sym_9583 := Function.surjInv hsurj with h_step_37968
  have h_step_29513 : ∀ P, π (aux_sym_9583 P) = P := Function.surjInv_eq hsurj
  set h_step_40457 : aux_sym_9762 L N.1 → ℝ := fun P => aux_sym_6360 (β (aux_sym_9583 P)) / (aux_sym_9583 P).aux_sym_303 N with h_step_27507
  have hfin : (Function.support h_step_40457).Finite := by
    obtain ⟨-, aux_sym_8854⟩ := h_step_32982
    obtain ⟨s, hs⟩ := hM.finite N _ aux_sym_8854
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have aux_sym_8036 : aux_sym_6360 (β (aux_sym_9583 P)) ≠ 0 := fun h0 => hP (by simp [h_step_27507, h0])
    rcases hs (aux_sym_9583 P) with h0 | ⟨b', hb', aux_sym_8090⟩
    · exact absurd h0 aux_sym_8036
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((h_step_44515 _ _).2 aux_sym_8090).symm.trans (h_step_29513 P)⟩
  set ψ : aux_sym_9762 L N.1 →₀ ℝ := Finsupp.ofSupportFinite h_step_40457 hfin with h_step_40154
  have hψ : ∀ P, ψ P = aux_sym_6360 (β (aux_sym_9583 P)) / (aux_sym_9583 P).aux_sym_303 N := fun P => rfl
  have hu : ∀ b : aux_sym_3292 L t, 0 < b.aux_sym_303 N := fun b => (hM.aux_sym_4795 N b).1
  have h_step_12631 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (h_step_50345 _) (hu _).le
  have h_step_23817 : ∀ b, aux_sym_6360 (β b) = ψ (π b) * b.aux_sym_303 N := by
    intro b
    have hs' : aux_sym_3292.aux_sym_7859 N (aux_sym_9583 (π b)) b := (h_step_44515 _ _).1 (h_step_29513 (π b))
    rw [hψ, h_step_9423 _ _ hs', aux_eq_lem_13777 hs', div_mul_cancel₀ _ (hu b).ne']
  have h_step_28732 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (aux_sym_2348 ν (Submodule.span Ω (Set.range e)) - aux_sym_2348 ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.aux_sym_303 N) = fun b => aux_sym_6360 (β b) := funext fun b => (h_step_23817 b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, h_step_47938] at h
    rw [h]
    field_simp
  set D : AuxNs84 L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with h_step_7547
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold AuxNs84.aux_sym_377
    rw [h_step_7547, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (h_step_12631 P)
  · unfold AuxNs84.aux_sym_377
    rw [h_step_7547, Finsupp.sum_mapRange_index (fun _ => rfl), ← h_step_28732]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.aux_sym_3971 L N.1 D x]
    intro P
    simp only [h_step_7547, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (aux_sym_9583 P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (aux_sym_8976 (aux_sym_9583 P) y x).trans (hy (aux_sym_9583 P))
    have h0 : 0 ≤ aux_sym_6360 (β (aux_sym_9583 P)) + aux_sym_6360 ((aux_sym_9583 P).1 (x : Ω)) := by
      rw [← aux_lem_10854 (h_step_49034 _).ne' hxb.ne', ← aux_sym_1385]
      exact aux_sym_6850 (mul_pos (h_step_49034 _) hxb) hlb
    have ho := h_step_26621 (aux_sym_9583 P) x
    rw [h_step_29513 P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end aux_sym_5167.AuxNs6291.AuxNs1779
