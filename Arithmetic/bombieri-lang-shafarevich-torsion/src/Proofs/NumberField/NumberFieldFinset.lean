import Proofs.General.AuxLemmas556
import Proofs.Measure.MeasureDefs

namespace aux_sym_5167.AuxNs2305.AuxNs2522
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6656 aux_sym_5167.aux_sym_6953.AuxNs5683 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs4304 Finset NumberField Height Module

def auxDef_3290 : ℕ → ℕ → ℕ → ℕ :=
  auxDef_9448 E.aux_sym_9577 AuxNs2876.auxDef_11990 (aux_sym_1727 (aux_sym_1727 AuxNs2876.auxDef_11990)) AuxNs2876.auxDef_11990

structure AuxNs4698 (B : ℕ → ℕ) : Prop where
  good : aux_sym_8606 B
  aux_sym_3533 : AuxNs5983 B auxDef_1798
  aux_sym_8833 : ∀ b, AuxNs2876.auxDef_11990 b ≤ B b
  sections : ∀ i j k, auxDef_3290 i j k ≤ B (i + j + k)
  frames : ∀ g n M, auxDef_12352 g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, AuxNs110.finsetSumDef_90 aux_sym_4217 i ≤ B (i + j + k)

theorem aux_lem_10900 {G : ℕ → ℕ} (h : aux_sym_8606 G) : Lift G (aux_sym_1727 G) :=
  ⟨h, fun b => by simpa using h.aux_sym_1554 (i := 1) (by norm_num) b⟩

theorem aux_sym_5867 {B : ℕ → ℕ} (hB : AuxNs4698 B) {M₃ : ℕ → ℕ → ℕ} (hA : auxDef_125 M₃) : AuxNs5983 (aux_sym_1727^[3] B)
    (AuxStruct276 aux_sym_7512 (fun g n => 4 * auxDef_1091 g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, aux_sym_1727^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.aux_sym_4452 i j b).trans (hj ▸ hG b)
  have aux_sym_4070 : AuxNs5983 B auxDef_3832 := fun G' h =>
    AuxNs5591.aux_sym_6476.2.2.2.2 G' fun b => (hB.aux_sym_8833 b).trans (h b)
  have J : AuxNs156 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((aux_lem_6251 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := aux_sym_4070 _ fun _ => le_rfl
  have aux_sym_987 := aux_sym_4070 G (up 0 (by norm_num))
  have l := (AuxNs5591.aux_sym_6476.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨aux_sym_987.1, aux_sym_987.2.1, aux_sym_987.2.2, AuxNs2876.aux_sym_4297 _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    AuxNs2876.aux_sym_6515 _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, AuxNs2876.aux_sym_8239 _ _ L⟩, aux_lem_24030 _ _ J t₀, ?_,
    hB.aux_sym_3533 G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg h_step_26496 he hb h_step_6366 d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (aux_lem_15199 aux_lem_1948 l.2.2.2.2.1 l.2.2.1
      (AuxNs5591.aux_sym_2018 AuxNs5591.aux_sym_6476.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg h_step_26496 he hb h_step_6366 d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := aux_le_lem_3910 g hg
    have hR := AuxNs110.aux_lem_3512 aux_lem_24823 g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have h_step_21305 := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨h_step_21305, fun s₀ => ?_⟩
    have h₁ := h₀.aux_sym_1727
    have h₂ := h₁.aux_sym_1727
    have L₀ := aux_lem_10900 h₀
    have L₁ := aux_lem_10900 h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := aux_sym_4070 _ h₀.aux_sym_5424
    have le : ∀ b, B b ≤ aux_sym_1727 (aux_sym_1727 B) b := fun b => (h₀.aux_sym_5424 b).trans (h₁.aux_sym_5424 b)
    generalize aux_sym_1727 (aux_sym_1727 B) = H at h₂ L₁ le hG
    have lt := h₂.aux_sym_117 (g + M + s₀)
    have hrel : matrixComplexDef_8 g M (H (g + M + s₀)) := aux_lem_17932 ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.aux_sym_117 (H (g + M + s₀))
    have lt₂ := h₂.aux_sym_117 (H (H (g + M + s₀)))
    have h_step_25201 := h₂.aux_sym_117 (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := aux_lem_17972 aux_lem_28902 _ _ L₁ t₁ g M _ h_step_21305 (by omega)
      (aux_lem_13893 _ _ L₁ g M _ h_step_21305 (by omega) hrel)
    refine ⟨_, by omega, ?_, aux_lem_29766 _ _ L₁ t₁ (aux_decl_605 _ _ L₀ t₀) g M _ P h_step_21305 hP⟩
    refine le_trans (h₂.aux_sym_3857 (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.aux_sym_1554 (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(aux_lem_18891 g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((aux_lem_18891 g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def auxDef_3827 (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := aux_decl_928 aux_sym_7512 (fun g n => 4 * auxDef_1091 g (n + 1)) M₃

theorem aux_lem_2249 {B : ℕ → ℕ} (hB : AuxNs4698 B) (S : AuxNs5867) {M₃ : ℕ → ℕ → ℕ} (hA : auxDef_125 M₃) :
    numberFieldMatrixFinrankDef_2 (auxDef_3827 M₃) fun g n M d => aux_sym_1727^[6] (aux_sym_1727^[3] B) (g + n + M + d) :=
  aux_lem_3232 S (hB.good.aux_sym_9103 3) (aux_sym_5867 hB hA)

end aux_sym_5167.AuxNs2305.AuxNs2522
