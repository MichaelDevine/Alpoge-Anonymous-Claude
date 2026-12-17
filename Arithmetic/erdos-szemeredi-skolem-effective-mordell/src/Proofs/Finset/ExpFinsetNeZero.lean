module

public import Proofs.Finset.FinsetMod16

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216.AuxStruct10
open AuxNs289 aux_sym_6343

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : AuxStruct10 P Z Ω)

theorem aux_lem_27574 : ∃ ψ : aux_decl_822 ℚ (P ⊕ Z) → ℝ, aux_sym_5458 ψ ∧ (∀ W : aux_decl_822 ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : AuxNs835 P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (aux_sym_5630 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : aux_decl_822 ℚ (P ⊕ Z), AuxNs3436 D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : aux_decl_822 ℚ (P ⊕ Z), aux_sym_4249.AuxNs451 U.f (1 * U).f := fun U =>
    aux_sym_4249.AuxNs451.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : aux_decl_822 ℚ (P ⊕ Z), aux_sym_4249.AuxNs451 (1 * U).f U.f := fun U =>
    aux_sym_4249.AuxNs451.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (aux_sym_699 (D := D)).aux_sym_251 aux_eq_lem_750
    {r | (∃ W : aux_decl_822 ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : AuxNs835 P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, aux_sym_5630 (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : aux_decl_822 ℚ (P ⊕ Z), AuxNs3436 D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact aux_le_lem_2977 (D.exp_eq_lem_96 hW ▸ Real.exp_pos _) fun r hr => (hr.aux_sym_81 (drop U)).aux_lem_11735 W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : aux_sym_4249.AuxNs451 (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          aux_sym_4249.AuxNs451.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.aux_lt_lem_933 _)]
        exact aux_le_lem_2977 (inv_pos.2 (D.aux_lt_lem_933 _)) fun r hr =>
          ((hr.aux_sym_81 (move.aux_sym_6806 (aux_sym_4249.AuxNs451.aux_sym_169 U.f))).aux_lem_30579 (aux_ne_zero_lem_129 hx _)).aux_sym_81 (pad U)
      · exact aux_le_lem_7335 fun r hr => aux_le_lem_5012 (AuxNs2080.aux_lem_32932 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem aux_le_lem_3282 : ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs462 D.O ∧ G.aux_sym_254 Sum.inl = D.F ∧ ∀ x, G.val x ≤ aux_sym_181 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, aux_sym_3024⟩ := D.aux_lem_27574
  obtain ⟨G, hG⟩ := AuxStruct18.log_eq_lem_22 hψ
  have hpos : ∀ x : AuxNs835 (P ⊕ Z), x.T ≠ 0 → 0 < ψ (aux_sym_5630 (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 hx x.y)
    one_pos.trans_le (hψ.aux_sym_95 _ t ht)
  have h_step_41509 : ∀ {Q : Type} (H : AuxStruct18 Q) (x : AuxNs835 Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (aux_sym_2072 T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.aux_sym_226 _ D.aux_lt_lem_180.le).val x ≤ aux_sym_181 D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (h_step_41509 _ x hx).trans_le (aux_le_lem_423 _ _ D.nonneg x)
    rw [AuxStruct18.aux_eq_lem_1466, hG, ← le_div_iff₀' D.aux_lt_lem_180, ← aux_eq_lem_11732, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (aux_ne_zero_lem_129 hx _)).trans_eq (D.exp_eq_lem_96 (aux_ne_zero_lem_129 hx _))
  refine ⟨G.aux_sym_226 _ D.aux_lt_lem_180.le, AuxStruct18.AuxNs462.aux_sym_226 (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    AuxStruct18.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.aux_eq_lem_7130 x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.aux_sym_10984 S y fun v => isEmptyElim v, G.aux_sym_10984 T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (aux_sym_2072 S y) hS) (aux_sym_3024 _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (h_step_41509 _ x hx).trans_le (AuxStruct18.aux_sym_189 _ x)
    show _ ≤ D.G * G.val (aux_sym_2072 x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.aux_lt_lem_180, Real.le_log_iff_exp_le (hpos (aux_sym_2072 x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end aux_sym_4249.AuxNs3216.AuxStruct10
