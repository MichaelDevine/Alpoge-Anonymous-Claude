module

public import Proofs.Finset.FinsetMod38

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216.AuxStruct10
open AuxNs289 aux_sym_6343

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : AuxStruct10 P Z Ω)

private theorem aux_ne_zero_lem_164 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : aux_sym_4249.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [aux_sym_4249.push] using congrFun e fun _ => t)

theorem aux_lem_27574 : ∃ ψ : aux_decl_822 ℚ (P ⊕ Z) → ℝ, aux_sym_5458 ψ ∧
    (∀ W : aux_decl_822 ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : AuxNs835 P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (aux_sym_5630 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : aux_decl_822 ℚ (P ⊕ Z), AuxNs3436 D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (aux_sym_699 (D := D)).aux_sym_251 (aux_eq_lem_750 (D := D))
    ({r | ∃ W : aux_decl_822 ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : AuxNs835 P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, aux_sym_5630 (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : aux_decl_822 ℚ (P ⊕ Z), AuxNs3436 D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact aux_le_lem_2977 (by rw [AuxStruct10.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.aux_sym_81 (AuxNs451.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).aux_lem_11735 W.f
    · rw [← le_inv_mul_iff₀ (D.aux_lt_lem_933 _)]
      exact aux_le_lem_2977 (inv_pos.2 (D.aux_lt_lem_933 _)) fun r h =>
        (AuxNs2080.aux_lem_30579 (aux_ne_zero_lem_164 x.y hx) (h.aux_sym_81 (AuxNs451.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).aux_sym_81
            (AuxNs451.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact aux_le_lem_2977 one_pos fun r h => by rw [one_mul]; exact h.aux_lem_32932 hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, AuxStruct10.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem aux_le_lem_3282 : ∃ G : AuxStruct18 (P ⊕ Z), G.AuxNs462 D.O ∧ G.aux_sym_254 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ aux_sym_181 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, aux_sym_3024⟩ := D.aux_lem_27574
  obtain ⟨F, h_step_33782⟩ := AuxStruct18.log_eq_lem_22 hψ
  have up : ∀ x : AuxNs835 (P ⊕ Z), D.G * F.val x ≤ aux_sym_181 D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (aux_le_lem_423 _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_164 y hT)
    have h2 := hu (aux_sym_5630 (push y T)) (aux_ne_zero_lem_164 y hT)
    rw [AuxStruct10.u, if_neg (aux_ne_zero_lem_164 y hT)] at h2
    rw [h_step_33782, ← aux_eq_lem_11732]
    exact (le_div_iff₀' D.aux_lt_lem_180).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.aux_sym_95 _ t ht))).2 h2)
  refine ⟨F.aux_sym_226 D.G D.aux_lt_lem_180.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.aux_lt_lem_180.le
    cases isEmpty_or_nonempty V
    · rw [F.aux_sym_10984 S y fun u => isEmptyElim u, F.aux_sym_10984 T y fun u => isEmptyElim u]
    rw [h_step_33782, h_step_33782]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_164 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.aux_sym_95 _ t ht)) (aux_sym_3024 _ _ (h.push y))
  have ext : ∀ A B : AuxStruct18 P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.aux_eq_lem_7130 x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.aux_lt_lem_180.le (F.aux_sym_189 _))
  have h_step_5607 := hF (aux_sym_2072 T y) hT
  show _ ≤ D.G * F.val (aux_sym_2072 T (Sum.inl ∘ y))
  rw [h_step_33782, ← div_le_iff₀' D.aux_lt_lem_180, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h_step_5607)]
  exact h_step_5607

end aux_sym_4249.AuxNs3216.AuxStruct10
