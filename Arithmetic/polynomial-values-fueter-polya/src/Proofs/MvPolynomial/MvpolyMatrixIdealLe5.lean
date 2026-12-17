module
public import Proofs.General.AuxLemmas1254
public import Proofs.MvPolynomial.MvpolyPolyIdealEq18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial

theorem ideal_le_lem_43 {H : aux_sym_3199} (hH : H ≠ 0) :
    ringKrullDim (aux_sym_3199 ⧸ Ideal.span ({H} : Set aux_sym_3199)) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hH)
  rw [aux_sym_5167.AuxNs6785.AuxStruct209.AuxNs2710.mvpoly_eq_lem_69] at h
  generalize ringKrullDim (aux_sym_3199 ⧸ Ideal.span ({H} : Set aux_sym_3199)) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

theorem aux_lem_15638 : auxDef_5396 := by
  intro K hK H ε hH hε
  set n := max 2 (max H.totalDegree ⌈1 / ε⌉₊) with hn
  refine ⟨K n, fun Y hY T hT => ?_⟩
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun z => ![z.1, z.2]
  have hf : Function.Injective f := by
    intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  have aux_sym_8921 : ∀ F ∈ ({H} : Set aux_sym_3199), F.totalDegree ≤ n := by
    intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    omega
  have key := hK n 2 (by omega) Y hY {H} (T.map ⟨f, hf⟩) aux_sym_8921
    (ideal_le_lem_43 hH) (by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨hs, h0, hnot⟩ := hT z hz
      have aux_sym_2965 : 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)| ≤ Y := hs
      refine ⟨fun i => ?_, fun F hF => ?_, ?_⟩
      · fin_cases i
        · simp [f]
          linarith [abs_nonneg (z.2 : ℝ)]
        · simp [f]
          linarith [abs_nonneg (z.1 : ℝ)]
      · rw [Set.mem_singleton_iff] at hF
        subst hF
        have aux_sym_2202 : (fun i => (((f z) i : ℤ) : ℚ)) = ![(z.1 : ℚ), (z.2 : ℚ)] := by
          funext i
          fin_cases i <;> rfl
        simp only [Function.Embedding.coeFn_mk]
        rw [aux_sym_2202]
        exact h0
      · rintro ⟨p, ⟨i, hi⟩, hp0, h_step_27425⟩
        apply hnot
        refine ⟨p 0, p 1, ?_, by simpa [f] using hp0 0, by simpa [f] using hp0 1, ?_⟩
        · fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        · have hp : ![p 0, p 1] = p := by
            funext i
            fin_cases i <;> rfl
          rw [hp]
          exact h_step_27425 H rfl)
  rw [Finset.card_map] at key
  have hε' : (1 / (n + 1 : ℝ)) ≤ ε := by
    have h1 : 1 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  calc (T.card : ℝ) ≤ K n * Y ^ (1 / (n + 1) : ℝ) := by exact_mod_cast key
    _ ≤ K n * Y ^ ε := by
      gcongr

end aux_sym_5167.AuxNs288.AuxNs4518
