module

public import Proofs.Measure.MeasureGaloisNumberField202
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureGaloisNumberFieldLe261

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs68
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205.MeasureGaloisNs9

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L)

theorem alg_hom_zmod_exists_lem_7 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : aux_sym_1797 → aux_sym_8728 w.D q} {Y : aux_sym_1797 → aux_sym_8728 w.D q'}
    (hXY : AuxNs2909 (aux_sym_352 X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.algHomDef_175 1 X, w.algHomDef_175 1 Y] := by
  classical
  let aux_sym_9137 : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (aux_sym_9137 α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => aux_sym_8728 w.D (aux_sym_9137 α)).symm
  let aux_sym_10491 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_9137 α) := fun α o => e (X o, Y o) α
  have h_step_35875 : AuxNs2909 fun o α => aux_sym_10491 α o := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hXY e
  have hQf : ∀ α, Q ≤ aux_sym_9137 α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 hP n (ν := Fin 2) (q := aux_sym_9137) Q hPQ hQf aux_sym_10491 h_step_35875
  refine ⟨E, ?_⟩
  have hV : (fun α => w.algHomDef_175 1 (aux_sym_10491 α)) = ![w.algHomDef_175 1 X, w.algHomDef_175 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem of_alg_hom_zmod_lem_9 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V W V' : aux_sym_1797 → 𝓞 L}
    (hE : w.algHomZmodDef_5 P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : aux_sym_297 (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.algHomZmodDef_5 P n (δ + 2 * ε) (algHomZmodDef_4 (w.aux_sym_3555 P n s) E) ![V', W] := by
  classical
  unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomZmodDef_5 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.aux_sym_3555 P n s)
        invFun := F (-w.aux_sym_3555 P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.aux_sym_3555 P n s) e }
    have hU' : AuxNs2909 (fun o i => E i o) := by convert hU
    convert aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hU' eqv
    rfl
  · have h_step_52148 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | algHomZmodDef_4 (w.aux_sym_3555 P n s) E (0, τ') o ≠ w.aux_sym_3555 P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.aux_sym_3555 P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.aux_sym_3555 P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, aux_sym_10544⟩ := hn
        simp only [algHomZmodDef_4, if_true]
        rw [e0, e1, aux_sym_10544, smul_add, smul_mul', h_step_52148, map_add, w.aux_eq_lem_5339 hP]
      calc aux_sym_297 (fun o => algHomZmodDef_4 (w.aux_sym_3555 P n s) E (0, τ') o ≠ w.aux_sym_3555 P n (τ' • V' o))
          ≤ aux_sym_7730.real (({o | E (0, τ') o ≠ w.aux_sym_3555 P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.aux_sym_3555 P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have h_step_45126 : ∀ o, algHomZmodDef_4 (w.aux_sym_3555 P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [algHomZmodDef_4, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [h_step_45126]
      linarith

end aux_sym_10207.AuxNs205.MeasureGaloisNs68
