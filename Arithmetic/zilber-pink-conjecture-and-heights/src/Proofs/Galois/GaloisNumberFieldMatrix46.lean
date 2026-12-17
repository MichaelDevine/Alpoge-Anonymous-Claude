module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField380
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureIntegralPolyEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def logSumDef_7 (w : AuxNs1686 L) {k : ℕ} (E : w.AuxNs4061 k) : ℝ :=
  2 * E.aux_sym_5734 * (∑ v, w.aux_decl_136 (E.z v) + w.aux_sym_9065 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))

private theorem aux_ne_zero_lem_515 {K : Type} [Field K] (s : OnePoint K) : aux_sym_10033.aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [aux_sym_10033.aux_sym_283]
  | coe a => simp [aux_sym_10033.aux_sym_283]

private theorem aux_ne_zero_lem_278 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (aux_sym_10033.aux_sym_283 s).1 * (aux_sym_10033.aux_sym_283 t).2 - (aux_sym_10033.aux_sym_283 s).2 * (aux_sym_10033.aux_sym_283 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [aux_sym_10033.aux_sym_283]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [aux_sym_10033.aux_sym_283]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [aux_sym_10033.aux_sym_283, sub_eq_zero] using hab

private theorem aux_lem_31450 (w : AuxNs1686 L) {k : ℕ} (E : w.AuxNs4061 k) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458)
    (nd : Fin k → OnePoint (aux_sym_7243 P)) (hnd : Function.Injective nd)
    (aux_sym_10077 : ∀ v, matrixRingHomDef_4 (w.ι P hP) (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.aux_sym_9587 v 0 0 * E.aux_sym_9587 v' 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have aux_sym_6395 : w.ι P hP (E.aux_sym_9587 v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at aux_sym_6395
  have hx := aux_sym_10077 v
  have hy := aux_sym_10077 v'
  simp only [matrixRingHomDef_4] at hx hy
  set a0 : aux_sym_7243 P := w.ι P hP (E.aux_sym_9587 v 0 0)
  set a1 : aux_sym_7243 P := w.ι P hP (E.aux_sym_9587 v 0 1)
  set aux_sym_3389 : aux_sym_7243 P := w.ι P hP (E.aux_sym_9587 v' 0 0)
  set aux_sym_8407 : aux_sym_7243 P := w.ι P hP (E.aux_sym_9587 v' 0 1)
  set x := aux_sym_10033.aux_sym_283 (nd v)
  set y := aux_sym_10033.aux_sym_283 (nd v')
  have hb : aux_sym_3389 ≠ 0 ∨ aux_sym_8407 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_step_54001 : w.ι P hP (E.aux_sym_9587 v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at h_step_54001
    have e0 : w.ι P hP (E.aux_sym_9587 v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.aux_sym_9587 v' 0 1) = 0 := hcon.2
    rw [e0, e1] at h_step_54001
    simp at h_step_54001
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : aux_sym_3389 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : aux_sym_8407 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := aux_ne_zero_lem_278 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have aux_sym_4153 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, aux_sym_4153] at aux_sym_6395
  simp at aux_sym_6395

open Classical in
theorem finset_ne_zero_lem_10 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {k : ℕ} (E : w.AuxNs4061 k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (nd : Fin k → OnePoint (aux_sym_7243 P)), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.aux_sym_27 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : L × L), p ≠ 0 →
        aux_sym_2804 ((E.h w.W.mass).aux_sym_347 p) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.AuxNs6603 (2 * (Fintype.card w.D : ℝ) * logSumDef_7 w E / ω.Λ) fun P => ∀ hP : P ∈ w.aux_sym_5458,
      ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.aux_sym_27 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : L × L), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ aux_sym_2804 ((E.h w.W.mass).aux_sym_347 p) ^ 2 + 1 := by
  obtain ⟨aux_sym_3986, h_step_10247, hsum, h_step_23599⟩ := w.fld_2853.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (nd : Fin k → OnePoint (aux_sym_7243 P)), Function.Injective nd →
      (∀ v, matrixRingHomDef_4 (w.ι P hP) (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.aux_sym_27 P (E.z v)) → ∀ (s : OnePoint (aux_sym_7243 P)) (p : L × L), p ≠ 0 →
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          aux_sym_2804 ((E.h w.W.mass).aux_sym_347 p) ^ 2 + 2 * aux_sym_3986 (w.auxDef_7721 P hP) := by
    intro P hP nd hnd aux_sym_10077 z hz s p hp
    let pr := w.auxDef_7721 P hP
    let E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k :=
      { g := fun v => (E.aux_sym_9587 v).map (w.ι P hP)
        det := fun v => by rw [det_eq_of_matrix_ring_hom_lem_2 _ _ (E.one v)]; exact one_ne_zero
        aux_sym_6434 := fun v v' hvv' => of_ring_hom_lem_89 _ (aux_lem_31450 w E P hP nd hnd aux_sym_10077 hvv')
        z := fun v => w.auxDef_6224 pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.aux_sym_4429 hP]; exact w.aux_lem_27502 hP (E.int v) }
    have h_step_42058 : E.AuxNs3959 pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s = E'.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s) := by
      refine aux_eq_lem_16461 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := aux_sym_10077 v
        simp only [matrixRingHomDef_4] at this
        simp only [aux_sym_10033.AuxStruct29.aux_sym_378, E', Matrix.map_apply]
        exact this
      · intro v
        show w.auxDef_6224 pr (E.z v) = z (nd v)
        rw [hz v, w.aux_sym_4429 hP]
    rw [h1]
    exact (h_step_23599 pr E' h_step_42058).1 p (aux_sym_10033.aux_sym_283 s) hp (aux_ne_zero_lem_515 s)
  refine ⟨fun P hP nd hnd aux_sym_10077 z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd aux_sym_10077 z hz s p hp]
    linarith [h_step_10247 (w.auxDef_7721 P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then aux_sym_3986 (w.auxDef_7721 P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact h_step_10247 _
      · exact le_rfl
    set aux_sym_4684 : ℝ := (Fintype.card w.D : ℝ) with h_step_12493
    have h_step_2441 : ∑ P ∈ ω.S, g P * Real.log P ≤ aux_sym_4684 * logSumDef_7 w E := by
      let pa : ω.S → aux_sym_360 L := fun P => w.auxDef_7721 P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have h_step_2030 : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = aux_sym_4684 * (aux_sym_3986 (pa P) * w.logCardDef_9 (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 P.2)
        have h_step_10968 : aux_sym_4684 ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [h_step_12493]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = aux_sym_4684 * (a * (l / aux_sym_4684)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, aux_sym_4684 * (aux_sym_3986 (pa P) * w.logCardDef_9 (pa P)) := Finset.sum_congr rfl h_step_2030
        _ = aux_sym_4684 * ∑ r ∈ ω.S.attach.image pa, aux_sym_3986 r * w.logCardDef_9 r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ aux_sym_4684 * logSumDef_7 w E := by
            have h_step_10968 : 0 ≤ aux_sym_4684 := by rw [h_step_12493]; positivity
            gcongr
            exact hsum _
    refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω g hg0 (K := 1 / 2) (by norm_num) h_step_2441)
      (le_of_eq (by ring)) ?_
    intro P _ h_step_12339 hP nd hnd aux_sym_10077 z hz s p hp
    have hlt : aux_sym_3986 (w.auxDef_7721 P hP) < 1 / 2 := by
      have := h_step_12339
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd aux_sym_10077 z hz s p hp]
    linarith

end aux_sym_9833.Field.AuxNs305
