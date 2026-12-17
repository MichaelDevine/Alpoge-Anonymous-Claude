module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs5

private theorem card_lt_lem_26 (w : AuxNs1686 L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem card_lt_of_finset_sum_lem_2 (w : AuxNs1686 L) {ω : AuxNs26} (hω : w.AuxStruct101 ω) (f : aux_sym_360 L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, f q * w.logCardDef_9 q ≤ B) :
    ω.AuxNs6603 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.aux_sym_5458, f (w.auxDef_7721 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then f (w.auxDef_7721 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_lt_lem_26 w
  have hT := hB (ω.S.attach.image fun P => w.auxDef_7721 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : aux_sym_360 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.auxDef_7721 P.1 (hω P.2)) * w.logCardDef_9 (w.auxDef_7721 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), aux_sym_9833.Field.Ext.logCardDef_9, AuxNs1686.auxDef_7721]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem log_eq_lem_87 (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem number_field_le_lem_3 {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end GaloisNumberFieldNs5

open GaloisNumberFieldNs5 in
theorem dist_le_lem_247 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {k : ℕ} (E : w.AuxNs4061 k) (Q : ℕ) {M : ℝ}
    (hM : w.logSumDef_4 w.aux_sym_9065 E (Q + k) ≤ M) :
    ω.AuxNs6603 (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.aux_sym_5458, ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 (w.auxDef_7721 P hP) E' →
        dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).aux_sym_347 ((-((v : ℕ) : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 := by
  classical
  have h_step_10213 : (0 : ℝ) ≤ (E.aux_sym_5734 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.aux_sym_5734 : ℝ) + 1)) with h_step_23840
  have h_step_30515 : 0 < K := by rw [h_step_23840]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have h_step_34662 : 1 ≤ Hp := le_max_right _ _
  have hMb : w.logSumDef_4 w.aux_sym_9065 E Hp ≤ M := by
    have he : w.logSumDef_4 w.aux_sym_9065 E Hp = w.logSumDef_4 w.aux_sym_9065 E (Q + k) := by
      simp only [hHp, AuxStruct6.logSumDef_4, log_eq_lem_87]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have aux_sym_2202 : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have aux_sym_6589 := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast h_step_34662
  have key : ∀ o : Option (Fin k), ω.AuxNs6603 ((Fintype.card w.D : ℝ) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.aux_sym_5458, ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 (w.auxDef_7721 P hP) E' →
        dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).aux_sym_347 (((pt o : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, h_step_45179, h_step_40360, hdist⟩ := w.fld_2853.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      h_step_34662 (number_field_le_lem_3 (aux_sym_2202 o)) (number_field_le_lem_3 h1)
    have hm := card_lt_of_finset_sum_lem_2 w hω err h_step_45179 h_step_30515 fun T => (h_step_40360 T).trans hMb
    refine AuxNs26.AuxNs6603.mono ω hm (le_of_eq ?_) ?_
    · rw [h_step_23840]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.fld_258
      have h4 : (4 * ((E.aux_sym_5734 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' h_step_42058
      have aux_sym_8036 : ((w.auxDef_7721 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.auxDef_7721 P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.auxDef_7721 P hSp) E' h_step_42058 aux_sym_8036
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have aux_sym_514 : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.auxDef_7721 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : aux_sym_7243 P) := map_intCast _ _
      have aux_sym_3241 : (w.auxDef_7721 P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : aux_sym_7243 P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, aux_sym_514, hi1, aux_sym_3241] at h2
      have h_step_23599 : w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.auxDef_6224 (w.auxDef_7721 P hSp) (E.aux_sym_228.aux_sym_347 (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [AuxNs1686.aux_sym_27, dif_pos hSp]
        rfl
      rw [h_step_23599]
      have hlt : 4 * (E.aux_sym_5734 : ℝ) * err (w.auxDef_7721 P hSp) < 1 := by
        have hP' := hP hSp
        have h_step_48525 : 4 * (E.aux_sym_5734 : ℝ) * err (w.auxDef_7721 P hSp) ≤ 4 * (E.aux_sym_5734 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.aux_sym_5734 : ℝ) * K < 1 := by
          rw [h_step_23840]
          have hpos : (0 : ℝ) < 4 * ((E.aux_sym_5734 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.auxDef_6224 (w.auxDef_7721 P hSp) (E.aux_sym_228.aux_sym_347 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).aux_sym_347 (((pt o : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine AuxNs26.AuxNs6603.mono ω aux_sym_3246 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' h_step_42058
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' h_step_42058
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' h_step_42058

end aux_sym_9833.Field.AuxNs305
