import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly71

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_3431 (k : AuxStruct41) (no : auxDef_12150) (aux_sym_8905 : derivationLinearMapDef_4) (lc : linearMapDef_18) (fb : derivationLinearMapAlgHomDef) (ce : auxDef_3403) (aux_sym_5344 : auxDef_10533)
    (ta : AuxNs332) (aux_sym_2926 : derivationAlgHomDef_22) (aux_sym_2231 : aux_sym_116) : AuxStruct92 := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ aux_sym_2928 Ω F := hD.aux_sym_2928 ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := aux_sym_8905 Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := aux_sym_2926 L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.aux_sym_5702 ≤ aux_sym_181 fun β : aux_sym_3292 L t => D.aux_sym_373.iInfDef_3 J (aux_sym_7835 β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : aux_sym_352 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * aux_sym_352 D.X D.b (D.u a) η := by
        simp only [aux_sym_352, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * aux_sym_308 (aux_sym_7835 β.1) D.aux_sym_373.b D.aux_sym_373.u S.r) (⨅ ν, D.aux_sym_373.aux_sym_2008 J (aux_sym_7835 β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.aux_sym_2928] at this
        rw [aux_sym_25.iInfDef_3, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.aux_sym_373.aux_sym_2008 J (aux_sym_7835 β.1) ν)
        have := hB.char
        have hu : aux_sym_7835 β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [eq_of_valuation_nnreal_lem_22, this]
        obtain ⟨c1, c2, aux_sym_10146, -⟩ := ce S Ω F D hD (aux_sym_7835 β.1) (of_valuation_nnreal_lem_2 _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := aux_sym_5344 S Ω F D hD (aux_sym_7835 β.1) ν κ.ν κ.m
        rw [aux_sym_25.iInfDef_3, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.aux_sym_2928 S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (aux_sym_10146 _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := aux_sym_2231 L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.aux_sym_3124.2.1) (hC ▸ hD.aux_sym_7090.2.1) (hC ▸ hD.basis.1) (k.aux_sym_6983 L Ω F t hB hg C _ hm).1
    (fun β => D.aux_sym_373.aux_sym_10069 (aux_sym_7835 β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, aux_sym_6544, -⟩ := no L Ω F t hB hg C
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_2231 L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.aux_sym_3124.2.2) (hC ▸ hD.aux_sym_7090.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.aux_sym_373.logDef_53 (aux_sym_7835 β.1)) fun β => by rw [hC]; rfl
  have mu := (k.fld_1364 L Ω F t hB hg C).2.2 _ hm
  have aux_sym_2765 := k.fld_761.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : AuxNs46 (x • fun β : aux_sym_3292 L t => D.aux_sym_373.iInfDef_3 J (aux_sym_7835 β.1)) := aux_sym_2765.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : AuxNs46 ((-1 : ℝ) • fun β : aux_sym_3292 L t => D.aux_sym_373.logDef_53 (aux_sym_7835 β.1)) :=
    aux_sym_2765.map₂ (fun a _ => -1 * a) _ _ (by simp) aux_sym_3055 aux_sym_3055
  have aux_sym_7098 : AuxNs46 ((x • fun β : aux_sym_3292 L t => D.aux_sym_373.iInfDef_3 J (aux_sym_7835 β.1)) + fun β => D.aux_sym_373.aux_sym_10069 (aux_sym_7835 β.1)) :=
    aux_sym_2765.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : aux_sym_3292 L t => D.aux_sym_373.auxDef_11054 J (aux_sym_7835 β.1)) = ((x • fun β : aux_sym_3292 L t => D.aux_sym_373.iInfDef_3 J (aux_sym_7835 β.1)) +
      fun β => D.aux_sym_373.aux_sym_10069 (aux_sym_7835 β.1)) + (-1 : ℝ) • fun β : aux_sym_3292 L t => D.aux_sym_373.logDef_53 (aux_sym_7835 β.1) := by
    funext β
    simp only [aux_sym_25.auxDef_11054, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, aux_sym_2765.fld_1035.add _ _ aux_sym_7098 s2, aux_sym_2765.fld_1035.add _ _ s1 v1, aux_sym_2765.fld_1035.smul _ _ hs, aux_sym_2765.fld_1035.smul _ _ aux_sym_3055, v2, aux_sym_2416, mu,
    Nat.cast_one, aux_sym_6544]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585
