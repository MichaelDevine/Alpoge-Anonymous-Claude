module
public import Proofs.Measure.MeasureZmodNnrealEq10
public import Proofs.Measure.MeasureLogNnrealLe2
public import Proofs.Measure.MeasureZmodNnrealLe4
public import Proofs.Measure.MeasureNnrealFinsetEqZero
public import Proofs.Measure.MeasureLogNnrealLe6
public import Proofs.Measure.MeasureZmodNnrealLe10
public import Proofs.Measure.MeasureZmodNnreal25
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs33

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

theorem dist_log_le_lem_39 {K : Type} [Field K] (W : AuxStruct53 K) {Pl h_step_43816 σ : Type} [Fintype Pl]
    [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {aux_sym_8064 T : ℝ} (aux_sym_5952 : 2 ≤ aux_sym_8064) (hT : 100 ≤ T) (aux_sym_3898 : auxDef_2464 e N (|u| * aux_sym_8064) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h : AuxNs2909 (aux_sym_352 B' Z)) :
    dist (aux_sym_9505 W (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')))
      (aux_sym_9505 W (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z))) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := aux_sym_3898 π
    have aux_sym_6804 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * aux_sym_8064 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha aux_sym_6804)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_step_3798 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_step_44833 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have aux_sym_6804 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left h_step_44833 aux_sym_6804
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.aux_sym_4519 u (zmodDef_292 b z) (e.up π) =
      e.aux_sym_4519 u b (e.up π) +
        (((if auxDef_12370 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if auxDef_11651 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.aux_sym_4519 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.aux_sym_4519 u (zmodDef_292 b z) (e.up π) = zmodDef_64 e u b z (e.up π) +
        (((e.aux_sym_4519 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [zmodDef_64, sub_add_cancel]
    rw [h1, zmod_eq_lem_167 e u b z π (hu π) (h_step_3798 _), e.zmod_eq_lem_116 u b π]
  have aux_sym_4918 : ∀ (b : Box Q) (z : Box N) (π : Pl), e.aux_sym_4519 u b (e.up π) =
      e.aux_sym_4519 u (zmodDef_292 b z) (e.up π) -
        (((if auxDef_12370 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if auxDef_11651 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.aux_sym_4519 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have h_step_2861 : Loc (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) :=
    hloc fun p => ((fun π => e.aux_sym_4519 u p.2 (e.up π)), fun π => e.aux_sym_4519 u p.1 (e.up π))
  have h_step_43425 : Loc (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z)) :=
    hloc fun p => ((fun π => e.aux_sym_4519 u (zmodDef_292 p.1 p.2) (e.up π)), fun π => e.aux_sym_4519 u p.2 (e.up π))
  have h_step_43881 : Loc (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) :=
    hloc fun p π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)
  have h1 : H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o))
      (zmodDef_281 e u Z))) - H (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) ≤
      H (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) := by
    have hm := aux_le_lem_9674 (hloc fun p => (((fun π => e.aux_sym_4519 u p.2 (e.up π)), fun π => e.aux_sym_4519 u p.1 (e.up π)),
        fun π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)))
      (Z' := aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o))
        (zmodDef_281 e u Z))) (by
        intro x y hxy
        simp only [aux_sym_352, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : auxDef_12370 e u (Z x) π = auxDef_12370 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : auxDef_11651 e (B' x) (Z x) π = auxDef_11651 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.aux_sym_4519 u (Z x) (e.up π) = e.aux_sym_4519 u (Z y) (e.up π) := congrFun hs π
        have ht' : e.aux_sym_4519 u (B' x) (e.up π) = e.aux_sym_4519 u (B' y) (e.up π) := congrFun ht π
        simp only [zmodDef_281]
        rw [key, key, hw, hc, hs', ht'])
    have hp := aux_le_lem_268 h_step_2861 h_step_43881
    have hm' : H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z))) ≤
        H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o))
      (zmodDef_281 e u Z))) - H (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z)) ≤
      H (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) := by
    have hm := aux_le_lem_9674 (hloc fun p => (((fun π => e.aux_sym_4519 u (zmodDef_292 p.1 p.2) (e.up π)),
        fun π => e.aux_sym_4519 u p.2 (e.up π)), fun π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)))
      (Z' := aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o))
        (zmodDef_281 e u Z))) (by
        intro x y hxy
        simp only [aux_sym_352, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : auxDef_12370 e u (Z x) π = auxDef_12370 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : auxDef_11651 e (B' x) (Z x) π = auxDef_11651 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.aux_sym_4519 u (Z x) (e.up π) = e.aux_sym_4519 u (Z y) (e.up π) := congrFun hs π
        have ha' : e.aux_sym_4519 u (zmodDef_292 (B' x) (Z x)) (e.up π) = e.aux_sym_4519 u (zmodDef_292 (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [zmodDef_281]
        rw [aux_sym_4918 (B' x) (Z x), aux_sym_4918 (B' y) (Z y), hw, hc, hs', ha'])
    have hp := aux_le_lem_268 h_step_43425 h_step_43881
    have hm' : H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u Z) (zmodDef_281 e u B')) (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z))) ≤
        H (aux_sym_352 (aux_sym_352 (zmodDef_281 e u fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e u Z)) (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π))) := hm
    linarith
  have h_step_35628 : (0 : ℝ) < aux_sym_8064 := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_53116 : 1 / aux_sym_8064 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) aux_sym_5952
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have h_step_21241 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_step_21241
  have h_step_46747 : ∀ π : Pl, H (fun o => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) ≤
      (1 / aux_sym_8064) * Real.log (1 / (1 / aux_sym_8064)) + 2 * (1 / aux_sym_8064) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := log_le_lem_729 (hloc fun p => auxDef_12370 e u p.2 π) (aux_le_lem_7149 e u h.snd h_step_35628 aux_sym_3898 π) h_step_53116
    have hc := log_le_lem_729 (hloc fun p => auxDef_11651 e p.1 p.2 π) (aux_le_lem_10659 e h aux_sym_4786 hQ π) hpT
    have hp := aux_le_lem_268 (hloc fun p => auxDef_12370 e u p.2 π) (hloc fun p => auxDef_11651 e p.1 p.2 π)
    simp only [aux_sym_352] at hp
    linarith
  have hΛ := sum_le_lem_423 (fun (π : Pl) o => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π))
    (fun π => hloc fun p => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => h_step_46747 π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h_step_31127 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [aux_sym_6449.up] using hab
  have hnum := log_le_lem_555 aux_sym_5952 hT (Nat.cast_nonneg _) h_step_31127 (hΛ.trans hsum)
  have hd := dist_le_lem_249 (W := W) h_step_2861 h_step_43425
  have hs1 := Real.sqrt_le_sqrt h1
  have aux_sym_4074 := Real.sqrt_le_sqrt h2
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs33
