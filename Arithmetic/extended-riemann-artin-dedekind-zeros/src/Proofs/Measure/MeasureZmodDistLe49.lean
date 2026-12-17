module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodNnreal25
public import Proofs.Measure.MeasureZmodNnrealEq10
public import Proofs.Measure.MeasureZmodNnrealLe10
public import Proofs.Measure.MeasureZmodNnrealLe4
public import Proofs.Measure.MeasureNnrealFinsetEqZero
public import Proofs.Measure.MeasureLogNnrealLe2
public import Proofs.Measure.MeasureLogNnrealLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.MeasureZmodNs42

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

theorem dist_log_le_lem_29 (w : aux_sym_9833.AuxNs1686) {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {aux_sym_8064 T : ℝ} (aux_sym_5952 : 2 ≤ aux_sym_8064) (hT : 100 ≤ T) (aux_sym_3898 : auxDef_2464 e N (|u| * aux_sym_8064) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h : AuxNs2909 (aux_sym_352 B' Z)) :
    ∃ B : aux_sym_1797 → Box Q, AuxNs2909 (aux_sym_352 B fun o => e.aux_sym_4519 u (Z o)) ∧
      (∀ o, e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) = zmodDef_292 (B o) (e.aux_sym_4519 u (Z o))) ∧
      dist (aux_sym_9505 w.A.toAuxStruct53 B') (aux_sym_9505 w.A.toAuxStruct53 B) ≤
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
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_step_3798 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_step_44833 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have aux_sym_6804 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have h_step_13830 : ∀ π, ¬ e.auxDef_12998 (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [aux_sym_6449.up, aux_sym_6449.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), zmodDef_64 e u b z = zmodDef_64 e u b' z' →
      (∀ π, auxDef_12370 e u z π = auxDef_12370 e u z' π) → (∀ π, auxDef_11651 e b z π = auxDef_11651 e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [aux_eq_lem_4523 e u b z _ (h_step_13830 π), aux_eq_lem_4523 e u b' z' _ (h_step_13830 π)] at this
    funext α
    by_cases hα : e.auxDef_12998 α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [zmod_eq_lem_167 e u b z π (hu π) (h_step_3798 _), zmod_eq_lem_167 e u b' z' π (hu π) (h_step_3798 _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [aux_eq_lem_4523 e u b z _ hα, aux_eq_lem_4523 e u b' z' _ hα] at this
  have h_step_17912 : ∀ (b : Box Q) (z z' : Box N), (∀ π, auxDef_12370 e u z π = auxDef_12370 e u z' π) →
      (∀ π, auxDef_11651 e b z π = auxDef_11651 e b z' π) → zmodDef_64 e u b z = zmodDef_64 e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.auxDef_12998 α
    · obtain ⟨π, rfl⟩ := hα
      rw [zmod_eq_lem_167 e u b z π (hu π) (h_step_3798 _), zmod_eq_lem_167 e u b z' π (hu π) (h_step_3798 _), hw π, hc π]
    · rw [aux_eq_lem_4523 e u b z _ hα, aux_eq_lem_4523 e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.aux_sym_4519 u)).trans
      (Equiv.subRight (fun α => (((e.aux_sym_4519 u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = zmodDef_64 e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.aux_sym_4519 u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => zmodDef_64 e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (aux_lem_18682 Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [zmodDef_292, zmodDef_64, sub_add_cancel]
  have h_step_12120 : Loc B' := hloc Prod.fst
  have h_step_15695 : Loc (fun o => zmodDef_64 e u (B' o) (Z o)) := hloc fun p => zmodDef_64 e u p.1 p.2
  have h_step_43881 : Loc (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) :=
    hloc fun p π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)
  have h1 : H (aux_sym_352 B' fun o => zmodDef_64 e u (B' o) (Z o)) - H (fun o => zmodDef_64 e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) := by
    have hm := aux_le_lem_9674 (hloc fun p => (zmodDef_64 e u p.1 p.2, fun π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)))
      (Z' := aux_sym_352 B' fun o => zmodDef_64 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [aux_sym_352, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := aux_le_lem_268 h_step_15695 h_step_43881
    simp only [aux_sym_352] at hm hp ⊢
    linarith
  have h2 : H (aux_sym_352 B' fun o => zmodDef_64 e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (auxDef_12370 e u (Z o) π, auxDef_11651 e (B' o) (Z o) π)) := by
    have hm := aux_le_lem_9674 (hloc fun p => (p.1, fun π => (auxDef_12370 e u p.2 π, auxDef_11651 e p.1 p.2 π)))
      (Z' := aux_sym_352 B' fun o => zmodDef_64 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [aux_sym_352, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, auxDef_12370 e u (Z x) π = auxDef_12370 e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, auxDef_11651 e (B' y) (Z x) π = auxDef_11651 e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact h_step_17912 _ _ _ hw hc)
    have hp := aux_le_lem_268 h_step_12120 h_step_43881
    simp only [aux_sym_352] at hm hp ⊢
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
  have hd := dist_le_lem_249 (W := w.A.toAuxStruct53) h_step_12120 h_step_15695
  have hs1 := Real.sqrt_le_sqrt h1
  have aux_sym_4074 := Real.sqrt_le_sqrt h2
  linarith

end aux_sym_10207.AuxNs124.AuxNs5405.MeasureZmodNs42
