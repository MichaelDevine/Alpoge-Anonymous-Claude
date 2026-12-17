module
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Measure.MeasureMatrixZmod29
public import Proofs.Measure.MeasureZmodDistLe73
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLogLe20
public import Proofs.Measure.MeasureZmodPrimeEq75
public import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
namespace AuxNs3554

theorem of_zmod_lem_208 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : σ → aux_sym_1797 → ZMod m}
    {V : σ → aux_sym_1797 → ℤ} (h : AuxNs1163 τ E V) (hτ : τ ≤ τ') : AuxNs1163 τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

theorem aux_eq_lem_417 {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

def zmodDef_158 {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

def zmodDef_219 {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]


theorem of_log_lem_22 (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {V : Fin 2 → aux_sym_1797 → ℤ}
    {q aux_sym_4240 : ℕ} [NeZero q] (hR : zmodDef_130 ω S n V q aux_sym_4240) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    nnrealDef_144 w ω S G n V := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_step_50477⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := id hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_17680 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_50900
  have hG : (100 : ℝ) ≤ G := hS.trans h_step_17680
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.aux_sym_7409
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have h_step_26138 : aux_sym_4240 ≠ 0 := by
    rintro rfl
    exact (h_step_50477 P₀ hP₀).1 (dvd_zero _)
  have h_step_55128 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have h_step_17861 : Loc (V 1) := by
    have hL := ((h_step_55128.aux_decl_574 g).aux_sym_352 h_step_55128).comp fun p : ℤ × ℤ => (p.1 - p.2) / (aux_sym_4240 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, aux_sym_352] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_step_26138)]
  have hloc : ∀ α, Loc (V α) := by
    intro α
    fin_cases α
    · exact h_step_55128
    · exact h_step_17861
  have hab : ∀ α, AuxNs5949 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have aux_sym_7917 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : AuxNs2219 ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, aux_sym_7917⟩, hcard, hn⟩
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := (h_step_50477 P hP).2
    exact ⟨E, hE⟩
  choose! E hE using h_step_9502
  have aux_sym_4717 := AuxNs1686.AuxNs3528.move hst hloc h g
  obtain ⟨y, f, hy, aux_sym_706, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, h_step_14392, h_step_52657, h_step_42015⟩ := aux_sym_4717
  have h_step_6520 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul w.aux_sym_8186 (1 / 2 : ℝ≥0)
  have h_step_39471 := hy₂.smul w.aux_sym_8186 (1 / 2 : ℝ≥0)
  rw [h_step_6520] at hyh h_step_39471
  have aux_sym_6639 : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have h_step_46178 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans h_step_50900
  have h_step_46660 : G ^ 10 ≤ ω.Λ := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, h_step_9658⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω (S := G) (δ := G⁻¹) hG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) h_step_46660 hyh h_step_39471
  have hb : AuxNs5949 n (nnrealDef_152 a c) := of_nnreal_lem_190 ha hc
  have h_step_23559 : ∀ m μ, ((nnrealDef_152 a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [nnrealDef_152, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have h_step_6903 : AuxNs5212 ω S n (fun _ => ![nnrealDef_152 a c, nnrealDef_152 a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact h_step_23559 m μ
  have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have hτ1 : 3 * aux_sym_358 S ≤ 1 := by
    have : aux_sym_358 S ≤ 1 / 100 := by
      unfold aux_sym_358
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have aux_sym_8491 : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_step_50900)
  have h_step_41736 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have h_step_42300 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.A.auxDef_6224 P z) (w.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] (E P)) ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP h_step_7754
    have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have h_step_11403 := hE P hP
    set E₀ := E P 0 with h_step_35869
    set E₁ := E P 1 with h_step_20940
    have h_step_55701 : E P = ![E₀, E₁] := aux_eq_lem_417 _
    have h_step_50981 : AuxNs2909 fun o α => ![E₀, E₁] α o := by rw [← h_step_55701]; exact h_step_11403.1
    have hunit : IsUnit ((aux_sym_4240 : ℕ) : ZMod ((P : ℕ) ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd P.2).2 (h_step_50477 P hP).1).symm
    set β := hunit.unit with h_step_28129
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = (aux_sym_4240 : ZMod ((P : ℕ) ^ n)) := hunit.unit_spec
    set h_step_21666 : aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with h_step_4528
    have d1 : dist (w.A.auxDef_6224 P y) (w.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) ≤ f P := by
      rw [zmod_eq_of_nnreal_lem_5 w h_step_7542 ha hc (fun m μ => hca m μ) h_step_50981 β 1, ← h_step_55701]
      exact hfy P hP (E P) h_step_11403
    set G' : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun α => aux_decl_574 g (E P α) with hG'
    have h_step_8612 : AuxNs1163 (aux_sym_358 S) G' (fun α => aux_decl_574 g (V α)) := of_zmod_lem_111 h_step_11403 hloc g
    have h_step_55257 := h_step_42015 P hP G' h_step_8612
    set F' : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := ![h_step_21666, fun o => -E₁ o] with hF'
    have h_step_33284 : AuxNs2909 fun o α => F' α o := by
      have h1 := h_step_50981.comp (aux_lem_18682 (zmodDef_158 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, aux_decl_574 g (V 0) o = V 0 o + (aux_sym_4240 : ℤ) * V 1 o := fun o => congrFun hg0 o
    have h_step_16328 : ∀ o, aux_decl_574 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, aux_sym_297 (fun o => G' α o ≠ F' α o) ≤ 3 * aux_sym_358 S := by
      have aux_sym_10642 := h_step_8612.2 0
      have hv1 := h_step_8612.2 1
      have he0 := h_step_11403.2 0
      have he1 := h_step_11403.2 1
      intro α
      fin_cases α
      · have hsub := (AuxNs4126.aux_le_lem_2945 (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ aux_sym_4713 _ (aux_decl_574 g (V 0)) o)
          (C := fun o => E P 0 o ≠ aux_sym_4713 _ (V 0) o ∨ E P 1 o ≠ aux_sym_4713 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [aux_sym_4713, hvm, hF', h_step_4528, Matrix.cons_val_zero] at h2 h3 ⊢
            rw [show E₀ o = _ from h2, show E₁ o = _ from h3, hβ]
            push_cast
            ring).trans (add_le_add le_rfl (AuxNs4126.aux_le_lem_2945 fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (AuxNs4126.aux_le_lem_2945 (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ aux_sym_4713 _ (aux_decl_574 g (V 1)) o)
          (C := fun o => E P 1 o ≠ aux_sym_4713 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [aux_sym_4713, h_step_16328, hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h3 ⊢
            rw [show E₁ o = _ from h3]
            push_cast
            ring)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have h_step_30959 : dist (w.aux_decl_413 P n ![a, c] G') (w.aux_decl_413 P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have h_step_660 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.dist_log_le_of_zmod_lem P hab aux_sym_7917 h_step_8612.1 h_step_33284 (τ' := 3 * aux_sym_358 S) (by linarith) hτ1 hpr
      have hk := aux_le_lem_2922 (τ' := 3 * aux_sym_358 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) h_step_660 (hn P hP)
      have hκ : 0 ≤ aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) ≤
          4 * S * S * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have h_step_6083 : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have h_step_8306 : w.aux_decl_413 P n ![a, c] F' = w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666] := by
      have hs := zmod_eq_of_nnreal_lem_5 w h_step_7542 ha hc (fun m μ => hca m μ) h_step_33284 β 1
      have h_step_55675 : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * h_step_21666 o) = E₀ := by
        funext o
        simp only [h_step_4528]
        ring
      rw [h_step_55675] at hs
      rw [hF', ← hs, eq_of_zmod_nnreal_lem_30 w h_step_7542]
    have d2 : dist (w.A.auxDef_6224 P y₂) (w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← h_step_8306]
      exact (dist_triangle _ _ _).trans (add_le_add h_step_55257 h_step_30959)
    have h_step_28441 : AuxNs2909 fun o α => ![E₀, h_step_21666] α o := by
      have h1 := h_step_50981.comp (aux_lem_18682 (zmodDef_219 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have h_step_47938 := nnreal_of_zmod_lem_6 w h_step_7542 ha hc h_step_28441
    have hT : w.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] (E P) =
        w.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] ![E₀, h_step_21666] := by
      rw [h_step_55701, zmod_eq_of_nnreal_lem_5 w h_step_7542 hb hb (fun _ _ => le_rfl) h_step_50981 β 1]
    rw [hT, ← h_step_47938]
    calc dist (w.A.auxDef_6224 P z) ((1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![a, c] ![E₀, h_step_21666] ⊞₂
          (1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])
        ≤ dist (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![a, c] ![E₀, h_step_21666] ⊞₂ (1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) +
          dist (w.A.auxDef_6224 P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])) :=
          add_le_add h_step_7754 (dist_lem_19 _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.A.auxDef_6224 P y) (w.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) +
          1 / 2 * dist (w.A.auxDef_6224 P y₂) (w.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])) := by
          rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_6520]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have h_step_10590 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := aux_sym_706 P
    have := h_step_14392 P
    positivity
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have h_step_10338 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.A.auxDef_6224 P z) (w.aux_decl_413 P n ((fun _ => ![nnrealDef_152 a c, nnrealDef_152 a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    AuxNs26.AuxNs6603.mono ω h_step_9658 aux_sym_8491 fun P hP h_step_7754 => key P hP h_step_7754.1
  have h_step_7746 : ∀ P ∈ ω.S, AuxNs1163 (4 * aux_sym_358 S) (E P) V := fun P hP => of_zmod_lem_208 (hE P hP) (by linarith)
  have hfin := w.of_zmod_dist_lem_12 hreg h_step_6903 hz h_step_10338 E h_step_7746 h_step_10590 (by linarith) aux_sym_1561 h_step_18966
  refine hfin.mono ?_ ?_
  · have h_step_46413 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h1 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
    have h2 : (10 : ℝ) ^ 4 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      have h3 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith


end AuxNs3554
end aux_sym_9833
