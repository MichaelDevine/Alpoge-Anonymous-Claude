module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasurableMeasureIntegrable176
public import Proofs.ZMod.ZmodPrimeNnrealEq16
public import Proofs.ZMod.ZmodPrimeNnrealEq18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem measurable_zmod_le_of_prime_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W) (hp : 7 ≤ p)
    {η l : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (h_step_3053 : aux_sym_1256.aux_sym_3054 η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : aux_sym_5666 p U) (aux_sym_8118 : ∀ μ, U μ ≤ 1) (h_step_46199 : ∀ μ ∈ aux_sym_1256.aux_sym_3054 η l, U μ = 1) :
    ∃ h_step_14459 γ₂ : ℝ → ℝ≥0, Measurable h_step_14459 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_14459 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), h_step_14459 μ - aux_sym_1256.aux_sym_153 η l = aux_sym_1256.aux_sym_18 η l μ) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod p, AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 p (fun i => ((aux_sym_1186 i : ℕ) : ℤ)) (fun v => D.aux_sym_2265 (l.toNNReal • U) fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.aux_sym_2265 h_step_14459 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.aux_sym_2265 γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have h_step_53243 : aux_sym_1256.lo η l = l * (1 - η / 4) := rfl
  have h_step_38278 : aux_sym_1256.aux_sym_231 η l = l * (1 + η / 2) := rfl
  have h_step_26770 : aux_sym_1256.lo η l < aux_sym_1256.aux_sym_231 η l := by rw [h_step_53243, h_step_38278]; nlinarith
  have h_step_11548 : 1 ≤ aux_sym_1256.lo η l := by
    by_contra h
    push_neg at h
    have hx : (aux_sym_1256.lo η l + min 1 (aux_sym_1256.aux_sym_231 η l)) / 2 ∈ aux_sym_1256.aux_sym_3054 η l := by
      constructor
      · have := lt_min h h_step_26770; linarith
      · have := min_le_right 1 (aux_sym_1256.aux_sym_231 η l); have := lt_min h h_step_26770; linarith
    have := (h_step_3053 hx).1
    have := min_le_left 1 (aux_sym_1256.aux_sym_231 η l)
    have := lt_min h h_step_26770
    linarith
  have h_step_2808 : aux_sym_1256.aux_sym_231 η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (aux_sym_1256.lo η l) + aux_sym_1256.aux_sym_231 η l) / 2 ∈ aux_sym_1256.aux_sym_3054 η l := by
      constructor
      · have := max_lt h h_step_26770; have := le_max_right (p : ℝ) (aux_sym_1256.lo η l); linarith
      · have := max_lt h h_step_26770; linarith
    have := (h_step_3053 hx).2
    have := le_max_left (p : ℝ) (aux_sym_1256.lo η l)
    have := max_lt h h_step_26770
    linarith
  set N : Finset (OnePoint (ZMod p)) := aux_sym_1150 p with hN
  set aux_sym_2697 : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with h_step_52984
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with aux_sym_4050
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with h_step_12806
  have hγ : aux_sym_5666 p γ := hU.smul _
  have hcard : N.card = 3 := AuxNs5099.card_eq_lem_58 hp
  set a : ℝ → ℝ≥0 := AuxNs5099.hom (AuxNs5099.aux_sym_363 N) γ with h_step_6211
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => AuxNs5099.hom (AuxNs5099.aux_sym_10411 N aux_sym_2697 t) γ with h_step_42297
  have ha : aux_sym_5666 p a := (AuxNs5099.card_lem_38 N).aux_lem_16368 hγ
  have hb : ∀ t, aux_sym_5666 p (b t) := fun t => (AuxNs5099.card_lem_41 N aux_sym_2697 t).aux_lem_16368 hγ
  have h_step_40523 : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_8118 μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [h_step_12806, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - aux_sym_10664 N (γ μ / μ.toNNReal)) / 2) +
        μ * (AuxNs5099.aux_sym_10411 N aux_sym_2697 t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, h_step_6211, h_step_42297, AuxNs5099.aux_eq_lem_5208 hμ.le,
      AuxNs5099.card_eq_of_nnreal_lem_3, hcard]
    push_cast
    ring
  have h_step_15196 : ∀ t ω, (AuxNs5099.aux_sym_10411 N aux_sym_2697 t ω : ℝ) ≤ aux_sym_10664 N ω := by
    intro t ω
    unfold AuxNs5099.aux_sym_10411
    split_ifs <;> simp
  have h_step_23192 : ∀ ω : ℝ≥0, (aux_sym_10664 N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := AuxNs5099.card_le_of_nnreal_lem_9 N ω
    rw [hcard] at this
    exact_mod_cast this
  have h_step_623 : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [AuxNs5099.nnreal_eq_lem_20 hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [h_step_6211, h_step_42297, AuxNs5099.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := h_step_15196 t (γ μ / μ.toNNReal)
      have h2 := h_step_23192 (γ μ / μ.toNNReal)
      have h3 := h_step_623 μ hμ
      have h4 := h_step_40523 μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have aux_sym_1112 := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b aux_sym_2697, a + b t2, (ha.add (hb aux_sym_2697)).1, (ha.add (hb t2)).1, fun μ => hbound aux_sym_2697 μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have aux_sym_6589 := hsum μ hμ0 aux_sym_2697
    have h_step_26627 := h_step_623 μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (aux_sym_1256.aux_sym_153 η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ aux_sym_1256.aux_sym_3054 η l
    · have h_step_32040 : U μ = 1 := h_step_46199 μ hw
      have h_step_28165 : (γ μ : ℝ) = l := by simp [h_step_12806, h_step_32040, Real.coe_toNNReal _ hl.le]
      have h_step_15776 : μ * (ω : ℝ) = l := by rw [h_step_26627, h_step_28165]
      obtain ⟨hW, h_step_22666⟩ := eq_of_nnreal_lem_277 hp h_step_25833 hη hl hw h_step_15776
      rw [← hN] at hW h_step_22666
      have aux_sym_3898 : (AuxNs5099.aux_sym_10411 N aux_sym_2697 aux_sym_2697 ω : ℝ) = aux_sym_10664 N ω := by
        unfold AuxNs5099.aux_sym_10411; rw [if_pos (h_step_22666 aux_sym_2697)]
      have aux_sym_1515 : ((a + b aux_sym_2697) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [aux_sym_6589, aux_sym_3898, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [h_step_53243] at h1
      rw [h_step_38278] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have aux_sym_1561 : aux_sym_1256.aux_sym_153 η l ≤ (a + b aux_sym_2697) μ := by
        rw [← NNReal.coe_le_coe, hθ, aux_sym_1515]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub aux_sym_1561, hθ, aux_sym_1515]
      unfold aux_sym_1256.aux_sym_18
      rw [Real.coe_toNNReal _ (by rw [h_step_53243, h_step_38278]; apply le_min <;> nlinarith), h_step_53243, h_step_38278,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : aux_sym_1256.aux_sym_18 η l μ = 0 := by
        unfold aux_sym_1256.aux_sym_18
        apply Real.toNNReal_of_nonpos
        simp only [aux_sym_1256.aux_sym_3054, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, aux_sym_6589]
      have hle := le_of_nnreal_lem_45 hp h_step_25833 hη hl h_step_11548 h_step_2808 hμ1 hμp hw (ω := ω) (by rw [h_step_26627]; exact h_step_40523 μ)
      rw [← hN] at hle
      have h1 := h_step_15196 aux_sym_2697 ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have aux_sym_9320 : ∀ i, AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) γ (aux_sym_5838.aux_sym_118 p ((aux_sym_1186 i : ℕ) : ℤ)) =
        D.aux_sym_2265 γ fun ω => aux_sym_271 p 0 ω + ((aux_sym_1186 i : ℕ) : ZMod p) * aux_sym_271 p 1 ω := by
      intro i
      have := zmod_of_nnreal_lem_22 D hγ ((aux_sym_1186 i : ℕ) : ZMod p)
      simp only [aux_sym_5838.aux_sym_118, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ aux_sym_2697 → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [h_step_42297, AuxNs5099.hom]
      rw [(AuxNs5099.zmod_eq_zero_of_nnreal_lem_2 hp _).2 u hu1 hu2, mul_zero]
    have h_step_40667 : aux_sym_5944 p (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
        (fun v => D.aux_sym_2265 γ fun ω => aux_sym_271 p 0 ω + ((aux_sym_1186 v : ℕ) : ZMod p) * aux_sym_271 p 1 ω) 6 =
        D.aux_sym_2265 (a + b aux_sym_2697) (fun ω => aux_sym_271 p 0 ω + 6 * aux_sym_271 p 1 ω) ⊞₂
          D.aux_sym_2265 (a + b t2) (fun ω => aux_sym_271 p 0 ω + 2 * aux_sym_271 p 1 ω) := by
      calc _ = aux_sym_312 p (aux_sym_5838.aux_decl_114 p fun i => ((aux_sym_1186 i : ℕ) : ℤ)) (AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) γ)
              (aux_sym_5838.aux_sym_118 p 6) := aux_sym_5838.eq_of_zmod_lem_11 aux_sym_9320 6
        _ = aux_sym_312 p N (AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) γ) aux_sym_2697 := by
              rw [aux_sym_5838.aux_eq_lem_3067]; simp only [aux_sym_5838.aux_sym_118, Int.cast_ofNat]; rfl
        _ = AuxNs5099.aux_sym_4076 (D.B (Function.Embedding.refl ℕ)) N aux_sym_2697 γ := AuxNs5099.aux_eq_lem_11902 _ N aux_sym_2697 hγ
        _ = AuxNs5099.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) (a + b aux_sym_2697) aux_sym_2697 ⊞₂
              AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (AuxNs5099.aux_sym_1605 N aux_sym_2697 hγ).aux_eq_lem_10364 _ (AuxNs5099.zmod_ne_lem_5 hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (zmod_of_nnreal_lem_22 D (ha.add (hb aux_sym_2697)) 6) (zmod_of_nnreal_lem_22 D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := AuxNs2909.aux_lem_2523 aux_lem_27706 he
    have h1 : ∀ ω, aux_sym_271 p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, aux_sym_271 p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have h_step_39849 : ∀ {γ' : ℝ → ℝ≥0}, aux_sym_5666 p γ' → ∀ c : ZMod p,
        g • D.aux_sym_2265 γ' (fun ω => aux_sym_271 p 0 ω + c * aux_sym_271 p 1 ω) = D.aux_sym_2265 γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (aux_lem_14401 c)]
      congr 1
      funext ω
      simp only [aux_decl_574, Function.comp_apply, h1, h2]
    have aux_sym_903 : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.aux_eq_lem_10995 g y z
    have key := congrArg (fun y => g • y) h_step_40667
    beta_reduce at key
    have e1 : (fun v => g • (D.aux_sym_2265 γ fun ω => aux_sym_271 p 0 ω + ((aux_sym_1186 v : ℕ) : ZMod p) * aux_sym_271 p 1 ω)) =
        fun v => D.aux_sym_2265 γ fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod p) * e₂ ω := funext fun v => h_step_39849 hγ _
    rw [eq_of_zmod_lem_316 (zmod_injective_lem hp) g, e1, aux_sym_903, h_step_39849 (ha.add (hb aux_sym_2697)), h_step_39849 (ha.add (hb t2))] at key
    exact key

end aux_sym_9833
