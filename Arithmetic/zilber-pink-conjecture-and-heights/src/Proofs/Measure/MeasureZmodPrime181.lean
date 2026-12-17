module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Measure.MeasureZmodPrimeEq71
public import Proofs.Measure.MeasurePrimeNnrealEq6
public import Proofs.Measure.MeasureZmodPrime163
public import Proofs.Measure.MeasureIntegralZmodLe8
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasurableMeasureZmod73

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033
open aux_sym_9833.Cone.AuxNs4250 aux_sym_9833.Cone.AuxNs2527 aux_sym_9833.AuxNs6085

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : aux_sym_1797 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}

def zmodNnrealFinsetDef_3 (S : aux_sym_10109 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_3096 p W.M :=
  aux_sym_8794 N fun w => zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def zmodPrimeNnrealDef_3 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m))

theorem finset_card_le_of_nnreal_lem (hW : auxDef_5356) (ha : ∀ w, AuxNs5949 n (a w)) (hc : ∀ w, AuxNs5949 n (c w))
    (hac : ∀ w m, ∀ μ ∈ aux_decl_165 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (h_step_38681 : integralZmodPrimeDef p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) (hy₀ : AuxNs3846 y₀ ∧ aux_sym_34 Z y₀) (aux_sym_6589 : v ∉ N) (hF : AuxNs6901 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : aux_sym_1797 → Δ'} (hZ' : Indep L Z') :
    t * aux_sym_127 p n (zmodNnrealFinsetDef_26 N a c) +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
        N.card * t * aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) y₀ - 3 * t * zmodPrimeNnrealDef_3 p n N a c / (N.card - 2) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodNnrealFinsetDef_3 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨aux_sym_7328, h_step_19372⟩ := measurable_zmod_eq_zero_lem S (y₀ := y₀) hW ha hc hac hk hE aux_sym_6589 hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * aux_sym_127 p n (zmodNnrealFinsetDef_26 N a c) +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
        N.card * t * aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) y₀ - 3 * t * zmodPrimeNnrealDef_3 p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := of_zmod_lem_193 N fun w => zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : zmodNnrealFinsetDef_3 S n N a c y₀ E₁ E₂ = aux_sym_8794 N fun w => zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := aux_sym_8794 N fun w => zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with h_step_41166
  set x := t • aux_sym_9505 W (aux_sym_352 L Z') with h_step_5469
  have hs : aux_sym_138 (K := aux_sym_7932 p) p v ∉ N.map (aux_sym_138 (K := aux_sym_7932 p) p) := (Finset.mem_map' _).not.mpr aux_sym_6589
  have hfh : h.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        aux_sym_312 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [h_step_41166, eq_of_zmod_lem_134]
    have hw := dist_le_of_zmod_nnreal_lem_20 S hW ha hc hac hk hE aux_sym_5944 (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [h_step_38681] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ aux_sym_312 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, h_step_12408⟩ : ∃ R, R = √(2 * n * (measureEnnrealDef p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (aux_sym_7328 * δ + (aux_sym_2804 h + cc * δ) * (cc * δ) +
      aux_sym_2804 x * (√(cc * δ * (2 * aux_sym_2804 h + cc * δ)) + cc * δ)) ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_step_14736, aux_sym_6465, hUc, hlo, hst, hint, aux_sym_446, -, hconst, -⟩ :=
      measurable_zmod_le_lem hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, AuxNs5949 n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, AuxNs5949 n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, aux_sym_3898, hfin, h_step_23817, h_step_14260⟩ := zmod_nnreal_eq_zero_of_measurable_lem S hW ha' hc' hint hk hE h_step_14736 aux_sym_6465 hUc
      (fun v _ m i => hconst v m i) aux_sym_5944 (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_step_7036⟩ := zmod_nnreal_le_of_measurable_lem_2 S hW hk hE h_step_14736 aux_sym_6465 hUI γ hγ hφ
    have aux_sym_11019 := h_step_19372 δ hδ hδ1 ι U a' c' γ φ h_step_14736 aux_sym_6465 hUc hlo hst hint aux_sym_446 hγ hφ aux_sym_3898
    have H' := of_zmod_lem_193 N fun w => zmodNnrealDef_14 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' h_step_14260
    set h' := aux_sym_8794 N fun w => zmodNnrealDef_14 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with h_step_21798
    set η := zmodNnrealFinsetDef_19 S n N U γ φ E₁ E₂ ⊞₂ aux_sym_8794 N fun _ => y₀ with h_step_55017
    have hA : aux_sym_2804 η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) x (zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) +
          aux_sym_6129 x (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + aux_sym_6129 x ((N.card : ℝ≥0) • y₀)) ≤
        AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v =>
          zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
            (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) η + AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) x η := by
      have h1 := h_step_14260 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_step_7036 (insert (aux_sym_138 (K := aux_sym_7932 p) p v) (N.map (aux_sym_138 (K := aux_sym_7932 p) p))) (Function.update (fun v =>
        zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) (aux_sym_138 (K := aux_sym_7932 p) p v) x)
      have h3 := AuxNs4528.aux_le_lem_7187 (insert (aux_sym_138 (K := aux_sym_7932 p) p v) (N.map (aux_sym_138 (K := aux_sym_7932 p) p))) (Function.update (fun v =>
        zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) (aux_sym_138 (K := aux_sym_7932 p) p v) x) hsfin (of_zmod_lem_193 N fun _ => y₀).fin
      simp only [aux_eq_lem_1580 hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [nnreal_card_eq_lem_2, AuxNs4528.aux_eq_lem_1582] at h3
      rw [AuxNs4528.aux_eq_lem_1582] at h2
      rw [nnreal_card_eq_lem_2] at h1
      rw [← AuxNs4528.aux_eq_lem_8989 η (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_step_55017,
        h_step_23817 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [nnreal_card_eq_lem_2]
      linarith
    have hD : aux_sym_2804 η ^ 2 ≤ AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v =>
        zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) η := by
      have h1 := h_step_14260 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_step_7036 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v =>
        zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀)
      have h3 := AuxNs4528.aux_le_lem_7187 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v =>
        zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) hsfin (of_zmod_lem_193 N fun _ => y₀).fin
      rw [← AuxNs4528.aux_eq_lem_8989 η (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_step_55017,
        h_step_23817 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p),
        dist (zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀)
          (zmodNnrealDef_14 S n (a' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (c' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂
          (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [AuxNs5099.eq_of_zmod_lem_284]
      have := dist_card_le_of_zmod_lem_11 S (N := N) ha hc ha' hc' hE hδ.le aux_sym_446 y₀
      rw [h_step_12408]
      exact this
    have hρ : dist (h.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, h_step_55017, h_step_23817 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero, h_step_12408]
      exact dist_card_le_of_zmod_lem S hW ha hc hac ha' hc' hint hE hδ.le aux_sym_446 _
    have hcon := dist_le_of_finset_lem_12 (h := h) H' hfin (aux_sym_138 (K := aux_sym_7932 p) p v) x hA
    have hdi := dist_sum_le_of_finset_lem_9 H H' hfin hD
    have h_step_28323 := H.aux_le_lem_87 H'
    beta_reduce at hdi h_step_28323
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have h_step_11261 : 0 ≤ R := h_step_12408 ▸ Real.sqrt_nonneg _
    have h_step_41279 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have h_step_22640 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have h_step_37600 : 0 ≤ cc * δ := by rw [he]; positivity
    have h_step_30893 : aux_sym_2804 η ≤ aux_sym_2804 h + R * (2 * N.card * δ) ∧ aux_sym_2804 h ≤ aux_sym_2804 η + R * (2 * N.card * δ) := by
      rw [← AuxNs4528.aux_eq_lem_8989 η (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← AuxNs4528.aux_eq_lem_8989 h (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have aux_sym_9222 := dist_comm (h.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold aux_sym_10020.aux_sym_2804
      constructor <;> linarith
    have h_step_17406 : aux_sym_2804 h' ≤ aux_sym_2804 h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have aux_sym_9222 := dist_comm h h'
      unfold aux_sym_10020.aux_sym_2804
      linarith
    have d1 : aux_sym_2804 h' - aux_sym_2804 η ≤ cc * δ := by rw [he]; linarith [h_step_30893.2]
    have aux_sym_7098 : aux_sym_2804 h' ^ 2 - aux_sym_2804 η ^ 2 ≤ cc * δ * (2 * aux_sym_2804 h + cc * δ) := by
      have d2 : 0 ≤ aux_sym_2804 h' + aux_sym_2804 η := add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
      have d3 : aux_sym_2804 h' + aux_sym_2804 η ≤ 2 * aux_sym_2804 h + cc * δ := by rw [he]; linarith [h_step_30893.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 h_step_37600]
    have aux_sym_9858 := Real.sqrt_le_sqrt aux_sym_7098
    have aux_sym_4813 : dist η h ≤ √(cc * δ * (2 * aux_sym_2804 h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have aux_sym_2697 := mul_le_mul_of_nonneg_left aux_sym_4813 (aux_sym_6881 x)
    have aux_sym_6329 : aux_sym_2804 η * (aux_sym_2804 h' - aux_sym_2804 η) ≤ (aux_sym_2804 h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (aux_sym_6881 η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [h_step_30893.1]) h_step_37600)
    have hgs : nnrealFinsetSumDef_4 p n N a c = zmodPrimeNnrealDef_3 p n N a c := rfl
    rw [hgs] at aux_sym_11019
    linarith only [hcon, aux_sym_11019, aux_sym_2697, aux_sym_6329, hT]
  have hc : Continuous fun δ : ℝ => T - (aux_sym_7328 * δ + (aux_sym_2804 h + cc * δ) * (cc * δ) +
      aux_sym_2804 x * (√(cc * δ * (2 * aux_sym_2804 h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (aux_sym_7328 * δ + (aux_sym_2804 h + cc * δ) * (cc * δ) +
      aux_sym_2804 x * (√(cc * δ * (2 * aux_sym_2804 h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end aux_sym_9833.Cone
