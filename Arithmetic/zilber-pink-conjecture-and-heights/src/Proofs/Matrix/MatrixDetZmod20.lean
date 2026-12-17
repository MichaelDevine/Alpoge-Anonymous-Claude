module

public import Proofs.Matrix.MatrixDetAlgHomLe4
public import Proofs.Matrix.MatrixZmodPrimeLe8
public import Proofs.Metric.ZmodDistSqrtLe5
public import Proofs.Measure.MeasureDistNnrealNeZero2
public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

private def matrixDetDef_12 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (aux_sym_6395 : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : AuxNs2652 z R) :
    aux_sym_10033.AuxStruct29 A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using aux_sym_6395
    | cast v => simpa using D.det v
  aux_sym_6434 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.aux_sym_6434 fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem sum_le_lem_66 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (D.z v) := by
  let D' : aux_sym_10033.AuxStruct29 A.M k :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => aux_sym_1256.AuxNs6519.aux_lem_8914 }
  have h_step_10213 : D'.aux_sym_5734 = 0 := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D']
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_1256.aux_eq_lem_4943 A
  have h_step_46732 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 ≤ 0 := by
    have h := AuxNs4796.aux_le_lem_2853 (D'.aux_lem_3719 hp)
    rwa [h_step_10213, Nat.cast_zero] at h
  have h_step_47938 : (D'.aux_sym_228.aux_sym_347 p).aux_sym_181 = 0 := by
    rw [D'.sum_eq_lem_765 hp]
    simp [D', aux_sym_6440.aux_sym_8397]
  have hsq := aux_sym_6440.aux_eq_lem_10909 hm (D'.aux_sym_228.aux_sym_347 p)
  have h0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) = 0 := by
    have hc0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 = 0 := le_antisymm h_step_46732 (aux_sym_6881 _)
    rw [hc0, h_step_47938] at hsq
    have h2 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := aux_sym_10033.dist_sum_le_lem_20 D D' rfl p hp
  calc aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) + aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) := aux_sym_1256.AuxNs4126.dist_le_lem_343 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, aux_sym_2804 (D.z v) := rfl

private theorem eq_zero_of_zmod_exp_lem {A : aux_sym_279} {T : ℝ} {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495]
    (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495) (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T)
    (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (U : aux_sym_1797 → ℤ) (hU : auxDef_10189 U T₁) (P : Nat.Primes) :
    ∃ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top A.toAuxStruct53) ^ 2 ≤ 3 * T ∧
      A.auxDef_6224 P (aux_sym_8534.top A.toAuxStruct53) ⊞₂ A.auxDef_6224 P (aux_sym_8534.aux_sym_191 A.toAuxStruct53) = 0 ∧
      ∀ u : ℤ, A.auxDef_6224 P (aux_sym_9505 A.toAuxStruct53 T₁) ⊞₂
        A.auxDef_6224 P (aux_sym_9505 A.toAuxStruct53 fun ω => (aux_sym_76 X (fun ω => u * U ω) ω, T₀ ω)) = A.auxDef_6224 P (aux_sym_8534.top A.toAuxStruct53) := by
  classical
  obtain ⟨aux_sym_8534, h_step_23733, -⟩ := AuxNs2909.aux_lem_17258 h_step_1663 (AuxNs325.aux_lem_29309 h_step_1663.1)
  have aux_sym_4786 : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨aux_sym_8534, ?_, ?_, ?_⟩
  · rw [aux_sym_788.Is.top h_step_23733, aux_eq_lem_12804 h_step_1663.1]
    refine (log_card_le_lem_38 h_step_1663.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × h_step_41925 × h_step_39495)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [aux_sym_4786]
    · have hc : (Fintype.card (ZMod N × h_step_41925 × h_step_39495) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have aux_sym_7858 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [aux_sym_7858]
        have h_step_51736 : (0 : ℝ) ≤ (Fintype.card h_step_41925 : ℝ) := by positivity
        have h_step_48525 : (0 : ℝ) ≤ (Fintype.card h_step_39495 : ℝ) := by positivity
        have aux_sym_6804 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul h_step_44881 h_step_49748 h_step_48525 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × h_step_41925 × h_step_39495)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.auxDef_6224 P (aux_sym_8534.top A.toAuxStruct53) = aux_sym_8534.top (A.res P) := by
      rw [aux_sym_788.Is.top h_step_23733, aux_sym_788.Is.top h_step_23733, aux_eq_lem_6944 P h_step_1663.1]
    have hneg : A.auxDef_6224 P (aux_sym_8534.aux_sym_191 A.toAuxStruct53) = aux_sym_8534.aux_sym_191 (A.res P) := by
      unfold aux_sym_788.aux_sym_191 finsetDef_215
      rw [aux_eq_lem_8263]
      congr 1
      exact aux_sym_279.aux_eq_lem_9831 A P (of_finset_lem_193 _)
    rw [htop, hneg, aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_zero_lem_9 aux_sym_8534
  · intro u
    have hE : AuxNs2909 (aux_sym_352 (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := aux_sym_1069.aux_lem_17925 h_step_1663 (Equiv.prodAssoc (ZMod N) h_step_41925 h_step_39495).symm
      exact h
    obtain ⟨h_step_4308, aux_sym_9572, hind⟩ := aux_sym_3104.1 hE
    let f : h_step_39495 → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : h_step_39495 → (ZMod N × h_step_41925) ≃ (ZMod N × h_step_41925) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl h_step_41925)
    obtain ⟨h_step_21911, h_step_23325⟩ := Indep.aux_sym_4519 h_step_4308 hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (aux_sym_76 X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, aux_sym_76, hf ω]
    rw [hY] at h_step_21911 h_step_23325
    rw [aux_eq_lem_6944 P aux_sym_9572.1, aux_eq_lem_6944 P h_step_21911.1, aux_sym_788.Is.top h_step_23733, aux_eq_lem_6944 P h_step_1663.1,
      ← (aux_sym_9780 (W := A.res P) h_step_23325.symm).1]
    apply aux_eq_lem_12077
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [aux_sym_76, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [aux_sym_76, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

theorem card_option_le_of_zmod_lem_2 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (hc : Function.Injective c) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (h_step_39105 : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀) (hV₁ : ∀ b', auxDef_10189 (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (h_step_47564 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (h_step_48849 : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.AuxNs6603 ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (h_step_3873 : ∀ v, aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      aux_sym_1850 X ω + ul v * V (some (.inr j)) ω) ≤ h_step_25573)
    {θ : ℝ} (hθ : 0 < θ) (h_step_37396 : θ ≤ 1) (h_step_28292 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * auxDef_4286 aux_sym_1872 T ≤ q) (v : ZMod P) :
    aux_sym_83 P D.aux_sym_228 v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have aux_sym_6640 : 1 ≤ k := le_trans (by norm_num) hk
  have aux_sym_6142 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith only [hT]
  have h_step_19939 : (0 : ℝ) ≤ aux_sym_1872 := by linarith only [aux_sym_4053]
  have h_step_54627 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have h_step_5248 : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have h_step_25182 : 0 ≤ e₁ := by
    have aux_sym_3785 : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have aux_sym_969 : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h aux_sym_969, hε, aux_sym_6142]
    obtain ⟨P', hP', hQ⟩ := AuxNs26.AuxNs6603.exists ω (aux_sym_9320 ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) aux_sym_3785
    obtain ⟨E, hE⟩ := aux_sym_1020 P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨h_step_53842, h_step_10353, h_step_45960, h_step_24058, hneg⟩ := card_option_le_of_zmod_lem_6 w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839
    hint hk aux_sym_3898 (by linarith only [hlo]) hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ
  obtain ⟨y, -, h_step_6147, h_step_33282, h_step_16070, h_step_23560⟩ := dist_card_le_of_zmod_lem_6 w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839
    hint hk aux_sym_3898 hlo hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748
    h_step_39105 h_step_47763 hV₁
  have aux_sym_2202 := fun v : ZMod P => dist_card_le_of_zmod_lem_5 w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839
    hint hk aux_sym_3898 hlo hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748
    h_step_39105 h_step_47763 hV₁ (ul v) (h_step_47564 v) (hv' v) (h_step_3873 v)
  choose x _ h_step_17582 hxd hxn h_step_35201 using aux_sym_2202
  obtain ⟨aux_sym_8534, h_step_23733, h_step_34827, aux_sym_9408⟩ := eq_zero_of_zmod_exp_lem (A := w.A) X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748 (V (some (.inr j))) (hV₁ j) P
  have h_step_19945 : 0 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold cardDef_67 aux_sym_2300
    positivity
  have h_step_1806 : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T + 10 * aux_sym_1872 ^ 2 * T + 1 ≤
      aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold aux_sym_6032
    linarith only [h_step_19945]
  have h_step_19095 : (1 : ℝ) ≤ aux_sym_1872 * T := by nlinarith only [aux_sym_4053, hT]
  have h_step_3248 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [aux_sym_6142]
  have h_step_16171 : (aux_sym_439 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [aux_sym_439, Matrix.det_fin_two_of]
  have h_step_48191 : ∀ v, D.g v 0 0 * aux_sym_439 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * aux_sym_439 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [aux_sym_439, aux_sym_3825]
  have h_step_37899 : ∀ v : ZMod P, (aux_sym_3825 (ul v)).det ≠ 0 := by
    intro v
    simp [aux_sym_3825, Matrix.det_fin_two_of]
  have h_step_23469 : ∀ (v : ZMod P) w', D.g w' 0 0 * aux_sym_3825 (ul v) 0 1 ≠ D.g w' 0 1 * aux_sym_3825 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast h_step_48849 v w'
    simp only [aux_sym_3825, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let h_step_6667 := matrixDetDef_12 D (aux_sym_439 OnePoint.infty) h_step_16171 h_step_48191 y (auxDef_4286 aux_sym_1872 T) h_step_6147
  let aux_sym_4569 : ZMod P → aux_sym_10033.AuxStruct29 w.A.M (k + 1) := fun v =>
    matrixDetDef_12 D (aux_sym_3825 (ul v)) (h_step_37899 v) (h_step_23469 v) (x v) (auxDef_4286 aux_sym_1872 T) (h_step_17582 v)
  have hgi : ∀ w' : Fin k, h_step_6667.g w'.castSucc = D.g w' := fun w' => by simp [h_step_6667, matrixDetDef_12]
  have hzi : ∀ w' : Fin k, h_step_6667.z w'.castSucc = D.z w' := fun w' => by simp [h_step_6667, matrixDetDef_12]
  have h_step_21673 : ∀ w' : Fin k, h_step_6667.R w'.castSucc = D.R w' := fun w' => by simp [h_step_6667, matrixDetDef_12]
  have h_step_13826 : ∀ v (w' : Fin k), (aux_sym_4569 v).g w'.castSucc = D.g w' := fun v w' => by simp [aux_sym_4569, matrixDetDef_12]
  have aux_sym_6080 : ∀ v (w' : Fin k), (aux_sym_4569 v).z w'.castSucc = D.z w' := fun v w' => by simp [aux_sym_4569, matrixDetDef_12]
  have h_step_37551 : ∀ v (w' : Fin k), (aux_sym_4569 v).R w'.castSucc = D.R w' := fun v w' => by simp [aux_sym_4569, matrixDetDef_12]
  have h_step_19914 : h_step_6667.g (Fin.last k) = aux_sym_439 OnePoint.infty := by simp [h_step_6667, matrixDetDef_12]
  have h_step_6136 : h_step_6667.z (Fin.last k) = y := by simp [h_step_6667, matrixDetDef_12]
  have h_step_27389 : h_step_6667.R (Fin.last k) = auxDef_4286 aux_sym_1872 T := by simp [h_step_6667, matrixDetDef_12]
  have hgl : ∀ v, (aux_sym_4569 v).g (Fin.last k) = aux_sym_3825 (ul v) := fun v => by simp [aux_sym_4569, matrixDetDef_12]
  have h_step_8231 : ∀ v, (aux_sym_4569 v).z (Fin.last k) = x v := fun v => by simp [aux_sym_4569, matrixDetDef_12]
  have h_step_24145 : ∀ v, (aux_sym_4569 v).R (Fin.last k) = auxDef_4286 aux_sym_1872 T := fun v => by simp [aux_sym_4569, matrixDetDef_12]
  have h_step_45388 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248
  have h_step_45896 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_50089 : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have h_step_26881 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have h_step_42872 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [h_step_45388, h_step_45896]; exact h_step_28292
  have hsq := Real.sq_sqrt h_step_53842
  have hs0 := Real.sqrt_nonneg (nnrealSumDef_18 n b)
  have h_step_22166 : 0 ≤ (k : ℝ) ^ 2 * aux_sym_1872 * T := by positivity
  have hz2 : ∀ w', aux_sym_2804 (D.z w') ^ 2 ≤ nnrealSumDef_18 n b + 3 * aux_sym_1872 * T * e₁ := by
    intro w'
    have h2 : aux_sym_2804 (D.z w') ^ 2 ≤ (√(nnrealSumDef_18 n b) + e₁) ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) (h_step_45960 w') 2
    have h3 := mul_le_mul_of_nonneg_right h_step_10353 h_step_25182
    have h4 := mul_le_mul_of_nonneg_right he₁ h_step_25182
    have h5 : aux_sym_1872 * e₁ * 1 ≤ aux_sym_1872 * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg h_step_19939 h_step_25182)
    nlinarith only [h2, hsq, h3, h4, h5]
  have h_step_45611 : ∀ w', (k : ℝ) ^ 2 * aux_sym_2804 (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * nnrealSumDef_18 n b +
      aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * aux_sym_1872 * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      nlinarith only [h_step_22166, h_step_25182]
    nlinarith only [h1, h2, h_step_1806, h_step_19939, aux_sym_4786]
  have h_step_45179 : 0 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_step_25182]
      positivity
    nlinarith only [this, h_step_1806, h_step_19939, aux_sym_4786]
  have h_step_23817 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ k * (aux_sym_1872 * T + e₁) := by
    refine (sum_le_lem_66 D (by simp)).trans ?_
    calc ∑ w', aux_sym_2804 (D.z w') ≤ ∑ h_step_33135 : Fin k, (aux_sym_1872 * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (h_step_45960 w').trans (by linarith only [h_step_10353])
      _ = k * (aux_sym_1872 * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (aux_sym_1872 * T)) ≤ 300 * ((k : ℝ) ^ 2 * aux_sym_1872 * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_step_3248 (by positivity : (0 : ℝ) ≤ aux_sym_1872 * T), h_step_22166]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * aux_sym_1872 * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_step_3248 h_step_25182
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (aux_sym_1872 * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_step_19095]
      nlinarith only [h3, h4, h_step_25182, h_step_22166]
    have aux_sym_10106 : 100 * ((k : ℝ) ^ 2 * aux_sym_1872 * T) * e₁ + 300 * ((k : ℝ) ^ 2 * aux_sym_1872 * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by ring
    nlinarith only [h_step_23817, h1, h2, aux_sym_10106, h_step_1806, h_step_19939, aux_sym_4786]
  have h_step_28323 := h_step_24058
  have h_step_50490 := h_step_23560 h_step_6667 hgi hzi h_step_21673 h_step_19914 h_step_6136 h_step_27389
  rw [← h_step_45388] at h_step_50490
  have h_step_51869 : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (integralNnrealFinsetDef_3 n (b none) +
      nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))) - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      aux_sym_2804 ((aux_sym_4569 v).aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
    intro v
    rw [h_step_45896]
    exact h_step_35201 v (aux_sym_4569 v) (h_step_13826 v) (aux_sym_6080 v) (h_step_37551 v) (hgl v) (h_step_8231 v) (h_step_24145 v)
  have h_step_51704 : -(k * (hi.toNNReal : ℝ) * (nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) +
      (integralNnrealFinsetDef_3 n (b none) + nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))))) -
      aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', aux_sym_6129 (D.z w') (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
    rw [h_step_45388]
    set M := nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) +
      (integralNnrealFinsetDef_3 n (b none) + nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', aux_sym_6129 (D.z w') (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ h_step_33135 : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg aux_sym_8534 h_step_23733 w'
    have h1 := mul_le_mul_of_nonneg_left hsum h_step_5248
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      have h_step_9279 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [h_step_25182]
        positivity
      have h3 : hi * (k : ℝ) ≤ aux_sym_1872 * (k : ℝ) ^ 2 :=
        mul_le_mul hhi h_step_3248 (by positivity) h_step_19939
      have hpos : 0 ≤ aux_sym_1872 * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 h_step_9279, hpos]
    nlinarith only [h1, h2, h_step_1806, h_step_19939, aux_sym_4786]
  have key := le_of_zmod_dist_lem_9 (A := w.A) P aux_sym_6640 D h_step_6667 aux_sym_4569 hgi hzi h_step_21673 h_step_13826 aux_sym_6080 h_step_37551 h_step_50089 h_step_26881 hθ h_step_37396 h_step_42872
    (fun v => aux_sym_9505 w.A.toAuxStruct53 fun ω => (aux_sym_76 X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul h_step_34827 (fun v => aux_sym_9408 (ul v)) hq x h_step_6147 h_step_17582 h_step_19914 h_step_6136 h_step_27389 hgl h_step_8231 h_step_24145 h_step_33282 hxd h_step_45179 h_step_45611 h_step_28323 h_step_50490
    h_step_51869 h_step_51704 h_step_16070 hxn hδ v
  rw [h_step_45388, h_step_45896] at key
  exact key

end aux_sym_9833
