module

public import Proofs.Metric.ZmodDistLog13
public import Proofs.Metric.DistLogNnrealLe28
public import Proofs.Metric.ZmodPrimeDistEqZero2
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureMatrixDet36
public import Proofs.Matrix.MatrixDetZmod21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

theorem dist_card_le_of_zmod_lem_6 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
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
    (h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀) (hV₁ : ∀ b', auxDef_10189 (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.AuxNs1526 y ∧ AuxNs2652 y (auxDef_4286 aux_sym_1872 T) ∧
      dist y (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 T₁) ≤ 3 ∧
      aux_sym_2804 y ^ 2 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ h_step_6667 : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ v : Fin k, h_step_6667.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_6667.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_6667.R v.castSucc = D.R v) →
        h_step_6667.g (Fin.last k) = aux_sym_439 OnePoint.infty → h_step_6667.z (Fin.last k) = y →
        h_step_6667.R (Fin.last k) = auxDef_4286 aux_sym_1872 T →
        2 * k * (hi * nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) +
            integralNnrealFinsetDef_2 n (b none) (b (some (.inr j)))) - aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_6640 : 1 ≤ k := by omega
  have hgi : aux_sym_9362 ℚ !![(0 : ℤ), 1; -1, 0] = aux_sym_439 (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [aux_sym_9362, aux_sym_439, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (aux_sym_109 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : aux_sym_109 !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold aux_sym_109
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (aux_sym_109 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, aux_sym_4479 !![(0 : ℤ), 1; -1, 0] (aux_sym_10033.aux_sym_283 (OnePoint.infty : OnePoint (aux_sym_7243 P))) = 0 := by
    intro P; simp [aux_sym_4479, aux_sym_10033.aux_sym_283]
  have h_step_52083 : ω.AuxNs6603 ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (ZmodPrimeNs6.auxDef_5004 P c) OnePoint.infty) := by
    refine AuxNs26.AuxNs6603.mono ω aux_sym_10702 le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [ZmodPrimeNs6.auxDef_5004] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [ZmodPrimeNs6.auxDef_5004] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, ZmodPrimeNs6.auxDef_5004] at huv
        have h1 : (c u : aux_sym_7243 P) = (c v : aux_sym_7243 P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : aux_sym_7243 P) = algebraMap (ZMod P) (aux_sym_7243 P) (c u : ZMod P) := by simp
        have aux_sym_6589 : (c v : aux_sym_7243 P) = algebraMap (ZMod P) (aux_sym_7243 P) (c v : ZMod P) := by simp
        rw [hu, aux_sym_6589] at h1
        exact (algebraMap (ZMod P) (aux_sym_7243 P)).injective h1
  have h_step_54310 := aux_sym_639 w b V none (some (.inr j)) c D aux_sym_9572 aux_sym_6640 aux_sym_5417 hg hR hfin hD aux_sym_1020 aux_sym_9320 _ hdi hsi
    (fun _ => OnePoint.infty) hri h_step_52083 hε hΛ
  clear hΛ
  have h_step_53081 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : 0 < k := by omega
  have aux_sym_3785 : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have h_step_25182 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists ω (aux_sym_9320 ⟨0, aux_sym_6142⟩) aux_sym_3785
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.aux_sym_3481 (hfin ⟨0, aux_sym_6142⟩)).trans (hD ⟨0, aux_sym_6142⟩)
  have h3 := h_step_1663.1
  have hT₁ : Loc T₁ := Loc.aux_decl_1006 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_step_3485 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      aux_le_lem_9674 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [AuxNs2909.H h_step_1663] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card h_step_41925 * Fintype.card h_step_39495)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card h_step_41925 : ℝ) * Fintype.card h_step_39495)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card h_step_41925 : ℝ) * Fintype.card h_step_39495) := mul_pos h_step_7190 h0
      rw [Real.log_le_iff_le_exp hpos]
      have aux_sym_7858 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [aux_sym_7858]
      have h_step_51736 : (0 : ℝ) ≤ Fintype.card h_step_41925 := Nat.cast_nonneg _
      have h_step_48525 : (0 : ℝ) ≤ Fintype.card h_step_39495 := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul h_step_44881 h_step_49748 h_step_48525 (Real.exp_pos T).le) (mul_nonneg h_step_51736 h_step_48525) (Real.exp_pos T).le
  obtain ⟨y, hfy, h_step_14855, h_step_12033, hdy, h_step_33559, hny⟩ :=
    dist_le_lem_302 w hT aux_sym_4053 (hlo.trans hlh) hhi hT₁ (by linarith)
  have h_step_22805 : 0 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold cardDef_67 aux_sym_2300; positivity
  refine ⟨y, hfy, h_step_14855, hdy, ?_, ?_⟩
  · unfold aux_sym_6032
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by positivity
    linarith
  intro h_step_6667 h_step_234 h_step_11302 h_step_30612 hgl h_step_8231 h_step_24145
  have h_step_49139 : (h_step_6667.R (Fin.last k) : ℝ) ≤ R := by
    rw [h_step_24145]; unfold auxDef_4286
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity)
    linarith only [h1, aux_sym_1093]
  have h_step_44293 : w.d.D (h_step_6667.z (Fin.last k)) ≤ B + R := by
    rw [h_step_8231]
    have h_step_34827 : 10000 ≤ aux_sym_1872 * T := by nlinarith only [aux_sym_4053, hT]
    have h1 : hi * T ≤ aux_sym_1872 * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : aux_sym_1872 ≤ aux_sym_1872 * T := by nlinarith only [aux_sym_4053, hT]
    have h3 : 10000 * (aux_sym_1872 * T) ≤ (aux_sym_1872 * T) * (aux_sym_1872 * T) :=
      mul_le_mul_of_nonneg_right h_step_34827 (by linarith only [h_step_34827])
    have h4 : (aux_sym_1872 * T) * (aux_sym_1872 * T) = aux_sym_1872 ^ 2 * T ^ 2 := by ring
    linarith only [h_step_12033, h1, h2, h3, h4, h_step_34827, hhi, aux_sym_1093, hB0]
  obtain ⟨P, h_step_32314, h_step_36340, h_step_37812, h_step_32744, aux_sym_10764, aux_sym_8976⟩ :=
    h_step_54310 h_step_6667 h_step_234 h_step_11302 h_step_30612 (hgl.trans hgi.symm) h_step_49139 (by rw [h_step_8231]; exact hfy) h_step_44293
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : aux_sym_7243 P) = (c v : aux_sym_7243 P) := by
      have hu : (c u : aux_sym_7243 P) = algebraMap (ZMod P) (aux_sym_7243 P) (c u : ZMod P) := by simp
      have aux_sym_6589 : (c v : aux_sym_7243 P) = algebraMap (ZMod P) (aux_sym_7243 P) (c v : ZMod P) := by simp
      rw [hu, aux_sym_6589]; exact congrArg _ huv
    have h2 := h_step_36340 (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [ZmodPrimeNs6.auxDef_5004, auxDef_6933, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : ZmodPrimeNs6.aux_sym_9928 P c =
      Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (ZmodPrimeNs6.auxDef_5004 P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [ZmodPrimeNs6.aux_sym_9928]
    | cast v => simp [ZmodPrimeNs6.aux_sym_9928]
  exact ZmodPrimeNs6.card_option_le_of_zmod_lem_3 w j b V c D P h_step_32314 hT (hn P h_step_32314) hcard hb aux_sym_4053 aux_sym_6184 he₁ hsupp aux_sym_9839 hint hk
    aux_sym_3898 hlo hlh hhi hV h_step_37812 hτ aux_sym_8195 aux_sym_959 h_step_25182 hinj h_step_32744 X T₀ T₁ h_step_1663 hN h_step_44881 h_step_49748 h_step_39105 h_step_47763 hV₁ y (h_step_33559 P) h_step_6667 h_step_11302 h_step_8231
    (fun z hz => by rw [hnd] at hz ⊢; exact aux_sym_8976 z hz _) (fun z hz => aux_sym_10764 z hz _)

end aux_sym_9833
