module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Prime.PrimeNnrealFinset6
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureZmodPrimeLe78
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs5447
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem eq_of_zmod_finset_lem_4 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : aux_sym_2804 (aux_sym_312 p N z r) = aux_sym_2804 (Cone.aux_sym_8794 N z) := by
  unfold aux_sym_312 Cone.aux_sym_8794
  rw [aux_eq_lem_12179 p _ _ (aux_sym_138 p r)]


open Classical in
theorem card_option_le_of_zmod_lem_4 (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (h_step_19939 : 0 ≤ aux_sym_1872)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω)
    (h_step_311 : AuxNs2909 fun ω α => E'' α ω)
    (h_step_45126 : ∀ (s : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E none (some (.inr j)) s α ω ≠
      zmodDef_11 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : aux_sym_2804 u ≤ 2 * aux_sym_1872 * T) :
    aux_sym_2804 (Cone.aux_sym_8794 N' (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      aux_sym_2804 (Cone.aux_sym_8794 N' (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := aux_sym_2300 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_step_1004 : 0 ≤ φ := Real.sqrt_nonneg _
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_2350 : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, b α 0 μ ≤ aux_sym_1872.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_step_19939]; exact aux_sym_6184 α 0 μ
  have h_step_26612 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * aux_sym_2300 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left aux_sym_4786]; nlinarith
    have h2 : aux_sym_2300 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, aux_sym_2300]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) aux_sym_4786
  have hdist : ∀ s : ℤ, dist (zmodNnrealDef_33 S n b E none (some (.inr j)) s) (zmodNnrealDef_33 S n b E'' none (some (.inr j)) s) ≤
      4 * aux_sym_1872 * T * φ := by
    intro s
    have := dist_log_le_of_zmod_lem_4 S b hb h_step_2350 (i := none) (j := some (.inr j)) (by simp) hE h_step_311 hε0 (by linarith) h_step_45126 s
    rw [Real.coe_toNNReal _ h_step_19939] at this
    calc _ ≤ _ := this
      _ ≤ 4 * aux_sym_1872 * (T * φ) := by gcongr
      _ = _ := by ring
  have h_step_14260 : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)), (AuxNs2909 fun ω α => E₀ α ω) → ∀ s : ℤ,
      aux_sym_2804 (zmodNnrealDef_33 S n b E₀ none (some (.inr j)) s) ≤ aux_sym_1872 * T := by
    intro E₀ h_step_35869 s
    have hu := of_zmod_lem_68 (i := none) (j := some (.inr j)) (by simp) h_step_35869 (s : ZMod (p ^ n))
    have := Cone.log_card_le_of_nnreal_lem_3 S hb h_step_2350 hu
    rw [Real.coe_toNNReal _ h_step_19939] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_step_19939)
    rw [Real.sqrt_le_left aux_sym_4786]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) aux_sym_4786
    nlinarith
  set z := Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set h_step_48239 := Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E'' none (some (.inr j)))) OnePoint.infty u with h_step_27525
  have h_step_43703 : ∀ v, dist (z v) (h_step_48239 v) ≤ 4 * aux_sym_1872 * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, h_step_27525]; positivity
    | coe w =>
      simp only [hz, h_step_27525, Function.update_of_ne (OnePoint.coe_ne_infty w), auxDef_1360]
      exact hdist _
  have h_step_45960 : ∀ v, aux_sym_2804 (z v) + aux_sym_2804 (h_step_48239 v) ≤ 4 * aux_sym_1872 * T := by
    intro v
    cases v with
    | infty => simp [hz, h_step_27525]; linarith
    | coe w =>
      simp only [hz, h_step_27525, Function.update_of_ne (OnePoint.coe_ne_infty w), auxDef_1360]
      change aux_sym_2804 (zmodNnrealDef_33 S n b E none (some (.inr j)) (w.val : ℤ)) +
        aux_sym_2804 (zmodNnrealDef_33 S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := h_step_14260 E hE (w.val : ℤ)
      have := h_step_14260 E'' h_step_311 (w.val : ℤ)
      have : 0 ≤ aux_sym_1872 * T := mul_nonneg h_step_19939 aux_sym_4786
      linarith
  have key := dist_sum_le_of_zmod_lem_4 N' z h_step_48239 OnePoint.infty
  rw [eq_of_zmod_finset_lem_4, eq_of_zmod_finset_lem_4] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_step_48239 v) ≤ N'.card * (4 * aux_sym_1872 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_step_43703 v
  have aux_sym_4074 : ∑ v ∈ N', (aux_sym_2804 (z v) + aux_sym_2804 (h_step_48239 v)) ≤ N'.card * (4 * aux_sym_1872 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_step_45960 v
  have h_step_37202 : 0 ≤ ∑ v ∈ N', dist (z v) (h_step_48239 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have aux_sym_8200 := mul_le_mul hs1 aux_sym_4074 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [aux_sym_8200, key]

open Classical in
theorem of_zmod_nnreal_lem_77 {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ₁} {R : aux_sym_1797 → Γ} {Z₀ : aux_sym_1797 → Θ}
    (hT : Loc T) (h_step_16104 : AuxNs2909 R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, aux_sym_34 Z₀ (z v))
    (h_step_37116 : auxDef_10189 T Z₀) (t : ℝ≥0) :
    aux_sym_2804 (Cone.aux_sym_8794 (insert w N) (Function.update z w (t • aux_sym_9505 W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      aux_sym_2804 (Cone.aux_sym_8794 (insert w N) (Function.update z w (t • aux_sym_9505 W (aux_sym_352 T R)))) ^ 2 := by
  rw [← eq_of_zmod_finset_lem_4 _ _ w, ← eq_of_zmod_finset_lem_4 _ _ w]
  unfold aux_sym_312
  have h_step_35341 : aux_sym_138 (K := aux_sym_7932 p) p w ∉ N.map (aux_sym_138 p) := by rw [Finset.mem_map']; exact hw
  have h_step_43676 : ∀ v ∈ N.map (aux_sym_138 (K := aux_sym_7932 p) p), aux_sym_34 Z₀ (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) := by
    intro v aux_sym_6589
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [AuxNs5099.eq_of_zmod_lem_284]; exact hfix v' hv'
  have key := of_prime_nnreal_lem_5 p (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
    h_step_35341 hT h_step_16104 hi h_step_43676 h_step_37116 t (aux_sym_138 p w)
  have aux_sym_5060 : (insert w N).map (aux_sym_138 (K := aux_sym_7932 p) p) = insert (aux_sym_138 p w) (N.map (aux_sym_138 p)) := Finset.map_insert _ w N
  have aux_sym_9320 : ∀ u : W.M.F, ∀ v ∈ insert (aux_sym_138 (K := aux_sym_7932 p) p w) (N.map (aux_sym_138 p)),
      Function.update z w u (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) =
        Function.update (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (aux_sym_138 p w) u v := by
    intro u v aux_sym_6589
    rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
    · simp [AuxNs5099.eq_of_zmod_lem_284]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 aux_sym_6589
      have aux_sym_8036 : v' ≠ w := by rintro rfl; exact hw hv'
      rw [AuxNs5099.eq_of_zmod_lem_284, Function.update_of_ne aux_sym_8036, Function.update_of_ne, AuxNs5099.eq_of_zmod_lem_284]
      exact fun h => aux_sym_8036 ((aux_sym_138 (K := aux_sym_7932 p) p).injective h)
  rw [aux_sym_5060, aux_eq_lem_12947 p _ _ _ _ (aux_sym_9320 _), aux_eq_lem_12947 p _ _ _ _ (aux_sym_9320 _), ← key]
  rw [(aux_sym_9780 (W := W) hTR).1, aux_sym_7451]

end aux_sym_9833.AuxNs5447
