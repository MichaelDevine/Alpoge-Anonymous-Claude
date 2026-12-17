module
public import Proofs.Metric.ZmodPrimeDist32
import Proofs.Measure.MeasurablePrimeLog2
import Proofs.Measure.MeasureZmodPrimeEq80
import Proofs.Measure.MeasureIntegralLinIndepEq2
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasureZmodPrimeEq66

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem dist_nnreal_le_of_zmod_lem_6 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) :
    dist (aux_sym_312 p N (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.aux_decl_413 S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * aux_sym_1872 * T := by
  have aux_sym_8036 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, zmodNnrealDef_33 S n b E none (some (.inr j)) s = Cone.aux_decl_413 S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold zmodNnrealDef_33 zmodDef_11
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (aux_sym_3898 m μ h0).2
  have h_step_10280 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v aux_sym_6589 h => h_step_45899 (h ▸ aux_sym_6589)
  have aux_sym_5944 : Indep (fun ω α => E α ω) (fun _ : aux_sym_1797 => ()) := aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_29309 hE.1
  have hy : ∀ v ∈ N, aux_sym_34 (fun _ : aux_sym_1797 => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _
  have hL : ∀ r, aux_sym_312 p N (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) r =
      aux_sym_312 p N (fun v => Cone.aux_decl_413 S n b (fun ω => Function.update
        (fun α => E α ω) none (aux_sym_4010 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_lem_16612 N r fun v aux_sym_6589 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd aux_sym_6589 h_step_45899
    | coe w =>
      rw [aux_sym_4249.aux_sym_10020.aux_sym_4274]
      show zmodNnrealDef_33 S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.aux_sym_6004 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have h_step_23817 : aux_sym_312 p N (auxDef_1360 (zmodNnrealDef_33 S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.aux_decl_413 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.MeasureZmodNs134.nnreal_card_of_zmod_lem_6 S hW hb aux_sym_8036 hac hk hd h_step_10280 hE aux_sym_5944 hy).trans ?_
    rw [aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_zero_lem_2115, aux_sym_4249.aux_sym_10020.aux_sym_4274]
  have hA : ∀ β, AuxNs5949 n (A' β) := of_nnreal_lem_355 hW hb aux_sym_8036 hk hsupp hac hd
  have hU : AuxNs2909 fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.MeasureZmodNs134.aux_lem_32733 hE _ _
  have key := Cone.dist_sum_eq_lem_10 S hA hb hU
  have h_step_45126 := sum_le_of_log_nnreal_lem hW hT hn hb aux_sym_8036 hk hhi hac aux_sym_3898 hlo hlh
  rw [h_step_23817, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.aux_decl_413 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.aux_decl_413 S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at h_step_45126
  exact h_step_45126

end aux_sym_9833.Field
