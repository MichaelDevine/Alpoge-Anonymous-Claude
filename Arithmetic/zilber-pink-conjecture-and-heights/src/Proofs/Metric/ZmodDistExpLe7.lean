module

public import Proofs.Matrix.MatrixDetZmod20
public import Proofs.Metric.ZmodDistExpNeZero4
public import Proofs.General.AuxLeLemmas167
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.General.SqrtNnrealCardLe2
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

private theorem aux_le_lem_5278 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (h_step_38162 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_19826 : T ^ 61 = T ^ 60 * T := by ring
  have h_step_14821 : 1 ≤ T ^ 60 := one_le_pow₀ aux_sym_9572
  nlinarith

private theorem aux_le_lem_2569 {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem aux_le_lem_7081 {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem aux_lt_lem_1229 {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem aux_le_lem_5497 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ aux_sym_9572
  nlinarith

private theorem aux_le_lem_5823 {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_20869 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ h_step_20869 (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
    nlinarith [pow_pos aux_sym_4786 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos aux_sym_4786 2
    nlinarith
  have aux_sym_10106 : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem aux_le_lem_8969 {T β aux_sym_998 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_step_47831 : 0 ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) :
    ((⌈2 * aux_sym_998 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * aux_sym_998 * T ^ 4⌉₊ : ℝ) < 2 * aux_sym_998 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * aux_sym_998 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos aux_sym_4786 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem aux_le_lem_7520 {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem aux_le_lem_2283 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))) hk
  exact_mod_cast h3

theorem le_of_zmod_dist_lem_2 (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) {aux_sym_9065 : ℕ} (aux_sym_10160 : 1 ≤ aux_sym_9065)
    (h_step_4520 : AuxNs1240 (2000 * (aux_sym_9065 + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, AuxNs5949 sc.n (a α)) (h_step_23016 : ∀ α, g.AuxNs4445 (a α))
    (aux_sym_4153 : ∀ α m μ, a α m μ ≤ 1) {aux_sym_998 lo hi : ℝ} (h_step_6938 : g.β ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ g.β * sc.T ^ 2)
    (h_step_38957 : g.β ≤ lo) (h_step_26770 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_step_28292 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (aux_sym_3898 : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      aux_sym_998 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T)
    (h_step_1663 : AuxNs2909 (fun ω => (X ω, T₀ ω, T₁ ω)))
    {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (aux_sym_4014 β)] (U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β))
    (hU : ∀ β, AuxNs2909 (U β)) (hU₀ : ∀ a, auxDef_10189 (U (.inl a)) T₀) (hU₁ : ∀ b, auxDef_10189 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (aux_sym_9065 + 100)) ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T)
    (h_step_2016 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω β => E β ω) ∧
      ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ sc.τ / 4)
    (h_step_19525 : (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ (2000 * (aux_sym_9065 + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (h_step_36781 : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (h_step_754 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (h_step_42245 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {h_step_3384 : ℝ} (h_step_25659 : h_step_3384 = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (aux_sym_10702 : sc.ω.AuxNs6603 h_step_3384 fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : aux_sym_10033.AuxStruct29 w.A.M k) (h_step_5815 : ∀ v, D.g v = aux_sym_3825 (c v)) (h_step_3064 : ∀ v, D.R v = ⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ aux_sym_9065)
    (aux_sym_9320 : ∀ v, sc.ω.AuxNs6603 h_step_3384 fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs1163 (sc.τ / 4) E (fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β)) →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P sc.n (aux_sym_998.toNNReal • a)
        (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {aux_sym_10135 : ℕ} (h_step_8192 : aux_sym_10135 = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    aux_sym_83 q₀ D.aux_sym_228 v aux_sym_10135 ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have h_step_34429 := h_step_4520
  obtain ⟨⟨he, -⟩, -, aux_sym_4200, h_step_49283, h_step_36290, h_step_34540, h_step_54150, h_step_12496, -⟩ := h_step_4520
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_step_22881 : 100000 ≤ 2000 * (aux_sym_9065 + 100) := by omega
  have h_step_36393 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_47831 : 0 < aux_sym_998 := lt_of_lt_of_le h_step_45916 h_step_6938
  have h_step_54627 : 0 < lo := lt_of_lt_of_le h_step_45916 h_step_38957
  have h_step_49722 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_step_38162 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := aux_le_lem_5278 hT h_step_38162
  have aux_sym_9068 : 3 ≤ k := aux_le_lem_2283 hT h_step_49722
  have h_step_17142 : 0 < k := by omega
  have h_step_31928 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have h_step_22640 : 0 ≤ hi / lo := div_nonneg (by linarith) h_step_54627.le
  have h_step_17569 : hi / lo ≤ sc.T := (aux_le_lem_2569 aux_sym_4786 h_step_31928.le h_step_28292).trans hq₀
  have h_step_33269 : (0 : ℝ) < aux_sym_4014 (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_26790 := AuxNs5429.aux_le_lem_1748 (T := sc.T) (e := sc.e) (τ := sc.τ) (aux_sym_4014 := aux_sym_4014 (.inr j)) (aux_sym_9563 := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT h_step_22881 sc.aux_sym_1729 he sc.fld_2523 (by positivity) h_step_4343 h_step_31928.le hq₀ h_step_33269 h_step_19525
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_step_19361 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * aux_sym_4014 (.inr j) / N := by positivity
  have h_step_31128 : 0 ≤ sc.τ / 4 := by have := sc.aux_sym_3445; positivity
  have aux_sym_8195 : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_step_26790, h_step_19361]
  have h_step_38156 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * aux_sym_4014 (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_step_26790, h_step_31128]
  obtain ⟨h_step_26848, aux_sym_959⟩ := AuxNs5429.card_le_lem_380 (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT h_step_36393 h_step_4343
    hcard (by positivity) le_rfl
  have h_step_15823 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.aux_sym_7862 P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_7542 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have aux_sym_5417 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [h_step_7542]) (sc.aux_sym_7862 P hP).2
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact aux_le_lem_7081 aux_sym_1930 aux_sym_5417 sc.log_fld_46
  have h_step_17974 : 1 < g.β * sc.T := aux_lt_lem_1229 h_step_10953 hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left aux_sym_4200 h_step_45916.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (aux_sym_9065 + 100)) := pow_lt_pow_right₀ h_step_17974 (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, h_step_36290]
  have h_step_51274 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (aux_sym_9065 + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (aux_sym_9065 + 100)) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h2 : sc.T ^ (2000 * (aux_sym_9065 + 100)) ≤ (g.β * sc.T) ^ (2000 * (aux_sym_9065 + 100)) :=
      pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953) _
    linarith only [h1, h2]
  have h_step_54295 : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← h_step_54150]
      push_cast
      have h_step_34886 : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := aux_le_lem_5497 hT
      linarith only [h_step_4343, hq₀, h_step_34886, h_step_51274, h_step_36290]
    have h1 := (h_step_12496 P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ := fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β) with h_step_49860
  have h_step_45997 : AuxNs2909 X := (aux_sym_3104.mp h_step_1663).1
  have h_step_21785 : Indep X (aux_sym_352 T₀ T₁) := (aux_sym_3104.mp h_step_1663).2.2
  have h_step_25688 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp h_step_45997.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (aux_sym_4014 β) => ((z.val : ℕ) : ℤ))
  have h_step_47763 : ∀ a, auxDef_10189 (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, auxDef_10189 (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have h_step_3873 : ∀ v : ZMod (q₀ : ℕ), aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      aux_sym_1850 X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      h_step_21785.mono (aux_sym_1069.aux_lem_22342 X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * aux_sym_4014 (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have aux_sym_1515 : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ aux_sym_4014 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have aux_sym_4223 : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have h_step_55522 : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg aux_sym_4223, abs_of_nonneg (by positivity)]
      exact mul_le_mul h_step_55522 aux_sym_1515 (by positivity) (by positivity)
    exact (aux_sym_4249.aux_sym_1256.aux_le_lem_4354 h_step_45997 hind hm).trans h_step_38156
  have h_step_48849 : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (h_step_36781 w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ h_step_3384 := by
    rw [h_step_25659]
    have := sc.ω.fld_258
    positivity
  have hv' : ∀ v, sc.ω.AuxNs6603 h_step_3384 fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold AuxNs26.AuxNs6603
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨h_step_55372, h1b⟩ := h_step_36781 w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have h_step_54248 := h_step_54295 P hP.1
    omega
  obtain ⟨h_step_23559, h_step_11447, h_step_42810⟩ := ne_zero_of_exp_nnreal_lem_2 (g := g) (n := sc.n) ha h_step_23016 aux_sym_4153 h_step_47831.le h_step_10953 hK'
  have h_step_16565 : ∀ α m μ, ((aux_sym_998.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (h_step_11447 α m μ).trans h_step_5902
  have aux_sym_969 : 2 * hi / k ≤ g.β / sc.T ^ 2 := aux_le_lem_5823 hT h_step_45916 hhi h_step_49722
  obtain ⟨hint', h_step_24109, -⟩ := ne_zero_of_nnreal_lem_4 (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (aux_sym_1872 := g.β * sc.T ^ 2) (k := k) h_step_47831 hhi h_step_17142 aux_sym_969 hint aux_sym_3898
  have hR₀ : ((⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := aux_le_lem_8969 hT h_step_10953 h_step_47831.le h_step_5902
  have h_step_42243 := AuxNs5429.aux_le_lem_10639 (c' := aux_sym_9065) (c := 2000 * (aux_sym_9065 + 100)) (R₀ := ⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) aux_sym_10160 h_step_49283 sc.aux_sym_1729 he sc.aux_sym_10381 sc.fld_1990 h_step_34540 h_step_47831.le h_step_5902 h_step_4343 hR₀
  have hε : ((k : ℝ) + 2) * h_step_3384 ≤ 1 / 2 := by rw [h_step_25659]; exact h_step_42243.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [h_step_3064 v]
    exact le_add_of_nonneg_left (by positivity)
  have aux_sym_1093 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have aux_sym_4053 : 100 ≤ g.β * sc.T ^ 2 := aux_le_lem_7520 hT h_step_10953
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
    exact mul_le_mul_of_nonneg_left (h1.trans h2) h_step_45916.le
  have aux_sym_1020 := of_zmod_lem_191 (c := 2000 * (aux_sym_9065 + 100)) (by omega) h_step_34429 j h_step_1663 hU₀ hU₁ hQb h_step_2016 h_step_19525
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_step_37396 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
  have h_step_7688 := card_option_le_of_zmod_lem_2 (w := w) (j := j) (b := aux_sym_998.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (aux_sym_1872 := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (h_step_47293 := sc.lo)
    (τ := sc.τ / 4) (h_step_25573 := (sc.T ^ 900)⁻¹) (ε := h_step_3384) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ aux_sym_9065)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := h_step_23559) (aux_sym_4053 := aux_sym_4053) (aux_sym_6184 := h_step_16565) (he₁ := he₁)
    (aux_sym_1093 := aux_sym_1093) (hsupp := h_step_42810) (aux_sym_9839 := h_step_15823) (hint := hint') (hk := aux_sym_9068) (aux_sym_3898 := h_step_24109)
    (hlo := h_step_10953.trans h_step_38957) (hlh := h_step_26770) (hhi := hhi) (hV := h_step_25688) (aux_sym_1020 := aux_sym_1020) (hτ := h_step_31128)
    (aux_sym_8195 := aux_sym_8195) (aux_sym_959 := aux_sym_959) (hc := hc) (aux_sym_5417 := h_step_754) (aux_sym_10702 := aux_sym_10702) (hg := h_step_5815) (hR := hR)
    (hfin := hfin) (hD := hD) (aux_sym_9320 := aux_sym_9320) (hε := hε) (hΛ := h_step_42243.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (h_step_1663 := h_step_1663) (hN := hN) (h_step_44881 := h_step_44881) (h_step_49748 := h_step_49748) (h_step_39105 := rfl) (h_step_47763 := h_step_47763) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (h_step_47564 := h_step_42245) (h_step_48849 := h_step_48849) (hv' := hv') (h_step_3873 := h_step_3873)
    (θ := 1 / sc.T) (hθ := hθ) (h_step_37396 := h_step_37396) (h_step_28292 := h_step_28292)
    (q := max aux_sym_10135 (2 * auxDef_4286 (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have h_step_12883 := aux_mono_lem_40 q₀ D.aux_sym_228 v (le_max_left aux_sym_10135 (2 * auxDef_4286 (g.β * sc.T ^ 2) sc.T))
  refine le_trans h_step_12883 (le_trans h_step_7688 ?_)
  rcases le_or_gt 0 (aux_sym_6032 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact aux_le_lem_6023 hT h_step_22640 h_step_17569 h0 h_step_26848
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * aux_sym_6032 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end aux_sym_9833
