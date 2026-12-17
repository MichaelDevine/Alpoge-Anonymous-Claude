module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureZmodPrime190
import Proofs.Measure.MeasurableMeasureIntegrableLe76
import Proofs.Measure.MeasureIntegralLinIndepEq2
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasureZmodPrimeEq66
import Proofs.Measure.MeasureMatrixZmodEq22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 MeasurableMeasureNs71

section AuxNs1889

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}

private theorem zmod_of_nnreal_lem_5 {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    zmodNnrealDef_33 S n b E i j s =
      Cone.aux_decl_413 S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold zmodNnrealDef_33 zmodDef_11
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem aux_lem_15142 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    AuxNs2909 fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := aux_sym_4249.aux_sym_1256.AuxNs4970.aux_lem_19530 hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem sum_lem_132 {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end AuxNs1889

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem of_zmod_log_lem_2 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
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
    let x := zmodNnrealDef_33 S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, aux_sym_2804 (x s) ^ 2 = sumDef_93 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumDef_93 p n b - 2 * N.card * nnrealFinsetSumDef_4 p n (b none) (b (some (.inr j))) ≤
      aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (aux_sym_312 p N (auxDef_1360 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * aux_sym_1872 * T := by
  intro x
  have aux_sym_8036 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.aux_decl_413 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => zmod_of_nnreal_lem_5 S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), AuxNs2909 fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := aux_lem_15142 hE aux_sym_8036
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.zmod_lem_109 S hb aux_sym_8036 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne aux_sym_8036.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have aux_sym_6142 : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := aux_sym_8036.symm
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
  have hL : ∀ r, aux_sym_312 p N (auxDef_1360 x) r = aux_sym_312 p N (fun v => Cone.aux_decl_413 S n b (fun ω => Function.update
      (fun α => E α ω) none (aux_sym_4010 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_lem_16612 N r fun v aux_sym_6589 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd aux_sym_6589 h_step_45899
    | coe w =>
      rw [aux_sym_4249.aux_sym_10020.aux_sym_4274]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.aux_sym_6004 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have h_step_25907 : ∀ w : ZMod p, aux_sym_312 p N (auxDef_1360 x) w = (N.card : ℝ≥0) • Cone.aux_decl_413 S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.zmod_nnreal_lem S hW hb aux_sym_8036 hac hk hd h_step_10280 hE aux_sym_5944 hy w).trans ?_
    rw [aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_zero_lem_2115, aux_sym_4249.aux_sym_10020.aux_sym_4274]
    simp only [Int.cast_natCast]
    rfl
  have h_step_17142 : (0 : ℝ) < N.card := by exact_mod_cast aux_sym_6142
  have aux_sym_5417 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← aux_sym_4249.aux_sym_10020.aux_sym_2604, Cone.sum_eq_lem_225 S hb hb (hU _)]
    rfl
  · rw [aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_lem_11808 N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.card_sum_of_zmod_lem S hW hb aux_sym_8036 hac hk hd h_step_10280 hE aux_sym_5944 hy 0).symm
    rw [aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_zero_lem_2115]
    have h0 : aux_sym_2804 (0 : W.M.F) = 0 := by simp [aux_sym_2804]
    have hs := sum_lem_132 b aux_sym_8036 (b none - t) (b (some (.inr j)) + t) (fun a => Cone.aux_decl_156 p n a a)
    rw [h0, hs]
    have hg := aux_le_lem_8876 (p := p) (n := n) hW aux_sym_6142 hlo (hb none) (hb _) (fun m μ => hint m μ) aux_sym_3898
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * nnrealFinsetSumDef_4 p n (b none) (b (some (.inr j)))) =
        2 * N.card * nnrealFinsetSumDef_4 p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold sumDef_93
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have aux_sym_1515 : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ aux_sym_1515, h_step_25907, hxs, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
    have hst := aux_lem_13585 aux_sym_6142 hlo hlh (hb none) (hb _) (fun m μ => hint m μ) aux_sym_3898
    have hA : ∀ β, AuxNs5949 n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne aux_sym_8036] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have aux_sym_2202 : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := aux_le_lem_1413 (a := b none) (c := b (some (.inr j))) aux_sym_6142 hlo hlh aux_sym_3898 m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have aux_sym_9449 := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg aux_sym_9449]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne aux_sym_8036, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg aux_sym_9449]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) h_step_17142.le
    have hsum : ∑ β, Cone.aux_sym_6029 p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.aux_sym_6029 p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => aux_le_lem_7963 (aux_sym_2202 β)
        _ = _ := by simp
    have key := (Cone.dist_sum_eq_lem_10 S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.aux_decl_413 S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.aux_decl_413 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have h_step_54353 : 0 ≤ X := dist_nonneg
    have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have h_step_32623 : hi ^ 2 ≤ aux_sym_1872 ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * aux_sym_1872) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * aux_sym_1872 ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) h_step_32623 (sq_nonneg _) (by positivity)
        _ = (T * aux_sym_1872) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end aux_sym_9833
