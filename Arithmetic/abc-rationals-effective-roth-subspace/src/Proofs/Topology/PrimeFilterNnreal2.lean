import Proofs.Topology.PrimeFilterLogDefs
import Proofs.General.AuxLemmas1336
import Proofs.Norm.ZmodPrimeNormLe3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def primeNnrealFinsetDef_3 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ),
  𝒥.zmodDistNnrealDef_4 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 η x ≤ l) → 2 * k + 8 ≤ p →
  aux_sym_2011 (aux_sym_2084 𝒥) (∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) α γ a k
    (η * (n * ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def nnrealSumDef_12 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n),
  (∀ P ∈ primeFinsetDef_10 W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    aux_sym_2011 (W.aux_sym_5969 P) (aux_sym_10288 W.scale W.logFinsetDef_4) α γ a k (W.aux_sym_3088 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.aux_sym_3088 k s ∧
      W.aux_sym_3088 k s ≤ n * ((aux_sym_7722 W.fld_506 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.logDef_146 ^ 2)

def auxDef_5946 : Prop := primeNnrealFinsetDef_3 → nnrealSumDef_12

theorem aux_lem_27929 : primeNnrealFinsetDef_3 := by
  intro n σ _ _ α γ aux_sym_8036 a ha k p _ _ W η Λ 𝒥 l hK hη aux_sym_600 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_step_42243, parts⟩ := AuxNs4032.nnreal_finset_le_lem_8 aux_sym_8036 ha
  have dep : ∀ (l : Λ) m, aux_sym_5807 (fun j => AuxNs4032.aux_sym_10485 η Λ a (α, l, j)) (m + 1) ≤
      aux_sym_5807 (fun j => AuxNs4032.aux_sym_10485 η Λ a (γ, l, j)) m := fun l m => by
    rw [AuxNs4032.eq_of_nnreal_lem_215, AuxNs4032.eq_of_nnreal_lem_215]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, aux_sym_2084 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (AuxNs4032.aux_sym_215 E α γ (zmodDef_112 (N v))) (AuxNs4032.aux_sym_10485 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := AuxNs4032.zmod_eq_lem_255 (N v)
    simpa only [one_mul, AuxNs4032.aux_lem_6156] using AuxNs4032.eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := AuxNs4032.aux_lem_477 hs
  simp only [label]
  rw [AuxNs4032.aux_lem_6156, AuxNs4032.aux_lem_6156, AuxNs4032.eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 hβ hχ dep,
    AuxNs4032.eq_of_nnreal_lem_128 𝒥 hE, h_step_42243,
    AuxNs4032.finset_eq_of_zmod_lem_5 hN fun t => 𝒥.comb (AuxNs4032.aux_sym_215 E α γ t) (AuxNs4032.aux_sym_10485 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := AuxNs4032.aux_lem_29263 𝒥 hE aux_sym_8036 hK hη aux_sym_600 hl (b := AuxNs4032.aux_sym_10485 η Λ b)
    (fun l m => by simp only [AuxNs4032.aux_sym_10411, AuxNs4032.eq_of_nnreal_lem_215, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (AuxNs4032.sum_le_of_zmod_finset_lem_12 (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      AuxNs4032.card_sum_le_of_nnreal_lem_2 𝒥 (AuxNs4032.aux_lem_14401 hE aux_sym_8036 t) hη aux_sym_600 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (AuxNs4032.aux_le_lem_9053 hη aux_sym_600)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := AuxNs4032.aux_le_lem_2929 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (AuxNs4032.card_le_lem_135 hη aux_sym_600 hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem aux_le_lem_4489 {J : ℝ} {P : Nat.Primes} (hP : P ∈ primeFinsetDef_10 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold primeFinsetDef_10 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem aux_le_lem_5894 {n k t J lam aux_sym_10288 m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (h_step_29808 : 0 ≤ aux_sym_10288) (h_step_15010 : aux_sym_10288 ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * aux_sym_10288) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * aux_sym_10288) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have aux_sym_5952 : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * aux_sym_10288) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem aux_lem_28692 : auxDef_5946 := by
  intro h_step_20556 A d n W
  have hT := W.aux_sym_7346
  have hη := aux_lem_23256 hT.aux_sym_9646
  obtain ⟨𝒥, h_step_6528, -⟩ := hT.aux_sym_5969
  have hl : ∀ x ∈ W.logFinsetDef_4, 0 < x ∧
      aux_sym_1256.aux_sym_231 (aux_sym_36 W.scale) x ≤ ((aux_sym_7722 W.fld_506 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans aux_le_lem_9632⟩
  refine ⟨fun P hP σ _ _ α γ a k aux_sym_8036 ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := aux_le_lem_4489 hP
    obtain ⟨hK, hζ⟩ := h_step_6528 P h₁ h₂
    have key := h_step_20556 aux_sym_8036 a ha k P (A.res P) (aux_sym_36 W.scale) W.logFinsetDef_4 (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold AuxNs3457.aux_sym_3088
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.logDef_146 := W.aux_sym_9646.fld_2889.2.1
    have htJ : W.logDef_146 ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.aux_sym_9646.fld_2533
    obtain ⟨hκ, h_step_23162, -, hX⟩ := aux_lem_14258 W
    exact aux_le_lem_5894 (t := W.logDef_146) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (h_step_23162.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end aux_sym_4781
