module
public import Proofs.Topology.ZmodPrimeFilter
public import Proofs.Topology.TendstoEventuallyNhds6
public import Proofs.Finset.LogFinsetCardLe11
import Proofs.Measure.MeasureIntegrableIntegralLt3

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3623
open AuxNs1028 AuxNs1028.AuxNs5013 aux_sym_1256

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include hη aux_sym_600

theorem aux_sym_5122 : aux_sym_197 η ≤ η := by linarith [Real.add_one_le_exp (aux_sym_197 η), AuxNs4032.exp_le_lem_287 hη aux_sym_600]

theorem aux_le_lem_4367 (hx : 0 < x) : lo η x * aux_sym_197 η ≤ aux_sym_231 η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (AuxNs4032.aux_sym_10720 aux_sym_600 hx).le).trans_eq ?_
  rw [lo, aux_sym_231, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem aux_sym_6003 (hx : 0 < x) : aux_sym_231 η x ≤ (1 + η) * lo η x := by
  rw [lo, aux_sym_231, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem sum_le_lem_208 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * aux_sym_197 η ≤ finsetSumDef_33 η Λ ∧ finsetSumDef_33 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * aux_sym_197 η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => aux_le_lem_4367 hη aux_sym_600 (hΛ l hl),
    Finset.sum_le_sum fun l hl => (AuxNs4032.aux_le_lem_3509 hη aux_sym_600 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_le_lem_170 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * aux_sym_197 η ≤ finsetSumDef_40 η Λ ∧ finsetSumDef_40 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * aux_sym_197 η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := AuxNs4032.aux_sym_10720 aux_sym_600 (hΛ l hl)
    have le := AuxNs4032.aux_sym_8545 hη (hΛ l hl)
    rw [show (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 = (aux_sym_231 η l + lo η l) / 2 * (aux_sym_231 η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (aux_le_lem_4367 hη aux_sym_600 (hΛ l hl)) (mul_nonneg pos.le (AuxNs4032.aux_le_lem_9053 hη aux_sym_600))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [aux_sym_6003 hη aux_sym_600 (hΛ l hl)])
      (AuxNs4032.aux_le_lem_3509 hη aux_sym_600 (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_nhds_of_eventually_lem_8 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + aux_sym_36 J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendsto_nhds_lem_144.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J aux_sym_5952 => ?_) (h.mono fun J aux_sym_5952 => ?_)
  · exact div_le_div_of_nonneg_right aux_sym_5952.1 (hl J)
  · exact (div_le_div_of_nonneg_right aux_sym_5952.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include h0 h1 hη aux_sym_600

theorem aux_nonempty_lem_72 (hL : 0 < L) (small : 3 * η < 1 - θ) : (aux_sym_8493 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := sum_le_lem_95 h0 h1 hη aux_sym_600 hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem aux_mem_lem_2692 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ aux_sym_8493 θ η L, aux_sym_3054 η l ⊆ aux_decl_165 p := by
  intro l hl
  obtain ⟨low, high⟩ := aux_le_lem_2175 h0 h1 hη aux_sym_600 (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem card_le_lem_118 : (aux_sym_8493 θ η L).card * aux_sym_197 η ≤ 2 :=
  (mul_le_mul (card_le_lem_288 h0 h1 hη aux_sym_600) (aux_sym_5122 hη aux_sym_600) (AuxNs4032.aux_le_lem_9053 hη aux_sym_600) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure AuxNs5031 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : AuxNs5297 W n) : Prop where
  aux_sym_9699 : ZmodDistNnrealStruct ζ' (finsetSumDef_40 η Λ) (finsetSumDef_33 η Λ) lam
  exact : AuxNs124 ζ' (finsetSumDef_40 η Λ)
  aux_sym_3679 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem AuxNs5031.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ aux_sym_444 ξ : AuxNs5297 W n} (h : AuxNs5031 η Λ lam ζ' ζ) (e' : @aux_sym_444 = @ζ') (e : @ξ = @ζ) : AuxNs5031 η Λ lam aux_sym_444 ξ := by
  subst e' e
  exact h

theorem exists_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : AuxNs1114 W n η Λ} (h : AuxNs1004 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p)
    (card : Λ.card * aux_sym_197 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) : ∃ ζ', AuxNs5031 η Λ lam ζ' (aux_sym_2084 𝒥) := by
  obtain ⟨ζ', aux_sym_9699, exact, aux_sym_3679⟩ := h ne sub lam hl
  refine ⟨ζ', aux_sym_9699, exact, fun E a hE => le_of_sq_le_sq ((aux_sym_3679 E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem tendsto_eventually_le_lem {A : aux_sym_279} {d : AuxNs273 A} (hB : auxDef_3341 d fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AuxNs5031 (aux_sym_36 J) (Λ J) (aux_sym_7722 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => aux_sym_4666 J (Λ J) / aux_sym_7722 b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => aux_sym_8493 θ (aux_sym_36 J) (Real.log J ^ b)
  have aux_sym_9646 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * aux_sym_36 J < 1 - θ :=
    (tendsto_nhds_lem_144.const_mul 3).eventually_lt_const (by linarith)
  have aux_sym_7346 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n, AuxNs4072 d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AuxNs5031 (aux_sym_36 J) (Λ J) (aux_sym_7722 b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, aux_sym_9646, small, eventually_filter_le_lem_100 b one_pos, eventually_ge_atTop 2]
      with J aux_sym_5969 ht small range aux_sym_5952
    obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := aux_le_lem_2175 h0 h1 hη aux_sym_600 hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := aux_sym_5969 (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (aux_le_lem_2636 h0 hη aux_sym_600 hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' aux_sym_5309 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exists_of_prime_nnreal_lem (hKN P h.1 h.2).2 hη.le (aux_nonempty_lem_72 h0 h1 hη aux_sym_600 hL small)
        (aux_mem_lem_2692 h0 h1 hη aux_sym_600 low (high.trans h.1)) (card_le_lem_118 h0 h1 hη aux_sym_600) (lam := aux_sym_7722 b J)
        fun l hl => (mem l hl).2.trans aux_le_lem_9632
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then aux_sym_2084 (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (card_le_lem_288 h0 h1 hη aux_sym_600).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [aux_sym_36, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (aux_sym_5309 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := aux_sym_7346.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_nhds_of_eventually_lem_19 (by omega) 2 (aux_sym_9646.mono fun J ht => ?_), ?_⟩
  · exact sum_le_lem_276 h0 h1 (aux_lem_23256 ht).1 (aux_lem_23256 ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_nhds_of_eventually_lem_19 (b := b) (by omega) 1 (f := fun J => aux_sym_4666 J (Λ J))
      (aux_sym_9646.mono fun J ht => by
        simpa only [pow_one] using sum_le_lem_95 h0 h1 (aux_lem_23256 ht).1 (aux_lem_23256 ht).2 (by positivity))

end aux_sym_4249.AuxNs4096.AuxNs3623
