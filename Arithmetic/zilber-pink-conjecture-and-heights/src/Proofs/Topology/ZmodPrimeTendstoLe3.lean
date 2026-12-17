module
public import Proofs.Topology.ZmodPrimeFilter21
public import Proofs.Topology.TendstoEventuallyNhds21
public import Proofs.Finset.LogFinsetCardLe24
import Proofs.Measure.MeasureIntegrableIntegralLt7

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3623
open AuxNs1028 AuxNs1028.AuxNs5013 aux_sym_1256

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include hη aux_sym_600

theorem aux_sym_5122 : aux_sym_197 η ≤ η := by
  linarith [Real.add_one_le_exp (aux_sym_197 η), AuxNs4032.exp_le_lem_287 hη aux_sym_600]

theorem aux_le_lem_4367 (hx : 0 < x) : lo η x * aux_sym_197 η ≤ aux_sym_231 η x - lo η x := by
  have ratio : aux_sym_231 η x = lo η x * Real.exp (aux_sym_197 η) := by
    rw [aux_sym_197, Real.exp_log (div_pos (by linarith) (by linarith)), lo, aux_sym_231, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (aux_sym_197 η)) (AuxNs4032.aux_sym_10720 aux_sym_600 hx).le]

theorem aux_sym_6003 (hx : 0 < x) : aux_sym_231 η x ≤ (1 + η) * lo η x := by
  rw [aux_sym_231, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem aux_le_lem_7690 (hx : 0 < x) : lo η x ^ 2 * aux_sym_197 η ≤ (aux_sym_231 η x ^ 2 - lo η x ^ 2) / 2 ∧
    (aux_sym_231 η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * aux_sym_197 η) := by
  have a₀ := AuxNs4032.aux_sym_10720 aux_sym_600 hx
  have h₁ := aux_le_lem_4367 hη aux_sym_600 hx
  have h₂ := AuxNs4032.aux_le_lem_3509 hη aux_sym_600 hx
  have h₃ := aux_sym_6003 hη aux_sym_600 hx
  have s₀ := AuxNs4032.aux_sym_8545 hη hx
  have w₀ := AuxNs4032.aux_le_lem_9053 hη aux_sym_600
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (aux_sym_231 η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ aux_sym_231 η x + lo η x),
      mul_le_mul_of_nonneg_left (show aux_sym_231 η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * aux_sym_197 η)]

theorem sum_le_lem_208 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * aux_sym_197 η ≤ finsetSumDef_33 η Λ ∧
      finsetSumDef_33 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * aux_sym_197 η := by
  rw [finsetSumDef_33, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => aux_le_lem_4367 hη aux_sym_600 (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (AuxNs4032.aux_le_lem_3509 hη aux_sym_600 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_le_lem_170 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * aux_sym_197 η ≤ finsetSumDef_40 η Λ ∧
      finsetSumDef_40 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * aux_sym_197 η := by
  rw [finsetSumDef_40, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (aux_le_lem_7690 hη aux_sym_600 (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (aux_le_lem_7690 hη aux_sym_600 (hΛ l hl)).2⟩

end Windows

theorem tendsto_nhds_of_eventually_lem_8 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + aux_sym_36 J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + aux_sym_36 J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add AuxNs5013.tendsto_nhds_lem_144).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J aux_sym_5952 => div_le_div_of_nonneg_right aux_sym_5952.1 (hl J)
  · exact h.mono fun J aux_sym_5952 => (div_le_div_of_nonneg_right aux_sym_5952.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include h0 h1 hη aux_sym_600

theorem aux_nonempty_lem_72 (hL : 0 < L) (small : 3 * η < 1 - θ) : (aux_sym_8493 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := sum_le_lem_95 h0 h1 hη aux_sym_600 hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem aux_mem_lem_2692 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ aux_sym_8493 θ η L, aux_sym_3054 η l ⊆ aux_decl_165 p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := aux_le_lem_2175 h0 h1 hη aux_sym_600 (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem card_le_lem_118 : (aux_sym_8493 θ η L).card * aux_sym_197 η ≤ 2 := by
  exact (mul_le_mul (card_le_lem_288 h0 h1 hη aux_sym_600) (aux_sym_5122 hη aux_sym_600) (AuxNs4032.aux_le_lem_9053 hη aux_sym_600)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure AuxNs5031 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : AuxNs5297 W n) : Prop where
  aux_sym_9699 : ZmodDistNnrealStruct ζ' (finsetSumDef_40 η Λ) (finsetSumDef_33 η Λ) lam
  exact : AuxNs124 ζ' (finsetSumDef_40 η Λ)
  aux_sym_3679 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem AuxNs5031.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ aux_sym_444 ξ : AuxNs5297 W n} (h : AuxNs5031 η Λ lam ζ' ζ) (e' : @aux_sym_444 = @ζ')
    (e : @ξ = @ζ) : AuxNs5031 η Λ lam aux_sym_444 ξ := by
  subst e' e
  exact h

theorem exists_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : AuxNs1114 W n η Λ} (h : AuxNs1004 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) (card : Λ.card * aux_sym_197 η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) : ∃ ζ', AuxNs5031 η Λ lam ζ' (aux_sym_2084 𝒥) := by
  obtain ⟨ζ, zeta, exact, aux_sym_3679⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := aux_sym_3679 E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem tendsto_eventually_le_lem {A : aux_sym_279} {d : AuxNs273 A}
    (hB : auxDef_3341 d fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          AuxNs5031 (aux_sym_36 J) (Λ J) (aux_sym_7722 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => aux_sym_4666 J (Λ J) / aux_sym_7722 b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, h_step_52102, h_step_51704⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b h_step_51704
  have hb : b ≠ 0 := by omega
  have aux_sym_9646 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [eventually_filter_le_lem_100 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h aux_sym_5952
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := AuxNs5297 (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, AuxNs5297]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := aux_sym_8493 θ (aux_sym_36 J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), AuxNs4072 d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          AuxNs5031 (aux_sym_36 J) (Λ J) (aux_sym_7722 b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, aux_sym_9646, (AuxNs5013.tendsto_nhds_lem_144.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (tendsto_log_lem hb).eventually_ge_atTop 27, below]
      with J aux_sym_5952 h3 hs h_step_19903 hp
    obtain ⟨aux_sym_5940, aux_sym_2271⟩ := aux_lem_23256 h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := aux_le_lem_2175 h0 h1 aux_sym_5940 aux_sym_2271 hL
    obtain ⟨𝒥, hK, lifts⟩ := aux_sym_5952 (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [aux_sym_231]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (aux_le_lem_2636 h0 aux_sym_5940 aux_sym_2271 hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @aux_sym_2084 _ _ _ _ _ _ _ (𝒥 P h h') ∧ AuxNs5031 (aux_sym_36 J) (Λ J) (aux_sym_7722 b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := exists_of_prime_nnreal_lem (hK P h.1 h.2).2 aux_sym_5940.le
            (aux_nonempty_lem_72 h0 h1 aux_sym_5940 aux_sym_2271 hL hs)
            (aux_mem_lem_2692 h0 h1 aux_sym_5940 aux_sym_2271 h_step_19903 (by linarith [h.1])) (card_le_lem_118 h0 h1 aux_sym_5940 aux_sym_2271)
            (lam := aux_sym_7722 b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans aux_le_lem_9632
          exact ⟨(@aux_sym_2084 _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (card_le_lem_288 h0 h1 aux_sym_5940 aux_sym_2271).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [AuxNs5013.aux_sym_36, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, h_step_52102, hz, ?_, ?_⟩
  · exact tendsto_nhds_of_eventually_lem_19 hb 2 (f := fun J => aux_sym_10288 J (Λ J))
      (aux_sym_9646.mono fun J ht => sum_le_lem_276 h0 h1 (aux_lem_23256 ht).1 (aux_lem_23256 ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using tendsto_nhds_of_eventually_lem_19 hb 1 (f := fun J => aux_sym_4666 J (Λ J))
      (aux_sym_9646.mono fun J ht => by
        simpa only [pow_one] using sum_le_lem_95 h0 h1 (aux_lem_23256 ht).1 (aux_lem_23256 ht).2
          (pow_pos (by linarith) b))

end aux_sym_4249.AuxNs4096.AuxNs3623
