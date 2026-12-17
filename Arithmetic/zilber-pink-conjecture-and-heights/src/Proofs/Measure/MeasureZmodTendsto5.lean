module
public import Proofs.Topology.TendstoEventuallyNhds21
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeFilterMem2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open AuxNs6363

variable {A : aux_sym_279} {d : AuxNs273 A} {R : AuxNs6363} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) R.n} {κ : ℝ}

theorem aux_sym_6637 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.aux_sym_5952.eventually h)

private theorem eventually_of_filter_lem_2 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.filterComapDef, q (R.J p.1) :=
  R.tendsto_filter_lem_3.eventually (aux_sym_6637 h)

theorem eventually_le_lem_42 :
    ∀ᶠ p in R.filterComapDef, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [eventually_of_filter_lem_2 (R := R) (eventually_ge_atTop 1), (R.prime_eventually_iff_lem (q :=
      fun p => (p.2 : ℕ) ∈ R.aux_sym_3054 p.1)).2 (R.eventually_mem_lem_5.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.aux_lem_5941 hw h1).2.1, (R.aux_lem_5941 hw h1).2.2.1⟩

theorem eventually_le_lem_32 : ∀ᶠ p in R.filterComapDef, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_of_filter_lem_2 (R := R) (eventually_ge_atTop 1), eventually_le_lem_42] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem eventually_of_filter_lem_3 (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterComapDef,
    ZmodDistNnrealStruct (ζ (R.J p.1) p.2) (aux_sym_10288 (R.J p.1) (Λ (R.J p.1))) (aux_sym_4666 (R.J p.1) (Λ (R.J p.1))) (aux_sym_7722 b
        (R.J p.1)) := by
  filter_upwards [eventually_of_filter_lem_2 hT, eventually_le_lem_42] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine sum_mem_of_nnreal_lem_2 _ _ (aux_lem_23256 ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using aux_le_lem_9632

theorem eventually_filter_le_of_tendsto_lem_2 (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → aux_sym_36 J * (R.n * aux_sym_10288 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (aux_sym_7722 b J : ℝ) ^ 2 / P ≤
      ε * (aux_sym_7722 b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => aux_sym_36 J * R.n * (aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (tendsto_nhds_lem_144.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_lem_253 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 aux_sym_5952 P hP
  have ht := hT.aux_sym_9646
  have aux_sym_7560 : (0 : ℝ) < (aux_sym_7722 b J : ℝ) ^ 2 := by
    have := le_of_log_lem_42 (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : aux_sym_36 J * (R.n * aux_sym_10288 J (Λ J)) ≤ ε / 2 * (aux_sym_7722 b J : ℝ) ^ 2 := by
    have e : aux_sym_36 J * (R.n * aux_sym_10288 J (Λ J)) = aux_sym_36 J * R.n * (aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) *
        (aux_sym_7722 b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le aux_sym_7560.le
  have B : c * ((Λ J).card + 1) ^ 2 * (aux_sym_7722 b J : ℝ) ^ 2 / P ≤ ε / 2 * (aux_sym_7722 b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (aux_sym_7722 b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (aux_sym_7722 b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ aux_sym_5952 hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) aux_sym_7560.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (aux_sym_7722 b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (aux_sym_7722 b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le aux_sym_7560.le
  linarith

theorem eventually_of_tendsto_nhds_lem (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (aux_sym_8036 : α ≠ γ)
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterComapDef,
      aux_sym_2011 (ζ (R.J p.1) p.2) (aux_sym_10288 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (aux_sym_7722 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := prime_finset_le_of_nnreal_lem aux_sym_8036 a ha k
  filter_upwards [eventually_of_filter_lem_2 hT, eventually_le_lem_42, eventually_le_lem_32, eventually_of_filter_lem_2 (eventually_filter_le_of_tendsto_lem_2 hT hκ c hε),
    eventually_of_filter_lem_2 (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP h_step_1806 hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (aux_sym_36 (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (aux_sym_7722 b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (aux_lem_23256 ht).1 (aux_lem_23256 ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans aux_le_lem_9632⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, h_step_1806 _ hJP]

theorem zmod_lem_126 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, AuxNs2909 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterComapDef, (aux_sym_297 fun ω => ∃ α, E p α ω ≠ (aux_sym_1256.aux_decl_140 (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => zmod_exp_le_lem_7 (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have aux_sym_7269 : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht aux_sym_5952 P y hP0 hP hy
    have h_step_38518 : Real.exp (Real.log J) = J := Real.exp_log aux_sym_5952
    have aux_sym_1413 : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, h_step_38518]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [eventually_of_filter_lem_2 aux_sym_7269, eventually_le_lem_42, R.tendsto_filter_lem_3.eventually hz.1] with p hb hw hm
  have h_step_18726 : 0 ≤ z p.1 := (by unfold AuxNs6363.logDef_34; positivity : 0 ≤ R.logDef_34 p.1).trans hm
  refine (hle p h_step_18726).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem of_tendsto_eventually_lem {ι : Type} {l : Filter ι} {J f : ι → ℝ} (aux_sym_5952 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (aux_sym_7722 b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have aux_sym_5417 := Real.tendsto_log_atTop.comp aux_sym_5952
  filter_upwards [h, aux_sym_5417.eventually_gt_atTop 0, aux_sym_5417.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * aux_sym_7722 b (J x) := by
      gcongr
      exact aux_le_lem_9632

theorem aux_le_lem_6705 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem aux_le_lem_8220 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := aux_le_lem_6705 ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have aux_sym_3644 : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : auxDef_6683} {y : ℕ → A.M.F} {aux_sym_8494 : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem aux_lem_6996 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (aux_sym_9610 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (aux_sym_9610 i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (aux_sym_9610 i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem eventually_filter_exists_lem_2 (hA : d.aux_decl_646 c) (hT : ∀ᶠ J in atTop,
    AuxNs4072 d b C J (Λ J) (ζ J)) (hz : R.AuxNs2477 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (aux_sym_8494 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (aux_sym_1256.aux_decl_140 (z
            i) 0) (y i) (aux_sym_8494 i)
          (err i) := by
  obtain ⟨aux_sym_2099, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.AuxNs1526 x.1 ∧ aux_sym_10033.AuxNs2652 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ZmodDistLogStruct d c b C (R.J i)
        (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (aux_sym_1256.aux_decl_140 (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [aux_sym_6637 hT, aux_sym_2099, hmax, aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      aux_sym_6637 (eventually_ge_atTop 0)] with i hT aux_sym_2099 hmax hC aux_sym_5952
    have ht := hT.aux_sym_9646
    unfold AuxNs6363.logDef_34 at aux_sym_2099
    have h_step_18726 : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans aux_sym_2099
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, aux_sym_8494, err, h1, h2⟩ := hT.aux_exists_lem_80 hA j lo hi (aux_sym_1256.aux_lem_12322 aux_sym_5952 h_step_18726
        0)
    exact ⟨(y, aux_sym_8494, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := aux_lem_6996
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.AuxNs1526 x.1 ∧
        aux_sym_10033.AuxNs2652 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), aux_sym_279.AuxNs1526.aux_sym_256, aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem aux_sym_33 (hc : 0 ≤ c) (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) /
    (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.AuxNs2477 z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (aux_sym_8494 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.aux_decl_53 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have aux_sym_8307 : Tendsto R.J (R.U : Filter ℕ) atTop := R.aux_sym_5952.mono_left R.hU
  have h_step_27649 := Real.tendsto_log_atTop.comp aux_sym_8307
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h_step_27649)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have aux_sym_3795 : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) := by
    obtain ⟨aux_sym_2099, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [aux_sym_2099, hmax, aux_sym_6637 (eventually_gt_atTop 0)] with i h1 h2 aux_sym_5952
      unfold AuxNs6363.logDef_34 at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) aux_sym_5952.le, (div_le_iff₀ aux_sym_5952).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have h_step_42169 : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((tendsto_nhds_lem_253 _).const_mul 2).add ((tendsto_nhds_lem_253 _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp aux_sym_8307)
    · filter_upwards [aux_sym_6637 (eventually_gt_atTop 0),
        aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i aux_sym_5952 ht
      positivity
    · filter_upwards [aux_sym_6637 (eventually_gt_atTop 0),
        aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i aux_sym_5952 ht
      have hl : (1 : ℝ) ≤ (aux_sym_7722 b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (le_of_log_lem_42 ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) aux_sym_5952 (le_mul_of_one_le_left aux_sym_5952.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp aux_sym_8307)).mul aux_sym_3795).add h_step_42169
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, aux_sym_6637 (eventually_gt_atTop 0),
      aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs aux_sym_5952 ht T
  have hl : (0 : ℝ) < (aux_sym_7722 b (R.J i) : ℝ) := zero_lt_one.trans_le (le_of_log_lem_42 ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem aux_sym_5199 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (aux_sym_8494 i) (err i))
    (aux_sym_3781 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)} (aux_sym_4795 : ∀ p,
        AuxNs2909 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterComapDef, (aux_sym_297 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
      fun p => (aux_sym_7722 b (R.J p.1) : ℝ) := by
  have aux_sym_8307 : Tendsto R.J (R.U : Filter ℕ) atTop := R.aux_sym_5952.mono_left R.hU
  have h_step_28393 : ∀ᶠ p in R.filterComapDef, (p.2 : ℕ) ∉ aux_sym_8494 p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_nhds_lem_130.comp aux_sym_8307).pow 3).const_mul 2
    have := R.eventually_of_tendsto_nhds_lem_3 aux_sym_8494 _ hδ (h.mono fun i hi => hi.card_fld_2)
    exact (R.prime_eventually_iff_lem (q := fun p => (p.2 : ℕ) ∉ aux_sym_8494 p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.filterComapDef, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.eventually_le_of_filter_log_lem err (h.mono fun i hi => hi.aux_sym_4207) aux_sym_3781
  refine of_tendsto_eventually_lem (aux_sym_8307.comp R.tendsto_filter_lem_3) ?_
  filter_upwards [R.tendsto_filter_lem_3.eventually h, eventually_le_lem_42, h_step_28393, small, hat,
    eventually_of_filter_lem_2 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    eventually_of_filter_lem_2 (R := R) (eventually_filter_le_lem_100 (b + 5) one_pos), eventually_of_filter_lem_2 (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw h_step_21078 h_step_1806 hp ht aux_sym_5406 h_step_21241
  have aux_sym_5952 : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at aux_sym_5406
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.aux_sym_4207 p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one aux_sym_5952).2 h_step_21241
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 h_step_21078 (E p) (aux_sym_4795 p) hp).trans (aux_le_lem_8220 ht hb he)

theorem aux_lem_477 (hA : d.aux_decl_646 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.AuxNs2477 z) (j :
        Fin R.n) :
    ∃ (L : auxDef_6683) (y : ℕ → A.M.F) (E : _), R.AuxNs131 L z ∧ aux_sym_7570 d R (fun i => aux_sym_7722 b (R.J i)) y ∧
      aux_sym_10758 R.U (fun i => d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.aux_decl_53 z ∧
      R.aux_sym_7357 (fun _ : Unit => L) E ∧
      (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
        fun p => (aux_sym_7722 b (R.J p.1) : ℝ) := by
  obtain ⟨y, aux_sym_8494, err, hy, hs⟩ := eventually_filter_exists_lem_2 hA hT hz j
  obtain ⟨g, hg, hle⟩ := aux_sym_33 hA.nonneg hκ hz hs
  obtain ⟨E, aux_sym_4795, hat⟩ := zmod_lem_126 hz
  have aux_sym_8307 : Tendsto R.J (R.U : Filter ℕ) atTop := R.aux_sym_5952.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.aux_decl_53 z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.aux_decl_53 z)])
  have h_step_3342 : ∀ i, 0 ≤ d.D (y i) := fun i => d.aux_sym_3481 (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        aux_sym_6637 (eventually_gt_atTop 0)]
      with i hi hg hl aux_sym_5952
    have pos : 0 < (aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := le_of_log_lem_42 (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have aux_sym_3781 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        aux_sym_6637 (eventually_ge_atTop M),
      aux_sym_6637 (eventually_filter_le_lem_100 (2 * b + 2) one_pos)] with i hb hl aux_sym_5952 aux_sym_5406 T
    rw [Real.rpow_one] at aux_sym_5406
    have hJ1 : 1 ≤ R.J i := hM.trans aux_sym_5952
    have aux_sym_1247 : (aux_sym_7722 b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_le_lem_123 hl) 2).trans
        (by rw [← pow_mul]; convert aux_sym_5406 using 2; ring)
    calc _ ≤ M * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, h_step_3342 i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => aux_sym_1256.aux_decl_140 (z i) 0, y, E, ⟨fun _ i => aux_lem_12930 (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall aux_sym_4795, ?_⟩, aux_sym_5199 hb hs aux_sym_3781 aux_sym_4795 hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold AuxNs6363.logDef_34 at hi
    rw [AuxNs594.measure_eq_lem_11 (aux_lem_12930 (z i))]
    exact (le_antisymm (aux_le_lem_8693 ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [aux_sym_6637 (eventually_filter_le_lem_100 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine of_tendsto_eventually_lem aux_sym_8307 ?_
    filter_upwards [hs, aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := aux_le_lem_6705 hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (h_step_3342 i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (h_step_3342 i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, eventually_of_filter_lem_2 (R := R) (eventually_ge_atTop 1)] with p hp aux_sym_5952
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ aux_sym_5952) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end aux_sym_4249.AuxNs1028.AuxNs5013
