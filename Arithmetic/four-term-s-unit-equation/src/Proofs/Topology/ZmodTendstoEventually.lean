module

public import Proofs.Topology.TendstoEventuallyNhds6
public import Proofs.Measure.MeasureTendstoEventuallyDefs2
public import Proofs.Measure.MeasurePrimeFilterMem

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open AuxNs6363

variable {A : aux_sym_279} {d : AuxNs273 A} {R : AuxNs6363} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) R.n} {κ : ℝ}

theorem aux_sym_6637 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendsto_filter_lem_9.eventually h

theorem eventually_le_lem_42 :
    ∀ᶠ p in R.filterComapDef, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.prime_eventually_iff_lem]
  filter_upwards [R.eventually_mem_lem_5, R.tendsto_filter_lem_16.eventually (aux_sym_6637 (eventually_ge_atTop 1))] with p h aux_sym_5952 _
  exact ⟨(R.aux_lem_5941 h aux_sym_5952).2.1, (R.aux_lem_5941 h aux_sym_5952).2.2.1⟩

theorem eventually_le_lem_32 : ∀ᶠ p in R.filterComapDef, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_le_lem_42, R.tendsto_filter_lem_3.eventually (aux_sym_6637 (eventually_ge_atTop 1))] with p h aux_sym_5952
  exact (le_self_pow₀ aux_sym_5952 (by norm_num)).trans h.1

theorem eventually_of_filter_lem_3 (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterComapDef,
    ZmodDistNnrealStruct (ζ (R.J p.1) p.2) (aux_sym_10288 (R.J p.1) (Λ (R.J p.1))) (aux_sym_4666 (R.J p.1) (Λ (R.J p.1))) (aux_sym_7722 b (R.J p.1)) := by
  filter_upwards [eventually_le_lem_42, R.tendsto_filter_lem_3.eventually (aux_sym_6637 hT)] with p aux_sym_3054 h
  obtain ⟨𝒥, hζ, -⟩ := h.aux_sym_5969
  have := sum_mem_of_nnreal_lem_2 (𝒥 p.2 aux_sym_3054.1 aux_sym_3054.2) (aux_sym_7722 b (R.J p.1)) (aux_lem_23256 h.aux_sym_9646)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans aux_le_lem_9632⟩
  rwa [← (hζ p.2 aux_sym_3054.1 aux_sym_3054.2).2] at this

theorem eventually_filter_le_of_tendsto_lem_2 (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → aux_sym_36 J * (R.n * aux_sym_10288 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (aux_sym_7722 b J : ℝ) ^ 2 / P ≤
      ε * (aux_sym_7722 b J : ℝ) ^ 2 := by
  have small := (tendsto_nhds_lem_144.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_nhds_lem_253 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le aux_sym_5952 P hP
  have lam := le_of_log_lem_42 (b := b) h.aux_sym_9646
  have ht := h.aux_sym_9646
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (aux_sym_5952.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem eventually_of_tendsto_nhds_lem (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (aux_sym_8036 : α ≠ γ)
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterComapDef,
      aux_sym_2011 (ζ (R.J p.1) p.2) (aux_sym_10288 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (aux_sym_7722 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := prime_finset_le_of_nnreal_lem aux_sym_8036 a ha k
  filter_upwards [eventually_le_lem_42, eventually_le_lem_32, R.tendsto_filter_lem_3.eventually (aux_sym_6637 (hT.and ((eventually_filter_le_of_tendsto_lem_2 hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p aux_sym_3054 hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.aux_sym_5969
  have main := hc p.2 _ _ _ (𝒥 p.2 aux_sym_3054.1 aux_sym_3054.2) (aux_sym_7722 b (R.J p.1)) (hζ _ _ _).1 (aux_lem_23256 h.aux_sym_9646).1
    (aux_lem_23256 h.aux_sym_9646).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans aux_le_lem_9632⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 aux_sym_3054.1 aux_sym_3054.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem zmod_lem_126 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, AuxNs2909 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterComapDef, (aux_sym_297 fun ω => ∃ α, E p α ω ≠ (aux_sym_1256.aux_decl_140 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E aux_sym_4795 hE using fun p : ℕ × Nat.Primes => zmod_exp_le_lem_7 (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, aux_sym_4795, ?_⟩
  have power : ∀ᶠ p in R.filterComapDef, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logDef_34 p.1) :=
    AuxNs594.eventually_exp_le_lem (R := { R with n := R.n + 1 })
  filter_upwards [power, eventually_le_lem_42, R.tendsto_filter_lem_3.eventually (hz.1.and (hz.aux_sym_189.and
    (aux_sym_6637 (eventually_ge_atTop 2))))] with p hp aux_sym_3054 ⟨low, h₀, aux_sym_5952⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans aux_sym_3054.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem of_tendsto_eventually_lem {ι : Type} {l : Filter ι} {J f : ι → ℝ} (aux_sym_5952 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (aux_sym_7722 b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_nhds_lem_130.comp aux_sym_5952).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, aux_sym_5952.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le aux_le_lem_9632 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem aux_le_lem_6705 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem aux_le_lem_8220 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [aux_le_lem_6705 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : auxDef_6683} {y : ℕ → A.M.F} {aux_sym_8494 : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem aux_lem_6996 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (aux_sym_9610 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (aux_sym_9610 i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem eventually_filter_exists_lem_2 (hA : d.aux_decl_646 c) (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J)) (hz : R.AuxNs2477 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (aux_sym_8494 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (aux_sym_1256.aux_decl_140 (z i) 0) (y i) (aux_sym_8494 i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := aux_lem_6996 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.AuxNs1526 x.1 ∧ aux_sym_10033.AuxNs2652 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (aux_sym_1256.aux_decl_140 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aux_sym_256, aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _)⟩) (by
    filter_upwards [aux_sym_6637 hT, hz.1, high, hz.aux_sym_189, aux_sym_6637 (eventually_ge_atTop 0),
      aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ aux_sym_5952 hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logDef_34, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.aux_sym_9646])).trans low
    obtain ⟨y, aux_sym_8494, err, hy⟩ := h.aux_exists_lem_80 hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le aux_sym_5952)) (aux_sym_1256.aux_lem_12322 aux_sym_5952 h₀ 0)
    exact ⟨(y, aux_sym_8494, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem aux_sym_33 (hc : 0 ≤ c) (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.AuxNs2477 z) (h : ∀ᶠ i in (R.U : Filter ℕ), ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (aux_sym_8494 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.aux_decl_53 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendsto_filter_lem_9).mul hz.tendsto_nhds_lem_8
  have aux_sym_2476 := (((tendsto_nhds_lem_253 (2 + b + C)).const_mul 2).add
    ((tendsto_nhds_lem_253 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendsto_filter_lem_9
  have both := main.add aux_sym_2476
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, aux_sym_6637 (Real.tendsto_log_atTop.eventually_ge_atTop 3), aux_sym_6637 (eventually_gt_atTop 0)]
    with i hi ht aux_sym_5952 T
  refine (hi.height T).trans ?_
  have lam := le_of_log_lem_42 (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (aux_sym_7722 b (R.J i) : ℝ)
  have aux_sym_5108 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl aux_sym_5108).trans_eq ?_
  field_simp
  ring

theorem aux_sym_5199 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), ZmodDistLogStruct d c b C (R.J i) (aux_sym_10288 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (aux_sym_8494 i) (err i))
    (aux_sym_3781 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)} (aux_sym_4795 : ∀ p, AuxNs2909 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterComapDef, (aux_sym_297 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
      fun p => (aux_sym_7722 b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_nhds_lem_130.comp R.tendsto_filter_lem_9).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterComapDef, (p.2 : ℕ) ∉ aux_sym_8494 p.1 :=
    R.prime_eventually_iff_lem.2 ((R.eventually_of_tendsto_nhds_lem_3 aux_sym_8494 _ share (h.mono fun i hi => hi.card_fld_2)).mono fun _ hp _ => hp)
  refine of_tendsto_eventually_lem (R.tendsto_filter_lem_9.comp R.tendsto_filter_lem_3) ?_
  filter_upwards [good, hat, eventually_le_lem_42, R.eventually_le_of_filter_log_lem err (h.mono fun i hi => hi.aux_sym_4207) aux_sym_3781,
    R.tendsto_filter_lem_3.eventually (h.and (aux_sym_6637 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((eventually_filter_le_lem_100 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat aux_sym_3054 small ⟨sum, ht, range, aux_sym_5952⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 aux_sym_3054.1 aux_sym_3054.2 good _ (aux_sym_4795 p) hat).trans (aux_le_lem_8220 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.aux_sym_4207 p.2
        gcongr
    _ = 1 := by field_simp

theorem aux_lem_477 (hA : d.aux_decl_646 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, AuxNs4072 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => aux_sym_10288 J (Λ J) / (aux_sym_7722 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.AuxNs2477 z) (j : Fin R.n) :
    ∃ (L : auxDef_6683) (y : ℕ → A.M.F) (E : _), R.AuxNs131 L z ∧ aux_sym_7570 d R (fun i => aux_sym_7722 b (R.J i)) y ∧
      aux_sym_10758 R.U (fun i => d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.aux_decl_53 z ∧
      R.aux_sym_7357 (fun _ : Unit => L) E ∧
      (fun p => dist (A.auxDef_6224 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterComapDef]
        fun p => (aux_sym_7722 b (R.J p.1) : ℝ) := by
  have aux_sym_9646 := aux_sym_6637 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, aux_sym_8494, err, fin, sum⟩ := eventually_filter_exists_lem_2 hA hT hz j
  obtain ⟨g, lim, bound⟩ := aux_sym_33 hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.aux_decl_53 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [aux_sym_9646, aux_sym_6637 (eventually_gt_atTop 0)] with i ht aux_sym_5952
    exact mul_pos (pow_pos (one_pos.trans_le (le_of_log_lem_42 ht)) 2) aux_sym_5952
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have h_step_41387 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.aux_sym_3481 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have aux_sym_3781 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, aux_sym_9646, aux_sym_6637 (eventually_ge_atTop K), aux_sym_6637 (eventually_ge_atTop 1),
      aux_sym_6637 (eventually_filter_le_lem_100 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ aux_sym_5952 lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (aux_sym_7722 b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_le_lem_123 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((aux_sym_7722 b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.aux_sym_3481 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ aux_sym_5952 (by norm_num)
  obtain ⟨E, aux_sym_4795, hat⟩ := zmod_lem_126 hz
  refine ⟨fun i => aux_sym_1256.aux_decl_140 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto_nhds_lem_109 R.U h_step_41387) lim height, ⟨.of_forall aux_sym_4795, ?_⟩,
    aux_sym_5199 hb sum aux_sym_3781 aux_sym_4795 hat⟩
  · exact aux_lem_29109 (fun i => aux_lem_12930 _) hz
      (aux_lem_31535.mono' (.of_forall fun _ => le_of_measure_lem_10 _ _) (hz.aux_sym_189.mono fun _ => aux_le_lem_8693))
  · refine .of_bound' ?_
    filter_upwards [aux_sym_9646, aux_sym_6637 (eventually_filter_le_lem_100 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine of_tendsto_eventually_lem R.tendsto_filter_lem_9 ?_
    filter_upwards [sum, aux_sym_9646] with i hi ht
    linarith [hi.mean, aux_le_lem_6705 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [h_step_41387, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine AuxNs594.of_eventually_filter_lem_45 (isBigO_refl _ _) (fun _ => AuxNs594.aux_sym_9130 _) ?_
    filter_upwards [hat, R.tendsto_filter_lem_3.eventually (aux_sym_6637 (eventually_ge_atTop 1))] with p hp aux_sym_5952
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ aux_sym_5952) (by norm_num))
end Lift

end aux_sym_4249.AuxNs1028.AuxNs5013
