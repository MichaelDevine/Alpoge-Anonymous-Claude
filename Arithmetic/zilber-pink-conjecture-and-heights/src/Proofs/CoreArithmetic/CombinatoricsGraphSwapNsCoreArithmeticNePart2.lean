module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1206Part2

@[expose] public section

open Filter Finset
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs4

def IsCoreArithmeticNeZeroPred14 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem core_arithmetic_le_lem_5428 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(IsCoreArithmeticNeZeroPred14 F (q * q')) ≤ #(IsCoreArithmeticNeZeroPred14 F q) + #(IsCoreArithmeticNeZeroPred14 F q') := by
  have hsub : IsCoreArithmeticNeZeroPred14 F (q * q') ⊆ IsCoreArithmeticNeZeroPred14 F q ∪ (IsCoreArithmeticNeZeroPred14 F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [IsCoreArithmeticNeZeroPred14]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [IsCoreArithmeticNeZeroPred14, mul_assoc]

theorem core_arithmetic_le_of_prime_lem_28 {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(IsCoreArithmeticNeZeroPred14 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ IsCoreArithmeticNeZeroPred14 N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, core_arithmetic_prop_of_abs_lem_6⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have matrix_linear_eq_lem_7668 : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => core_arithmetic_prop_of_abs_lem_6 (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(matrix_linear_eq_lem_7668.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => core_arithmetic_prop_of_abs_lem_6 (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, h_le_hyp_7720, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans h_le_hyp_7720, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

def coreArithmeticDef_2002 (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem core_arithmetic_lt_lem_426 (i : ℕ) : 1 ∈ coreArithmeticDef_2002 i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem prime_le_lem_92 {i d : ℕ} (h : d ∈ coreArithmeticDef_2002 i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem core_arithmetic_le_of_prime_lem_12 {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) p) * (i + 1) ≤ #(coreArithmeticDef_2002 i) :=
  core_arithmetic_le_of_prime_lem_28 hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem witt_subspace_exists_lem_6 {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) q) * (i + 1) ≤ C * #(coreArithmeticDef_2002 i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [IsCoreArithmeticNeZeroPred14]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (core_arithmetic_le_lem_5428 (coreArithmeticDef_2002 i) hp.ne_zero a)
    nlinarith [core_arithmetic_le_of_prime_lem_12 hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem core_arithmetic_eventually_lem_46 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) q) : ℝ) ≤ δ * #(coreArithmeticDef_2002 i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := witt_subspace_exists_lem_6 hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) q) : ℝ) * (i + 1) ≤ C * #(coreArithmeticDef_2002 i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(coreArithmeticDef_2002 i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem core_arithmetic_eventually_lem_34 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(coreArithmeticDef_2002 i) := by
  filter_upwards [core_arithmetic_eventually_lem_46 two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def IsConvexMeasureExistsPred58 (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem core_arithmetic_iff_lem_688 {F : Finset ℕ} {c : ℕ} : c ∈ IsConvexMeasureExistsPred58 F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [IsConvexMeasureExistsPred58, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def mvpolyPolyIdealDef (i c : ℕ) : ℝ := 1 / √(#(coreArithmeticDef_2002 i) * c.unpair.1)

private theorem core_arithmetic_lt_lem_104 (i c : ℕ) : mvpolyPolyIdealDef i c ^ 2 = 1 / (#(coreArithmeticDef_2002 i) * c.unpair.1) := by
  rw [mvpolyPolyIdealDef, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem core_arithmetic_lt_lem_558 (i : ℕ) : (0 : ℝ) < #(coreArithmeticDef_2002 i) := by
  exact_mod_cast card_pos.2 ⟨1, core_arithmetic_lt_lem_426 i⟩

theorem sum_mem_lem_1934 (i : ℕ) {F : Finset ℕ} (hF : F ⊆ coreArithmeticDef_2002 i) :
    ∑ c ∈ IsConvexMeasureExistsPred58 F, mvpolyPolyIdealDef i c ^ 2 = #F / #(coreArithmeticDef_2002 i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [IsConvexMeasureExistsPred58, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (prime_le_lem_92 (hF ha)).ne'
  have := (core_arithmetic_lt_lem_558 i).ne'
  simp only [core_arithmetic_lt_lem_104, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem log_lt_of_prime_lem {i c : ℕ} (hc : c ∈ IsConvexMeasureExistsPred58 (coreArithmeticDef_2002 i)) : 0 < mvpolyPolyIdealDef i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (core_arithmetic_lt_lem_558 i)
    (by exact_mod_cast prime_le_lem_92 (core_arithmetic_iff_lem_688.1 hc).1)))

def abs_sum_exists_of_deg_lem (i : ℕ) : ConvexMeasureNs1854 where
  s := IsConvexMeasureExistsPred58 (coreArithmeticDef_2002 i)
  w := mvpolyPolyIdealDef i
  pos _ := log_lt_of_prime_lem
  sq := by rw [sum_mem_lem_1934 i subset_rfl, div_self (core_arithmetic_lt_lem_558 i).ne']

theorem core_arithmetic_le_lem_1666 : ConvexMeasureNs1854.ConvexMeasureNs1206 abs_sum_exists_of_deg_lem := by
  intro ε hε
  filter_upwards [core_arithmetic_eventually_lem_34 (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast prime_le_lem_92 (core_arithmetic_iff_lem_688.1 hc).1
  have hN := core_arithmetic_lt_lem_558 i
  refine (pow_le_pow_iff_left₀ (log_lt_of_prime_lem hc).le hε.le two_ne_zero).1 ?_
  show mvpolyPolyIdealDef i c ^ 2 ≤ ε ^ 2
  rw [core_arithmetic_lt_lem_104, div_le_iff₀ (by positivity)]
  nlinarith

structure InjSumStruct (W : ConvexMeasureNs1854) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  IsCombinatoricsGraphLtPred14 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem core_arithmetic_eventually_lem_26 {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, InjSumStruct (abs_sum_exists_of_deg_lem i) q δ T e := by
  filter_upwards [core_arithmetic_eventually_lem_46 hq.ne' δ hδ] with i hi
  refine ⟨IsConvexMeasureExistsPred58 ((coreArithmeticDef_2002 i).filter (· * q ∈ coreArithmeticDef_2002 i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [core_arithmetic_iff_lem_688, abs_sum_exists_of_deg_lem]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ IsConvexMeasureExistsPred58 (coreArithmeticDef_2002 i)
    obtain ⟨h1, h2⟩ := core_arithmetic_iff_lem_688.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [core_arithmetic_iff_lem_688, Nat.unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [Nat.add_mul_div_right _ _ hq, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← Nat.pair_unpair c, ← Nat.pair_unpair c', Nat.eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show mvpolyPolyIdealDef i _ = mvpolyPolyIdealDef i c * (1 / √q)
    rw [mvpolyPolyIdealDef, mvpolyPolyIdealDef, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (abs_sum_exists_of_deg_lem i).s \ IsConvexMeasureExistsPred58 ((coreArithmeticDef_2002 i).filter (· * q ∈ coreArithmeticDef_2002 i)) ⊆
        IsConvexMeasureExistsPred58 (IsCoreArithmeticNeZeroPred14 (coreArithmeticDef_2002 i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [abs_sum_exists_of_deg_lem, core_arithmetic_iff_lem_688, mem_filter, IsCoreArithmeticNeZeroPred14] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (sum_mem_lem_1934 i (filter_subset _ _)).trans_le ((div_le_iff₀ (core_arithmetic_lt_lem_558 i)).2 hi)

end PlacedTensorLiouville.CombinatoricsGraphSwapNs4
