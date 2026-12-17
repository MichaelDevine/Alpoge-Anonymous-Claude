module
public import Proofs.Measure.MeasurableMeasureIntegral84

@[expose] public section

open Filter Finset
noncomputable section
namespace aux_sym_4249.AuxNs4106

def finsetDef_155 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem le_of_finset_lem_115 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(finsetDef_155 F (q * q')) ≤ #(finsetDef_155 F q) + #(finsetDef_155 F q') := by
  have hsub : finsetDef_155 F (q * q') ⊆ finsetDef_155 F q ∪ (finsetDef_155 F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [finsetDef_155]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [finsetDef_155, mul_assoc]

theorem le_of_prime_lem_25 {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(finsetDef_155 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ finsetDef_155 N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, aux_sym_4142⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have aux_sym_6094 : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => aux_sym_4142 (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(aux_sym_6094.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => aux_sym_4142 (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, h_step_27621, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans h_step_27621, hN⟩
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

def finsetDef_307 (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem aux_mem_lem_1331 (i : ℕ) : 1 ∈ finsetDef_307 i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem aux_lt_lem_1158 {i d : ℕ} (h : d ∈ finsetDef_307 i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem le_of_prime_lem_21 {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(finsetDef_155 (finsetDef_307 i) p) * (i + 1) ≤ #(finsetDef_307 i) :=
  le_of_prime_lem_25 hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem aux_sym_385 {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(finsetDef_155 (finsetDef_307 i) q) * (i + 1) ≤ C * #(finsetDef_307 i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [finsetDef_155]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (le_of_finset_lem_115 (finsetDef_307 i) hp.ne_zero a)
    nlinarith [le_of_prime_lem_21 hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem eventually_filter_le_lem_40 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(finsetDef_155 (finsetDef_307 i) q) : ℝ) ≤ δ * #(finsetDef_307 i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := aux_sym_385 hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(finsetDef_155 (finsetDef_307 i) q) : ℝ) * (i + 1) ≤ C * #(finsetDef_307 i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(finsetDef_307 i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem eventually_filter_le_lem_30 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(finsetDef_307 i) := by
  filter_upwards [eventually_filter_le_lem_40 two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ finsetDef_155 (finsetDef_307 i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def aux_sym_4169 (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem iff_of_finset_lem_46 {F : Finset ℕ} {c : ℕ} : c ∈ aux_sym_4169 F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [aux_sym_4169, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def aux_sym_257 (i c : ℕ) : ℝ := 1 / √(#(finsetDef_307 i) * c.unpair.1)

private theorem aux_eq_lem_2506 (i c : ℕ) : aux_sym_257 i c ^ 2 = 1 / (#(finsetDef_307 i) * c.unpair.1) := by
  rw [aux_sym_257, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem aux_lt_lem_837 (i : ℕ) : (0 : ℝ) < #(finsetDef_307 i) := by
  exact_mod_cast card_pos.2 ⟨1, aux_mem_lem_1331 i⟩

theorem sum_eq_of_finset_lem_148 (i : ℕ) {F : Finset ℕ} (hF : F ⊆ finsetDef_307 i) :
    ∑ c ∈ aux_sym_4169 F, aux_sym_257 i c ^ 2 = #F / #(finsetDef_307 i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [aux_sym_4169, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (aux_lt_lem_1158 (hF ha)).ne'
  have := (aux_lt_lem_837 i).ne'
  simp only [aux_eq_lem_2506, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem aux_lt_lem_10 {i c : ℕ} (hc : c ∈ aux_sym_4169 (finsetDef_307 i)) : 0 < aux_sym_257 i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (aux_lt_lem_837 i)
    (by exact_mod_cast aux_lt_lem_1158 (iff_of_finset_lem_46.1 hc).1)))

def aux_sym_133 (i : ℕ) : AuxNs5728 where
  s := aux_sym_4169 (finsetDef_307 i)
  w := aux_sym_257 i
  pos _ := aux_lt_lem_10
  sq := by rw [sum_eq_of_finset_lem_148 i subset_rfl, div_self (aux_lt_lem_837 i).ne']

theorem aux_lem_7794 : AuxNs5728.AuxNs3805 aux_sym_133 := by
  intro ε hε
  filter_upwards [eventually_filter_le_lem_30 (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast aux_lt_lem_1158 (iff_of_finset_lem_46.1 hc).1
  have hN := aux_lt_lem_837 i
  refine (pow_le_pow_iff_left₀ (aux_lt_lem_10 hc).le hε.le two_ne_zero).1 ?_
  show aux_sym_257 i c ^ 2 ≤ ε ^ 2
  rw [aux_eq_lem_2506, div_le_iff₀ (by positivity)]
  nlinarith

structure FinsetSumStruct (W : AuxNs5728) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  aux_sym_5108 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem eventually_filter_exists_lem {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, FinsetSumStruct (aux_sym_133 i) q δ T e := by
  filter_upwards [eventually_filter_le_lem_40 hq.ne' δ hδ] with i hi
  refine ⟨aux_sym_4169 ((finsetDef_307 i).filter (· * q ∈ finsetDef_307 i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [iff_of_finset_lem_46, aux_sym_133]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ aux_sym_4169 (finsetDef_307 i)
    obtain ⟨h1, h2⟩ := iff_of_finset_lem_46.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [iff_of_finset_lem_46, Nat.unpair_pair]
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
    show aux_sym_257 i _ = aux_sym_257 i c * (1 / √q)
    rw [aux_sym_257, aux_sym_257, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (aux_sym_133 i).s \ aux_sym_4169 ((finsetDef_307 i).filter (· * q ∈ finsetDef_307 i)) ⊆
        aux_sym_4169 (finsetDef_155 (finsetDef_307 i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [aux_sym_133, iff_of_finset_lem_46, mem_filter, finsetDef_155] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (sum_eq_of_finset_lem_148 i (filter_subset _ _)).trans_le ((div_le_iff₀ (aux_lt_lem_837 i)).2 hi)

end aux_sym_4249.AuxNs4106
