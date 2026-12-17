module

public import Proofs.Measure.MeasureMatrixDetDefs2
public import Proofs.Measure.MeasurableMeasureFilter2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
open Set

private def aux_decl_454 (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurable_lem_11 (J i : ℕ) : MeasurableSet (aux_decl_454 J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem aux_lt_lem_872 {J i : ℕ} (aux_sym_5952 : 0 < J) {q : ℝ × ℝ} (h : q ∈ aux_decl_454 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 aux_sym_5952
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have aux_sym_5223 : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, aux_sym_5223]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem aux_lem_17173 {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => aux_decl_454 J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := aux_lt_lem_872 i.pos h
  obtain ⟨k', h₃, h₄⟩ := aux_lt_lem_872 i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem aux_lem_25330 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ aux_decl_454 J i) {m : ℤ}
    (hm : m = auxDef_3670 R' (Q * J * (a + b) + 0)) :
    auxDef_3670 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      auxDef_3670 R (Q * -b + (i : ℕ) / J) := by
  have aux_sym_5952 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos aux_sym_5952, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, aux_eq_lem_11033 hV] at hm
  rw [aux_eq_lem_11033 (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    aux_eq_lem_11033 (bound (by rwa [abs_neg]) (by positivity) ((div_le_one aux_sym_5952).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] {Λ : AuxNs1460 K} {α α' β β' : M.F}

omit [Infinite K] in
theorem AuxNs6433.aux_lem_24100 (H : AuxNs6433 α α' β β') : aux_sym_6440.aux_sym_9799 (α ⊞₂ β) (α' ⊞₂ β') ∧ aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') α ∧
    aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.aux_sym_4422.aux_lem_32928 H.aux_sym_6252 H.aux_sym_10934.1 H.aux_sym_10934.2
  have k₁ := (H.aux_sym_4422.aux_sym_6701 _).1 k.1
  have k₂ := (H.aux_sym_4422.aux_sym_6701 _).1 k.2
  obtain ⟨o, par⟩ := aux_sym_10020.aux_lem_24100 H.aux_sym_4422 H.aux_sym_6252 k₁ k₂
  exact ⟨o, (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (par _ k₁ ((H.aux_sym_6252.aux_sym_6701 _).1 H.aux_sym_6252.aux_sym_5519)),
    (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (par _ k₂ ((H.aux_sym_6252.aux_sym_6701 _).1 H.aux_sym_6252.aux_lem_6816))⟩

omit [Infinite K] in
theorem AuxNs6433.aux_lem_24413 (H : AuxNs6433 α α' β β') {κ θ R e} (he : AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    aux_sym_6440.AuxNs5301 e.z e.z' (auxDef_3599 p H.aux_sym_6252 j τ ϱ).z ∧ aux_sym_6440.AuxNs5301 e.z e.z' (auxDef_3599 p H.aux_sym_6252 j τ ϱ).z' :=
  (nnreal_of_prime_lem p H.aux_sym_6252 j τ ϱ).aux_lem_12337 e.aux_sym_2786 (he.aux_sym_10934 H.aux_lem_24100.2.1) (he.aux_sym_10934 H.aux_lem_24100.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : aux_sym_6440.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def aux_sym_249 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurable_lem_47 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (aux_sym_249 a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem tendsto_nhds_of_measurable_lem (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (aux_sym_249 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (aux_sym_249 a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurable_lem_47 ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, aux_sym_249 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem le_of_nnreal_lem_119 (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : AuxNs4528 Λ M)
    (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : aux_sym_10033.AuxNs66 M} (he : AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : AuxNs2794 e c fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    AuxStruct315.aux_decl_247 ((ξ.auxDef_6872 j s c).step t) ((ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (aux_sym_249 a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' aux_decl_454 J i) := by
  have aux_sym_9440 := Φ.aux_sym_8596 ha
  have aux_sym_9404 := Φ.aux_sym_8596 hb
  let k : ℤ → ℤ := fun m => if m ∈ aux_sym_4391 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := aux_exists_lem_118 (R := ϱ * p ^ j + (aux_sym_4391 e).sup fun m => (k m).natAbs) e
    (fun m => auxDef_3852 (auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).range.le (by
      by_cases hm : m ∈ aux_sym_4391 e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => aux_lem_766 (H.aux_lem_24413 he j _ ϱ) _
  rw [← aux_eq_lem_4897 j s hc hc' ξ (fun t => he.aux_sym_10934 (hξ t)) fun m => H.aux_lem_24413 he j _ ϱ]
  have aux_sym_5190 := he.aux_sym_5190 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, auxDef_3670 (2 * J * (ϱ * p ^ j)) x ∈ aux_sym_4391 e := fun x => by
    rw [aux_sym_4391, he.range]
    exact finset_mem_lem_12 _ x
  refine (hc'.aux_sym_5190 aux_sym_5190 (fun ω => mem _) fun m => ((nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).aux_sym_5190 ha ha').shift (k m)).le_of_measurable_lem_9
    ((nnreal_of_prime_lem p hβ j _ ϱ).aux_sym_5190 hb' (by simpa only [neg_neg] using hb))
    ((measurable_lem_47 aux_sym_9440 aux_sym_9404 ϱ).union ((measurable_lem_11 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [aux_sym_249, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact aux_lem_25330 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem aux_le_lem_19 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem dist_nnreal_ne_zero_lem (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β) (ξ : AuxNs4528 Λ M)
    (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_8403 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_8403, ∀ j, ∃ (e : aux_sym_10033.AuxNs66 M) (c : Fin J → aux_sym_10033.AuxNs66 M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, AuxNs2794 e (c i) fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.aux_sym_4422.aux_lem_32928 H.aux_sym_6252 H.aux_sym_10934.1 H.aux_sym_10934.2
  have comm : aux_sym_6440.AuxNs3561 (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.aux_sym_4422, H.aux_sym_6252], fun i j => by
      cases i <;> cases j
      exacts [⟨H.aux_sym_4422.aux_sym_5519, H.aux_sym_4422.aux_lem_6816⟩, swap, H.aux_sym_10934, ⟨H.aux_sym_6252.aux_sym_5519, H.aux_sym_6252.aux_lem_6816⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.measurable_measure_exists_lem
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, h_step_45515⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, aux_sym_5952⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) aux_sym_5952
  obtain ⟨h_step_8403, h_step_54613⟩ := eventually_atTop.1
    ((tendsto_nhds_of_measurable_lem (ν := ν) (Φ.aux_sym_8596 ha) (Φ.aux_sym_8596 hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨h_step_8403, J, Nat.cast_pos.1 hJ₀, fun ϱ h_step_2350 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_of_nnreal_lem_6 H.aux_lem_24100.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => aux_exists_lem_118 e
    (fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).range.le)
    fun m => H.aux_lem_24413 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' aux_decl_454 J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have aux_sym_9440 := Φ.aux_sym_8596 ha
    have aux_sym_9404 := Φ.aux_sym_8596 hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurable_lem_11 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (aux_lem_17173 ne).preimage _
    rwa [Φ.aux_eq_lem_9729, show aux_sym_127 (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := aux_sym_6440.dist_le_of_nnreal_lem_8 (le_of_nnreal_lem_119 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [aux_sym_6440.dist_eq_of_nnreal_lem_11 (ξ.aux_eq_lem_6749 j s _), aux_sym_6440.dist_eq_of_nnreal_lem_11 (ξ.aux_eq_lem_6749 j s _), ← hB] at h₁
    have h₂ : ν.real (aux_sym_249 (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (h_step_54613 ϱ h_step_2350) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := aux_le_lem_19 (measureReal_nonneg (μ := ν) (s := aux_sym_249 (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at aux_sym_5952
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left h_step_45515 hJ₀.le]

end aux_sym_4249.aux_sym_1256
