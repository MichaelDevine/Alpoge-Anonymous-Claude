module

public import Proofs.Measure.MeasureMatrixDetDefs5
public import Proofs.Measure.MeasurableMeasureFilter7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
open Set
private def aux_decl_454 (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurable_lem_11 (J i : ℕ) : MeasurableSet (aux_decl_454 J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem aux_lt_lem_872 {J i : ℕ} (aux_sym_5952 : 0 < J) {q : ℝ × ℝ} (h : q ∈ aux_decl_454 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 aux_sym_5952
  set d := (J : ℝ) * (q.1 - q.2)
  have aux_sym_10411 : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem aux_lem_17173 {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => aux_decl_454 J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := aux_lt_lem_872 i.pos h
  obtain ⟨l, hl, hl'⟩ := aux_lt_lem_872 i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | aux_sym_3262
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem aux_lem_25330 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ aux_decl_454 J i) {m : ℤ} (hm : m = auxDef_3670 R' (Q * J * (a + b) + 0)) :
    auxDef_3670 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      auxDef_3670 R (Q * -b + (i : ℕ) / J) := by
  have aux_sym_5952 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have h_step_38679 : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg h_step_38679 (sub_nonneg.2 a₂)) (mul_nonneg h_step_38679 (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg h_step_38679 (sub_nonneg.2 b₂)) (mul_nonneg h_step_38679 (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, aux_eq_lem_11033]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 aux_sym_5952.le, mul_nonneg pb.1 aux_sym_5952.le,
      mul_nonneg pa.2 aux_sym_5952.le, mul_nonneg pb.2 aux_sym_5952.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one aux_sym_5952).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [aux_eq_lem_11033 (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    aux_eq_lem_11033 (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [aux_decl_454, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] {Λ : AuxNs1460 K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem AuxNs6433.aux_lem_24100 (H : AuxNs6433 α α' β β') : aux_sym_6440.aux_sym_9799 (α ⊞₂ β) (α' ⊞₂ β') ∧
    aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') α ∧ aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨h_step_40811, h_step_9634⟩ := H.aux_sym_4422.aux_lem_32928 H.aux_sym_6252 H.aux_sym_10934.1 H.aux_sym_10934.2
  have par := fun z hz => (H.aux_sym_4422.aux_sym_6701 z).1 hz
  obtain ⟨o, sum⟩ := aux_sym_10020.aux_lem_24100 H.aux_sym_4422 H.aux_sym_6252 (par _ h_step_40811) (par _ h_step_9634)
  refine ⟨o, (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (sum _ (par _ h_step_40811) ?_),
    (aux_sym_6440.aux_sym_9799.aux_sym_6701 o _).2 (sum _ (par _ h_step_9634) ?_)⟩
  exacts [(H.aux_sym_6252.aux_sym_6701 _).1 H.aux_sym_6252.aux_sym_5519, (H.aux_sym_6252.aux_sym_6701 _).1 H.aux_sym_6252.aux_lem_6816]
omit [Infinite K] in
theorem AuxNs6433.aux_lem_24413 (H : AuxNs6433 α α' β β') {κ θ R e}
    (he : AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    aux_sym_6440.AuxNs5301 e.z e.z' (auxDef_3599 p H.aux_sym_6252 j τ ϱ).z ∧ aux_sym_6440.AuxNs5301 e.z e.z' (auxDef_3599 p H.aux_sym_6252 j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.aux_lem_24100
  obtain ⟨c, c'⟩ := (nnreal_of_prime_lem p H.aux_sym_6252 j τ ϱ).aux_lem_12337 o k k'
  exact ⟨he.aux_sym_10934 c, he.aux_sym_10934 c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : aux_sym_6440.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def aux_sym_249 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurable_lem_47 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (aux_sym_249 a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem tendsto_nhds_of_measurable_lem (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (aux_sym_249 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (aux_sym_249 a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [aux_sym_249, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, aux_sym_249 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [aux_sym_249, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurable_lem_47 ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem le_of_nnreal_lem_119 (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : aux_sym_10033.AuxNs66 M}
    (he : AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : AuxNs2794 e c fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    AuxStruct315.aux_decl_247 ((ξ.auxDef_6872 j s c).step t) ((ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (aux_sym_249 a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' aux_decl_454 J i) := by
  set cs := fun m : ℤ => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ aux_sym_4391 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have h_step_2713 : ∀ m, (k m).natAbs ≤ (aux_sym_4391 e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ aux_sym_4391 e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have aux_sym_5653 := fun m : ℤ => H.aux_lem_24413 (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := aux_exists_lem_118 e (fun m => auxDef_3852 (cs m) (k m))
    (fun m => add_le_add (nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).range.le (h_step_2713 m))
    fun m => aux_lem_766 (aux_sym_5653 m) _
  rw [← aux_eq_lem_4897 j s hc hc' ξ (fun t => he.aux_sym_10934 (hξ t)) aux_sym_5653]
  have h_step_19319 : ∀ x, auxDef_3670 (2 * J * (ϱ * p ^ j)) x ∈ aux_sym_4391 e := fun x => by
    rw [aux_sym_4391, he.range]; exact finset_mem_lem_12 _ x
  have lv := hc'.aux_sym_5190 (he.aux_sym_5190 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => h_step_19319 _) fun m => ((nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).aux_sym_5190 ha ha').shift (k m)
  have aux_sym_5988 := (nnreal_of_prime_lem p hβ j ((i : ℕ) / J) ϱ).aux_sym_5190 hb' (by simpa only [neg_neg] using hb)
  refine lv.le_of_measurable_lem_9 aux_sym_5988 ((measurable_lem_47 (Φ.aux_sym_8596 ha) (Φ.aux_sym_8596 hb) ϱ).union
    ((measurable_lem_11 J i).preimage (by have := Φ.aux_sym_8596 ha; have := Φ.aux_sym_8596 hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [aux_sym_249, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, h_step_19319, ite_true]; push_cast
  exact aux_lem_25330 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem aux_le_lem_19 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem dist_nnreal_ne_zero_lem (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β)
    (ξ : AuxNs4528 Λ M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_step_8403 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_8403, ∀ j, ∃ (e : aux_sym_10033.AuxNs66 M) (c : Fin J → aux_sym_10033.AuxNs66 M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ AuxNs6435 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, AuxNs2794 e (c i) fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : aux_sym_6440.AuxNs3561 (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.aux_sym_4422, H.aux_sym_6252], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.aux_sym_4422.aux_sym_5519, H.aux_sym_4422.aux_lem_6816⟩,
      H.aux_sym_4422.aux_lem_32928 H.aux_sym_6252 H.aux_sym_10934.1 H.aux_sym_10934.2, H.aux_sym_10934,
      ⟨H.aux_sym_6252.aux_sym_5519, H.aux_sym_6252.aux_lem_6816⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.measurable_measure_exists_lem
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have h_step_45515 : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, aux_sym_5952⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) aux_sym_5952
  obtain ⟨h_step_8403, h_step_54613⟩ := eventually_atTop.1 ((tendsto_nhds_of_measurable_lem (ν := ν) (Φ.aux_sym_8596 ha)
    (Φ.aux_sym_8596 hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨h_step_8403, J, Nat.cast_pos.1 hJ₀, fun ϱ h_step_2350 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_of_nnreal_lem_6 H.aux_lem_24100.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => aux_exists_lem_118 e
    (fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (nnreal_of_prime_lem p H.aux_sym_6252 j _ ϱ).range.le) fun m => H.aux_lem_24413 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    aux_decl_454 J i
  have aux_sym_8287 : ∀ i, MeasurableSet (B i) := fun i =>
    (measurable_lem_11 J i).preimage (by have := Φ.aux_sym_8596 ha; have := Φ.aux_sym_8596 hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => aux_sym_8287 i) fun i _ i' _ ne => (aux_lem_17173 ne).preimage _
    rwa [Φ.aux_eq_lem_9729, show aux_sym_127 (M.Sub Unit) = 1 from hM] at this
  have aux_sym_805 : ∀ i, dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := aux_sym_6440.dist_le_of_nnreal_lem_8 (le_of_nnreal_lem_119 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [aux_sym_6440.dist_eq_of_nnreal_lem_11 (ξ.aux_eq_lem_6749 j s _), aux_sym_6440.dist_eq_of_nnreal_lem_11 (ξ.aux_eq_lem_6749 j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (aux_sym_249 (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (h_step_54613 ϱ h_step_2350) _)
    have r := (aux_le_lem_19 measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => aux_sym_805 i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at aux_sym_5952; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left h_step_45515 hJ₀.le]
end aux_sym_4249.aux_sym_1256
