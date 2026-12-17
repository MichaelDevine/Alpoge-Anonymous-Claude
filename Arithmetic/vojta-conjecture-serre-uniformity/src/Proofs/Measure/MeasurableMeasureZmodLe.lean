module

public import Proofs.Measure.MeasurableMeasureEventually
public import Proofs.Measure.MeasurePrimeTendstoLe3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs594
open AuxNs6363

section Index
variable {σ : Type} [Fintype σ]

theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := measureReal_mono fun ω => h ω

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg

theorem measure_le_lem_12 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % Q α) (Measure.pi fun α => measureDef_15 (Q α)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω) p + aux_sym_5955 (p.map fun x α => x α % Q α) (Measure.pi fun α => measureDef_15 (Q α)) := by
  have := fun α => aux_lem_26072 (hQ α)
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add (le_of_measurable_measure_lem_6 (aux_sym_1256.Loc.aux_decl_151 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem measure_eq_of_zmod_lem {E : aux_sym_1797 → σ → ZMod q} (h : AuxNs2909 E) :
    aux_sym_7730.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => measureDef_15 q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := aux_lem_26072 (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_lem_45 l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, aux_eq_lem_12440 (Set.finite_Ico _ _), hc]
  by_cases aux_sym_7472 : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (aux_sym_7472 α).1 (aux_sym_7472 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [aux_sym_7472]
  · obtain ⟨α, hα⟩ := not_forall.1 aux_sym_7472
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem measure_zmod_le_lem {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → aux_sym_1797 → ZMod q} (h : AuxNs2909 fun ω α => E α ω) :
    aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q) ≤
      aux_sym_297 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← measure_eq_of_zmod_lem h]
  refine (aux_le_lem_6903 ((aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun aux_sym_8036 => hcon ⟨α, aux_sym_8036⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem measure_zmod_le_lem_2 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → aux_sym_1797 → ZMod q,
    (AuxNs2909 fun ω α => E α ω) ∧ (aux_sym_297 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q) := by
  obtain ⟨E₀, -, -, h_step_35869, -⟩ := aux_sym_1256.aux_lem_31689 (σ → ZMod q) ∅
  have h_step_53872 : Loc fun ω α => (Z α ω : ZMod q) := (aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => (x α : ZMod q)
  have aux_sym_8942 : Loc fun ω α => Z α ω % (q : ℤ) := (aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_35869.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := h_step_35869.1
  obtain ⟨I', hI'⟩ := h_step_53872
  obtain ⟨g, -, hg⟩ := aux_sym_1256.le_of_finset_lem_128 (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q)) fun A => by
      rw [← measure_eq_of_zmod_lem h_step_35869, eq_of_measure_lem_4]
      have h := (abs_sub_le_iff.1 (aux_le_lem_4699 (aux_sym_7730.map fun ω α => ((E₀ ω α).val : ℤ))
        (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_lem_45 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_lem_45 aux_sym_8942) MeasurableSet.of_discrete] at h
      simpa [aux_sym_297] using h
  exact ⟨fun α ω => aux_decl_574 g E₀ ω α, h_step_35869.aux_decl_574 g, (aux_le_lem_3747 fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def auxDef_6973 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem aux_surjective_lem_35 [DecidableEq σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (auxDef_6973 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [auxDef_6973, hδ, aux_sym_8036.symm, ← mul_assoc, hb']
  · simp [auxDef_6973, hδ]

end Hom

variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem prime_eventually_lem_2 : ∀ᶠ p in R.aux_sym_1167, p.2.Prime := by
  filter_upwards [R.eventually_mem_lem_5, R.tendsto_filter_lem_16.eventually (tendsto_filter_lem_9.eventually_ge_atTop 1)] with p h aux_sym_5952
  exact (R.aux_lem_5941 h aux_sym_5952).1

theorem aux_iff_lem_584 {f g : ℕ × ℕ → ℝ} :
    f =O[R.aux_sym_1167] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterComapDef] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.prime_eventually_iff_lem]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, prime_eventually_lem_2] with p hp hP using hp hP

theorem measure_iff_lem {Z : σ → auxDef_6683} : R.AuxNs1924 Z ↔
    (fun p : ℕ × Nat.Primes => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => measureDef_15 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterComapDef] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact aux_iff_lem_584

theorem eventually_exp_le_lem : ∀ᶠ p in R.filterComapDef, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logDef_34 p.1) := by
  rw [R.prime_eventually_iff_lem]
  have aux_sym_5417 := (Real.tendsto_log_atTop.comp (tendsto_filter_lem_9 (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.eventually_mem_lem_5, R.tendsto_filter_lem_16.eventually (tendsto_filter_lem_9.eventually_ge_atTop 2), R.tendsto_filter_lem_16.eventually aux_sym_5417]
    with p h aux_sym_5952 hl _
  have hP := (R.aux_lem_5941 h (by linarith)).2.2.1
  have h_step_35628 : 0 < R.J p.1 := by linarith
  have h_step_11541 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have h_step_17229 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log h_step_35628]
        ring
    _ ≤ Real.exp (R.logDef_34 p.1) := by
        rw [logDef_34, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl h_step_17229)

theorem eventually_filter_le_of_log_lem_2 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.AuxNs408 (aux_sym_2745 Q))
    (h : R.aux_decl_53 (fun i => Real.log (Q i)) < R.aux_decl_53 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have aux_sym_5417 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9
  have h₁ := aux_sym_5417.add hQ.tendsto_filter_lem_8.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto_nhds_lem_8 h, eventually_filter_lt_lem_3] with i hi aux_sym_5952
  have h_step_17208 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right aux_sym_5952, ← Real.log_mul aux_sym_5952.ne' h_step_17208.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos aux_sym_5952 h_step_17208)).1 hi).le

theorem zmod_eventually_of_filter_lem {u : auxDef_283} (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterComapDef, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.eventually_of_filter_lem u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem of_zmod_eventually_lem [DecidableEq σ] [DecidableEq τ] {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) {Z' : τ → auxDef_6683}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterComapDef, Function.Surjective (Φ p))
    (aux_sym_5944 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.aux_sym_7357 Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, of_eventually_filter_lem_45 h.2 (fun _ => aux_sym_9130 _) (Eventually.of_forall fun p => aux_le_lem_3747 fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (aux_sym_1256.aux_lem_30302 _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun aux_sym_8036 => hcon ⟨α, aux_sym_8036⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (aux_sym_5944 p ω)) β)

end aux_sym_4249.AuxNs1028.AuxNs594
