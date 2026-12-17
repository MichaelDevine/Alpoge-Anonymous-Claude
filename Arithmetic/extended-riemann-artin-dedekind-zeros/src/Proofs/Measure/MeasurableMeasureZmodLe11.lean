module

public import Proofs.Measure.MeasurableMeasureTendsto3
public import Proofs.Measure.MeasurePrimeTendstoLe4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs594
open AuxNs6363

section Index
variable {σ : Type} [Fintype σ]

theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := by
  exact measureReal_nonneg

theorem measure_le_lem_12 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % Q α) (Measure.pi fun α => measureDef_15 (Q α)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω) p + aux_sym_5955 (p.map fun x α => x α % Q α) (Measure.pi fun α => measureDef_15 (Q α)) := by
  have := fun α => aux_lem_26072 (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    measurable_lem_45 ((aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (aux_sym_7730.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (aux_le_lem_5041 _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (le_of_measurable_measure_lem_6 (aux_sym_1256.Loc.aux_decl_151 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem measure_eq_of_zmod_lem {E : aux_sym_1797 → σ → ZMod q} (h : AuxNs2909 E) :
    aux_sym_7730.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => measureDef_15 q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := aux_lem_26072 hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    measurable_lem_45 (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, aux_eq_lem_12440 (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold aux_sym_297 at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := aux_sym_7730)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem measure_zmod_le_lem {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → aux_sym_1797 → ZMod q} (h : AuxNs2909 fun ω α => E α ω) :
    aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q) ≤
      aux_sym_297 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← measure_eq_of_zmod_lem h]
  refine (aux_le_lem_6903 ((aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem measure_zmod_le_lem_2 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → aux_sym_1797 → ZMod q,
    (AuxNs2909 fun ω α => E α ω) ∧ (aux_sym_297 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q) := by
  obtain ⟨U, hU⟩ : ∃ U : aux_sym_1797 → σ → ZMod q, AuxNs2909 U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, aux_sym_1256.aux_sym_1069.aux_eq_lem_2827 fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : aux_sym_247 := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (aux_sym_1256.aux_sym_1069.finsetDef_426 {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset aux_sym_247) (fun a => AuxClass.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (aux_sym_1256.aux_sym_9859 {n} ω),
        ⟨(aux_sym_1256.aux_sym_1069.of_finset_lem_390 {n}).comp e, fun c => ?_⟩⟩
      have h2 := aux_sym_1256.aux_sym_1069.card_eq_of_finset_lem_14 {n} (e.symm c)
      rw [map_measureReal_apply (aux_sym_1256.aux_sym_1069.measurable_of_finset_lem _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg aux_sym_7730.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have aux_sym_4565 : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have h_step_53607 : Loc fun ω α => Z α ω % (q : ℤ) := (aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 aux_sym_4565 h_step_53607
  rw [measure_eq_of_zmod_lem hU, eq_of_measure_lem_4] at hg
  refine ⟨fun α => aux_decl_574 g fun ω => U ω α, ⟨hU.1.aux_decl_574 g, fun c => ?_⟩,
    le_trans (aux_le_lem_3747 fun ω hω => ?_) hg⟩
  · exact (aux_sym_1256.aux_eq_lem_7317 g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def auxDef_6973 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem aux_surjective_lem_35 [DecidableEq σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (auxDef_6973 α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [auxDef_6973, aux_sym_8036.symm]
  · simp [auxDef_6973, Function.update_apply, hδ]

end Hom

variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem prime_eventually_lem_2 : ∀ᶠ p in R.aux_sym_1167, p.2.Prime := by
  exact R.eventually_mem_lem_5.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem aux_iff_lem_584 {f g : ℕ × ℕ → ℝ} :
    f =O[R.aux_sym_1167] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterComapDef] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.aux_sym_1167 :=
    mem_of_superset prime_eventually_lem_2 fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.filterComapDef = R.aux_sym_1167 :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.filterComapDef)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem measure_iff_lem {Z : σ → auxDef_6683} : R.AuxNs1924 Z ↔
    (fun p : ℕ × Nat.Primes => aux_sym_5955 (aux_sym_7730.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => measureDef_15 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterComapDef] fun p => 1 / R.J p.1 := by
  rw [AuxNs6363.AuxNs1924, aux_iff_lem_584]
  simp only [measureDef_15, Nat.cast_pow]

theorem eventually_exp_le_lem : ∀ᶠ p in R.filterComapDef, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logDef_34 p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp tendsto_filter_lem_9).eventually_ge_atTop _).and
      (tendsto_filter_lem_9.eventually_ge_atTop 1)
  rw [R.prime_eventually_iff_lem]
  filter_upwards [R.eventually_mem_lem_5, R.tendsto_filter_lem_16.eventually hL] with p hw h_step_3617 hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨aux_sym_9303, aux_sym_5952⟩ := h_step_3617
  have hle := (R.aux_lem_5941 hw aux_sym_5952).2.2.1
  have h_step_35628 : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have aux_sym_5417 : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul h_step_35628.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 aux_sym_5417

theorem eventually_filter_le_of_log_lem_2 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.AuxNs408 (aux_sym_2745 Q))
    (h : R.aux_decl_53 (fun i => Real.log (Q i)) < R.aux_decl_53 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have h_step_9983 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9
  have hsum := h_step_9983.add hQ.tendsto_filter_lem_8.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.tendsto_nhds_lem_8 h, eventually_filter_lt_lem_3] with i hi aux_sym_5952
  have h_step_17208 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right aux_sym_5952, ← Real.log_mul aux_sym_5952.ne' h_step_17208.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos aux_sym_5952 h_step_17208)).1 hi).le

theorem zmod_eventually_of_filter_lem {u : auxDef_283} (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterComapDef, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.prime_eventually_iff_lem]
  filter_upwards [R.aux_lem_7048 u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem of_zmod_eventually_lem [DecidableEq σ] [DecidableEq τ] {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) {Z' : τ → auxDef_6683}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterComapDef, Function.Surjective (Φ p))
    (aux_sym_5944 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.aux_sym_7357 Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := aux_sym_1256.aux_sym_1069.aux_eq_lem_12531 hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have h_step_23817 : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have h_step_25190 : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [h_step_23817, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, h_step_25190]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (aux_sym_9130 _), Real.norm_of_nonneg (aux_sym_9130 _)]
    refine aux_le_lem_3747 fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (aux_sym_5944 p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end aux_sym_4249.AuxNs1028.AuxNs594
