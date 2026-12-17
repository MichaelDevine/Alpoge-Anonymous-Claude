module
public import Proofs.Measure.MeasureSubgroupPrimeEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2171
variable {R : AuxNs6363} {a b c : ℕ → ℕ}

noncomputable def aux_sym_165 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.aux_sym_7739 α = k} => d.Z α) fun p => top R.n 1 p.2

def aux_decl_373 (d : AuxNs2914.aux_sym_2482 R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem aux_lem_15662 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) {N : ℕ → ℕ} (hN : R.AuxNs408 (aux_sym_2745 N))
    (aux_sym_6804 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (aux_sym_360.fin (u β)).AuxNs149 R ∧ (aux_sym_360.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • aux_sym_165 W d (l β))) ≤ auxDef_7463 R.n r * r * √W.toAuxStruct239.aux_sym_619 := by
  classical
  obtain ⟨𝒢, h𝒢, h_step_50292, h_step_52168⟩ := W.good (aux_decl_373 d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', h_step_37774⟩ := R.finset_lem_9 𝒢 h𝒢 h_step_50292 N hN aux_sym_6804 m hw
  have h_step_3053 : ∀ β i, Ps β i ⊆ R.aux_sym_3054 i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_step_3053 β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have aux_sym_7870 : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' aux_sym_8036 =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i aux_sym_8036) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, h_step_1592⟩ := aux_lem_31902 d l aux_sym_7870 hw h_step_37774 hcop hr ht
  have aux_sym_2202 : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • aux_sym_165 W d (l β))) ≤ auxDef_7463 R.n r * r * √W.toAuxStruct239.aux_sym_619 := by
    intro β
    obtain ⟨K, hK⟩ := hH.aux_lem_20 β
    have h_step_31753 : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, aux_sym_3679⟩ := aux_lem_593 W.toAuxStruct239 (Ps := Ps β) (h_step_3053 β)
      (fun P hP => h_step_52168 P (hP.mono fun i hi => hsub β i hi)) (of_tendsto_nhds_lem_26 hw (h_step_37774 β))
      (σ := {α // d.aux_sym_7739 α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.aux_sym_9487 α⟩) (d.aux_sym_662 (l β)) hr K
      fun g hg α => h_step_1592 β g ((h_step_31753 g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((h_step_31753 g).2 hg), aux_sym_3679⟩
  choose pt hfix h_step_42453 using aux_sym_2202
  refine ⟨u, pt, fun β => ⟨of_tendsto_nhds_lem_26 hw (h_step_37774 β), AuxNs6363.aux_eq_lem_283 (h_step_37774 β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, h_step_42453⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ aux_sym_8036 =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 aux_sym_8036))
    fun P hP => (hprime β i P hP).squarefree

theorem le_of_dist_nnreal_lem_12 (W : AuxStruct239 R) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (aux_sym_3679 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * aux_sym_6129 x ω - aux_sym_2804 x * e ≤ W.aux_sym_5047 𝔭 x p := by
  have hb := W.aux_sym_10076 𝔭 x (r • ω) h
  have hl := W.dist_le_lem_37 h x (W.ν 𝔭 (r • ω)) p
  rw [AuxNs4291.eq_of_nnreal_lem_418] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_3679 (show 0 ≤ aux_sym_2804 x from dist_nonneg)]

theorem dist_le_of_nnreal_lem_41 (W : AuxStruct239 R) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (aux_sym_3679 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * aux_sym_2804 ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_fld_11 𝔭 (r • ω) h, AuxNs4291.aux_eq_lem_14871] at ht
  linarith

theorem sum_le_lem_351 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.aux_sym_2064 d x - v * (∑ k, aux_sym_2804 (aux_sym_165 W d k)) * aux_sym_2804 x ≤ ∑ k, s k * aux_sym_6129 x (aux_sym_165 W d k) := by
  have key : ∀ k, d.t k * aux_sym_6129 x (aux_sym_165 W d k) - v * aux_sym_2804 (aux_sym_165 W d k) * aux_sym_2804 x ≤ s k * aux_sym_6129 x (aux_sym_165 W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * aux_sym_6129 x (aux_sym_165 W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((AuxNs4291.aux_le_lem_2748 x (aux_sym_165 W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [AuxNs2914.aux_sym_2064, aux_sym_165, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem aux_lem_25526 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) {N : ℕ → ℕ} (hN : R.AuxNs408 (aux_sym_2745 N))
    (aux_sym_6804 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (aux_sym_6589 : 0 < v) :
    ∃ τ : W.toAuxStruct239.AuxNs3, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, aux_sym_2804 (aux_sym_165 W d k) + auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619) ∧
      ∀ x, W.aux_sym_2064 d x - (v * ∑ k, aux_sym_2804 (aux_sym_165 W d k) + (∑ k, d.t k) * (auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619)) * aux_sym_2804 x ≤
        τ.aux_sym_5421 x := by
  classical
  choose B hB using fun k => aux_le_lem_2665 (d.aux_sym_2130 k) aux_sym_6589
  obtain ⟨m, l, hl⟩ := aux_lem_25664 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619 with h_step_49467
  have he : 0 ≤ e := by rw [h_step_49467, auxDef_7463]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, h_step_6258, hcop, h_step_34648, hN', hfix, h_step_42453⟩ := aux_lem_15662 W d hN aux_sym_6804 l (div_pos aux_sym_6589 hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, aux_sym_2804 (aux_sym_165 W d (l β)) ≤ ∑ k, aux_sym_2804 (aux_sym_165 W d k) := fun β =>
    Finset.single_le_sum (f := fun k => aux_sym_2804 (aux_sym_165 W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (h_step_6258 β).1, fun β β' aux_sym_8036 => Eventually.of_forall fun i => hcop i aux_sym_8036, h_step_34648, hfix,
      v * (∑ k, aux_sym_2804 (aux_sym_165 W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := dist_le_of_nnreal_lem_41 W.toAuxStruct239 (h_step_6258 β).1 (aux_sym_165 W d (l β)) (r : ℝ≥0) (h_step_42453 β)
    push_cast at h1
    rw [(h_step_6258 β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 aux_sym_6589.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg aux_sym_6589.le hr'.le)]
  ·
    have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
    have h_step_12338 : ∀ β, v * aux_sym_6129 x (aux_sym_165 W d (l β)) - v * e * aux_sym_2804 x ≤ (aux_sym_360.fin (u β)).depth R * W.aux_sym_5047 _ x (pt β) := by
      intro β
      have h := le_of_dist_nnreal_lem_12 W.toAuxStruct239 (h_step_6258 β).1 x (aux_sym_165 W d (l β)) (r : ℝ≥0) (h_step_42453 β)
      push_cast at h
      rw [(h_step_6258 β).2, div_mul_eq_mul_div, le_div_iff₀ hr', h_step_49467]
      nlinarith [mul_le_mul_of_nonneg_left h aux_sym_6589.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => h_step_12338 β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h_step_23817 : ∑ β, v * aux_sym_6129 x (aux_sym_165 W d (l β)) = ∑ k, (B k * v) * aux_sym_6129 x (aux_sym_165 W d k) := by
      rw [hl fun k => v * aux_sym_6129 x (aux_sym_165 W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have aux_sym_6910 := sum_le_lem_351 W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (aux_sym_360.fin (u β)).depth R * W.aux_sym_5047 _ x (pt β)
    nlinarith [hsum, h_step_23817, aux_sym_6910, hmul]

end aux_sym_4249.AuxNs1028.AuxNs2171
