module

public import Proofs.Measure.MeasureSubgroupCoprimeEq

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
  obtain ⟨𝒢, h_step_3053, h_step_50292, h_step_52168⟩ := W.good (aux_decl_373 d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, h_step_37774⟩ := R.finset_lem_9 𝒢 h_step_3053 h_step_50292 N hN aux_sym_6804 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_step_3053 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_step_54194⟩ := aux_lem_31902 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_step_37774 hcop hr ht
  have point := fun β => (hH.aux_lem_20 β).elim fun G hG => (aux_lem_593 W.toAuxStruct239 (𝔖 := aux_decl_373 d)
    (fun i => (hPs β i).trans (h_step_3053 i)) (fun P hP => h_step_52168 P (hP.mono fun i hi => hPs β i hi))
    (of_tendsto_nhds_lem_26 hw (h_step_37774 β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.aux_sym_9487 α⟩) (d.aux_sym_662 (l β)) hr G
    fun g hg α => h_step_54194 β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix aux_sym_3679 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨of_tendsto_nhds_lem_26 hw (h_step_37774 β), AuxNs6363.aux_eq_lem_283 (h_step_37774 β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, aux_sym_3679⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem le_of_dist_nnreal_lem_12 (W : AuxStruct239 R) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (aux_sym_3679 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * aux_sym_6129 x ω - aux_sym_2804 x * e ≤ W.aux_sym_5047 𝔭 x p := by
  have h₁ := W.aux_sym_10076 𝔭 x (r • ω) h
  have h₂ := W.dist_le_lem_37 h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left aux_sym_3679 (dist_nonneg : 0 ≤ aux_sym_2804 x)
  rw [AuxNs4291.eq_of_nnreal_lem_418] at h₁
  rw [dist_comm] at h₂
  linarith

theorem dist_le_of_nnreal_lem_41 (W : AuxStruct239 R) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (aux_sym_3679 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * aux_sym_2804 ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_fld_11 𝔭 _ h, AuxNs4291.aux_eq_lem_14871] at h₁
  linarith

theorem sum_le_lem_351 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.aux_sym_2064 d x - v * (∑ k, aux_sym_2804 (aux_sym_165 W d k)) * aux_sym_2804 x ≤ ∑ k, s k * aux_sym_6129 x (aux_sym_165 W d k) := by
  rw [AuxNs2914.aux_sym_2064, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (AuxNs4291.aux_le_lem_2748 x (aux_sym_165 W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold aux_sym_165 at this ⊢
  linarith

theorem aux_lem_25526 (W : AuxNs2914 R a b c) (d : AuxNs2914.aux_sym_2482 R) {N : ℕ → ℕ} (hN : R.AuxNs408 (aux_sym_2745 N))
    (aux_sym_6804 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (aux_sym_6589 : 0 < v) :
    ∃ τ : W.toAuxStruct239.AuxNs3, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, aux_sym_2804 (aux_sym_165 W d k) + auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619) ∧
      ∀ x, W.aux_sym_2064 d x - (v * ∑ k, aux_sym_2804 (aux_sym_165 W d k) + (∑ k, d.t k) * (auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619)) * aux_sym_2804 x ≤
        τ.aux_sym_5421 x := by
  choose B hB hB' using fun k => aux_le_lem_2665 (d.aux_sym_2130 k) aux_sym_6589
  obtain ⟨m, l, hl⟩ := aux_lem_25664 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, aux_sym_1175, aux_sym_5767, off, fixed, aux_sym_3679⟩ := aux_lem_15662 W d hN aux_sym_6804 l (div_pos aux_sym_6589 hr') hr fibre
  set e := auxDef_7463 R.n r * √W.toAuxStruct239.aux_sym_619 with he
  have he0 : 0 ≤ e := by
    rw [he, auxDef_7463]
    positivity
  have aux_sym_827 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • aux_sym_165 W d (l β))) ≤ r * e := fun β =>
    (aux_sym_3679 β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have aux_sym_2510 : ∀ β, (aux_sym_360.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, aux_sym_2804 (aux_sym_165 W d k) + e) := fun β => by
    have h₁ := dist_le_of_nnreal_lem_41 W.toAuxStruct239 (ok β).1 _ _ (aux_sym_827 β)
    have h₂ : aux_sym_2804 (aux_sym_165 W d (l β)) ≤ ∑ k, aux_sym_2804 (aux_sym_165 W d k) :=
      Finset.single_le_sum (f := fun k => aux_sym_2804 (aux_sym_165 W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) aux_sym_6589.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => aux_sym_1175 i h, aux_sym_5767, fixed, _, aux_sym_2510⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * aux_sym_6129 x (aux_sym_165 W d (l β)) - v * (e * aux_sym_2804 x) ≤ (aux_sym_360.fin (u β)).depth R * W.aux_sym_5047 _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (le_of_dist_nnreal_lem_12 W.toAuxStruct239 (ok β).1 x _ _ (aux_sym_827 β)) (div_pos aux_sym_6589 hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * aux_sym_6129 x (aux_sym_165 W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := sum_le_lem_351 W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ aux_sym_2804 x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end aux_sym_4249.AuxNs1028.AuxNs2171
