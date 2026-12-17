module

public import Proofs.Measure.MeasureEventuallyFilterExists
public import Proofs.Measure.MeasurePrimeCoprime
import Proofs.Measure.MeasureZmodCoprimeEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2206
open AuxNs2171
variable {R : AuxNs6363} {σ : Type} [Fintype σ]

def aux_decl_373 (R : AuxNs6363) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem aux_lem_4165 (z : σ → ℕ → ℝ) (α : σ) : AuxStruct239.AuxStruct14 R (aux_decl_373 R z) (z α) := fun k => ⟨(α, k), rfl⟩

def AuxNs99 (W : AuxStruct239 R) (Z : σ → auxDef_6683) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → auxDef_6683), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) → W.aux_sym_8606 (aux_decl_373 R z) P →
    R.AuxNs212 Z₂ z → (∀ α, R.aux_decl_141 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem aux_lem_31902 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.aux_decl_53 (z α)) :
    ∃ H : Fin m → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.aux_decl_141 (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have aux_sym_10202 := fun α => tendsto_nhds_mem_of_finset_lem Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at aux_sym_10202
  refine mem_of_coprime_eventually_lem h.1 (fun b α i => u b i ^ k α) ?_
    (h.aux_decl_215 (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => of_tendsto_nhds_lem_16 (aux_sym_10202 α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_filter_le_of_tendsto_lem_3 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((AuxNs6363.aux_eq_lem_283 (aux_sym_10202 α)).trans_lt (ht α))

theorem aux_lem_593 (W : AuxStruct239 R) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : AuxNs99 W Z z k a e) {Ps : ℕ → Finset ℕ} (h_step_3053 : ∀ i, Ps i ⊆ R.aux_sym_3054 i)
    (h_step_52168 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.aux_sym_8606 (aux_decl_373 R z) P)
    (ok : (aux_sym_360.fin fun i => ∏ P ∈ Ps i, P).AuxNs149 R) (G : Subgroup aux_sym_7646)
    (hG : ∀ g ∈ G, ∀ α, R.aux_decl_141 (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : aux_sym_7646)⟩
  obtain ⟨p, fix, aux_sym_3679⟩ := AuxNs355.aux_lem_31132 (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.fld_1903 _ _ _ ok, W.aux_sym_9002 _ _ _ fun α => ⟨_, h.aux_sym_10048 α⟩, dist_comm]
      refine W.aux_sym_1373 Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_step_3053 i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => h_step_3053 i hi) (h_step_52168 P hP) (h.smul g) fun α => ?_
      exact of_eventually_filter_lem_6 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, aux_sym_3679⟩

theorem aux_lem_15662 {a' b c : ℕ → ℕ} (W : AuxNs2914 R a' b c) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : AuxNs99 W.toAuxStruct239 Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.aux_decl_53 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (aux_sym_360.fin (u β)).AuxNs149 R ∧ (aux_sym_360.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h_step_3053, h_step_50292, h_step_52168⟩ := W.good (aux_decl_373 R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, h_step_37774⟩ :=
    R.finset_lem_9 𝒢 h_step_3053 h_step_50292 1 (AuxNs6363.aux_lem_2524 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_step_3053 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_step_54194⟩ := aux_lem_31902 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_step_37774 hcop hk ht
  have point := fun β => (hH.aux_lem_20 β).elim fun G hG => (aux_lem_593 W.toAuxStruct239 h st
    (fun i => (hPs β i).trans (h_step_3053 i)) (fun P hP => h_step_52168 P (hP.mono fun i hi => hPs β i hi))
    (of_tendsto_nhds_lem_26 hw (h_step_37774 β)) G fun g hg α => h_step_54194 β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix aux_sym_3679 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨of_tendsto_nhds_lem_26 hw (h_step_37774 β), AuxNs6363.aux_eq_lem_283 (h_step_37774 β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, aux_sym_3679⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end aux_sym_4249.AuxNs1028.AuxNs2206
