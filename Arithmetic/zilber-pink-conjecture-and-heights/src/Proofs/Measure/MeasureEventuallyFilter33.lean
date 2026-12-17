module
public import Proofs.Measure.MeasureTendstoEventually25
public import Proofs.Measure.MeasurableMeasureZmod38
import Proofs.Measure.MeasureZmodTendsto7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 AuxNs647
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem aux_lem_23148 [DecidableEq σ] {Z : σ → auxDef_6683} {E E'} (h : R.aux_sym_7357 Z E) (h' : R.aux_sym_7357 Z E') (a) :
    S.aux_sym_7087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine of_eventually_lem_2 ?_
    filter_upwards [S.aux_sym_9699, h.1, h'.1] with p hz hu hu'
    rw [AuxNs647.aux_eq_zero_lem_1105 hz hu, AuxNs647.aux_eq_zero_lem_1105 hz hu']
  | add a b ha hb =>
    refine ((of_eventually_lem_2 ?_).trans (AuxNs647.aux_lem_14911 ha hb)).trans
      (of_eventually_lem_2 ?_)
    · filter_upwards [S.aux_sym_9699, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.aux_sym_9699, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := AuxNs647.aux_lem_7922 (S := S) (h.comp (AuxNs647.only q.1))
      (h'.comp (AuxNs647.only q.1)) (Pi.single ((), q.2) t)
    refine ((of_eventually_lem_2 ?_).trans one).trans (of_eventually_lem_2 ?_)
    · filter_upwards [S.aux_sym_9699, h.1] with p hz hu using AuxNs647.aux_eq_lem_7732 hz hu q t
    · filter_upwards [S.aux_sym_9699, h'.1] with p hz hu using (AuxNs647.aux_eq_lem_7732 hz hu q t).symm

theorem aux_le_lem_3417 {Z : auxDef_6683} {z} (h : R.AuxNs131 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.aux_decl_53 z ∧
    ∀ E, R.aux_sym_7357 (fun _ : Unit => Z) E → S.aux_sym_22 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, h_step_35869, aux_sym_3679⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := AuxNs647.aux_lem_28258 adm h_step_35869.1 aux_sym_3679
  obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (AuxNs6363.AuxNs212.aux_lem_15678 hL h)
  refine ⟨g • x, (S.aux_sym_1157 g x).trans_le ((S.aux_le_lem_6301 hx).trans hD), fun E hE => ?_⟩
  have h_step_5022 := (h_step_35869.smul hL.1 g).aux_lem_31228 hg
  refine ((aux_sym_22.aux_sym_192 ⟨y, hx, aux_sym_3679⟩ g).congr (of_eventually_lem_2 ?_)).congr
    (AuxNs647.aux_lem_7922 h_step_5022 hE _)
  filter_upwards [S.aux_sym_9699, h_step_35869.1] with p hz hu using hz.aux_sym_2144 _ _ _ hu

private theorem aux_lem_19153 [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.AuxNs131 (Z α) (z α)) {E} (hE : R.aux_sym_7357 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.aux_decl_53 (z q.1)) ∧ S.aux_sym_22 x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have aux_sym_1531 : S.D 0 = 0 := by simpa [AuxNs4291.zero_smul'] using S.aux_sym_2338 0 0
    refine ⟨0, by simp [aux_sym_1531], aux_sym_2057.congr (of_eventually_lem_2 ?_)⟩
    filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (AuxNs647.aux_eq_zero_lem_1105 hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, aux_sym_10513⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.aux_lem_14374 x y).trans ?_, (aux_sym_10513.box ry).congr (of_eventually_lem_2 ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, aux_sym_10513⟩ := S.aux_le_lem_3417 (h q.1) q.2
    have hq := hE.comp (AuxNs647.only q.1)
    refine ⟨t • x, ?_, ((aux_sym_10513 _ hq).smul t).congr (of_eventually_lem_2 ?_)⟩
    · rw [S.aux_sym_2338, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.aux_sym_9699, hE.1, hq.1] with p hz hu hu'
      rw [AuxNs647.aux_eq_lem_7732 hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem aux_lem_21340 {Z : σ → auxDef_6683} (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem aux_lem_14937 [DecidableEq σ] {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.aux_sym_7357 Z E) {a}
    {x : S.X} (hx : S.aux_sym_22 x fun p => S.ζ p (E p) a) : S.aux_sym_22 (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', h_step_42058, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.aux_lem_23148 (AuxNs647.aux_lem_8746 _ _ h_step_42058) hE a)
  · exact absurd ⟨l, x, E, AuxNs647.aux_lem_8746 _ _ hE, hx⟩ hc

private theorem aux_eq_zero_lem_1036 {Z : σ → auxDef_6683} (hi : ¬ R.AuxNs1924 Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((AuxNs647.aux_lem_8746 _ (Classical.decEq σ) hE).aux_lem_29610 hc.1) hi
  · rfl

private theorem aux_sym_9332 (g : aux_sym_7646) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.eq_of_nnreal_lem_501 g 0 _)
  rwa [AuxNs4291.zero_smul', AuxNs4291.zero_smul'] at e

theorem aux_lem_29677 [DecidableEq σ] {Z : σ → auxDef_6683} (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) {E} (hE : R.aux_sym_7357 Z E) (a) :
    S.aux_sym_22 (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.aux_lem_19153 hz hE a
  exact S.aux_lem_14937 (fun α i => (hz α).1 () i) hE hx

theorem aux_sym_1980 [DecidableEq σ] (Z : σ → auxDef_6683) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (hi : R.AuxNs1924 Z) :
    ∃ c : AuxNs3236 S.X (σ × Fin R.n) (aux_decl_156 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  have red := fun a => S.aux_lem_29677 h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).aux_lem_392 (((red a).box (red b)).congr (of_eventually_lem_2 ?_))
    filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).aux_lem_392 (((red a).smul t).congr (of_eventually_lem_2 ?_))
    filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).tendsto_nhds_lem_260 (red b)) (AuxNs647.tendsto_nhds_of_eventually_lem_14 hE.1 a b)

theorem aux_sym_3356 (Z : σ → auxDef_6683) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z)
    (hi : R.AuxNs1924 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  refine (S.aux_lem_29677 h hE a).aux_lem_392
    ((S.aux_lem_29677 (fun β => h (e β)) (hE.comp e) _).congr (of_eventually_lem_2 ?_))
  filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem aux_sym_9002 (Z : σ → auxDef_6683) (g : aux_sym_7646) (a) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := aux_lem_21340 h
  by_cases hi : R.AuxNs1924 Z
  · obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 l hi
    have hs : ∀ α, ∃ z, R.AuxNs131 (g • Z α) z :=
      fun α => (h α).imp fun _ hz => AuxNs6363.AuxNs212.smul hz g
    refine ((S.aux_lem_29677 h hE a).aux_sym_192 g).aux_lem_392
      ((S.aux_lem_29677 hs (hE.smul l g) a).congr (of_eventually_lem_2 ?_))
    filter_upwards [S.aux_sym_9699, hE.1] with p hz hu using (hz.aux_sym_2144 _ a _ hu).symm
  · have hi' : ¬ R.AuxNs1924 fun α => g • Z α := fun h' =>
      hi (h'.aux_lem_19118 (fun α i => (l α i).aux_decl_574 (g i)) l (AuxNs6363.aux_lem_637 l g))
    rw [S.aux_eq_zero_lem_1036 hi, S.aux_eq_zero_lem_1036 hi', S.aux_sym_9332]

theorem aux_sym_1419 (Z Z' : σ → auxDef_6683) (a) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.AuxNs2649 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.AuxNs1924 Z
  · obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
    exact (S.aux_lem_29677 h hE a).aux_lem_392 (S.aux_lem_14937 l (hE.aux_lem_31228 e) (S.aux_lem_29677 h hE a))
  · have hi' : ¬ R.AuxNs1924 Z' := fun h' => hi (h'.aux_lem_19118 l (aux_lem_21340 h)
      (AuxNs6363.aux_lem_31016 l (aux_lem_21340 h) fun α => (e α).symm))
    rw [S.aux_eq_zero_lem_1036 hi, S.aux_eq_zero_lem_1036 hi']

theorem aux_sym_10435 [DecidableEq σ] (Z : σ → auxDef_6683) (α γ : σ) (β χ : auxDef_283) (a) (aux_sym_8036 : α ≠ γ)
    (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (hi : R.AuxNs1924 Z) (hβ : R.AuxNs408 β) (h_step_4571 : R.AuxNs408 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.AuxNs131 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact aux_lem_21340 h δ i
  have h_step_42058 := hE.aux_sym_4519 (χ := χ) aux_sym_8036 hβ h0
  refine (S.aux_lem_14937 l' h_step_42058 ((S.aux_lem_29677 h hE a).congr (of_eventually_lem_2 ?_))).aux_lem_392
    ((S.aux_lem_29677 h hE a).congr (of_eventually_lem_2 ?_)) <;>
  · filter_upwards [S.aux_sym_9699, hE.1, AuxNs594.zmod_eventually_of_filter_lem hβ h0] with p hz hu hb
    exact (hz.aux_sym_4519 _ a α γ _ _ aux_sym_8036 hb hu hl).symm

theorem aux_sym_3358 (Z : auxDef_6683) (z) (a : Fin R.n → ℝ≥0) (h : R.AuxNs131 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ aux_sym_127 R.n S.κ a * R.aux_decl_53 z := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 h.1 (AuxNs6363.AuxNs212.aux_lem_17768 h)
  obtain ⟨x, hD, hx⟩ := S.aux_lem_19153 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.aux_lem_29677 (fun _ => ⟨z, h⟩) hE _).aux_lem_392 hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, aux_sym_127, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end AuxStruct10

end aux_sym_4249.AuxNs1028
