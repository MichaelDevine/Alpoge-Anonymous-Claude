module

public import Proofs.Measure.MeasureTendstoEventually8
public import Proofs.Measure.MeasurableMeasureZmod7
import Proofs.Measure.MeasureZmodTendsto3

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
  have both := S.aux_sym_9699.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact of_eventually_lem_2 (both.mono fun p hp => (aux_eq_zero_lem_1105 hp.1 hp.2.1).trans (aux_eq_zero_lem_1105 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((of_eventually_lem_2 (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (aux_lem_14911 ha hb)).trans
      (of_eventually_lem_2 (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((of_eventually_lem_2 (both.mono fun p hp => aux_eq_lem_7732 hp.1 hp.2.1 q t)).trans
      (aux_lem_7922 (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (of_eventually_lem_2 (both.mono fun p hp => (aux_eq_lem_7732 hp.1 hp.2.2 q t).symm))

private theorem aux_lem_5077 [DecidableEq σ] {Z : σ → auxDef_6683} {E} (hE : R.aux_sym_7357 Z E) {x : S.X} {a}
    (h : S.aux_sym_22 x fun p => S.ζ p (E p) a) (g : aux_sym_7646) :
    S.aux_sym_22 (g • x) fun p => S.ζ p (fun α => aux_decl_574 (g p.1) (E p α)) a :=
  (h.aux_sym_192 g).congr (of_eventually_lem_2 ((S.aux_sym_9699.and hE.1).mono fun p hp => hp.1.aux_sym_2144 _ a (g p.1) hp.2))

theorem aux_le_lem_3417 {Z : auxDef_6683} {z} (h : R.AuxNs131 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.aux_decl_53 z ∧
    ∀ E, R.aux_sym_7357 (fun _ : Unit => Z) E → S.aux_sym_22 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, aux_sym_3679⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := aux_lem_28258 adm hat.1 aux_sym_3679
  obtain ⟨g, hg⟩ := AuxNs6363.aux_exists_lem_200 hL.1 h.1 (AuxNs6363.AuxNs212.aux_lem_15678 hL h)
  refine ⟨g • x, (S.aux_sym_1157 g x).trans_le ((S.aux_le_lem_6301 rep).trans height), fun E hE => ?_⟩
  exact (S.aux_lem_5077 hat ⟨y, rep, aux_sym_3679⟩ g).congr (S.aux_lem_23148 ((hat.smul hL.1 g).aux_lem_31228 hg) hE _)

private theorem aux_lem_19153 [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.AuxNs131 (Z α) (z α)) {E} (hE : R.aux_sym_7357 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.aux_decl_53 (z q.1)) ∧ S.aux_sym_22 x fun p => S.ζ p (E p) a := by
  have both := S.aux_sym_9699.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, aux_sym_2057.congr (of_eventually_lem_2 (both.mono fun p hp => (aux_eq_zero_lem_1105 hp.1 hp.2).symm))⟩
    simpa using (S.aux_sym_2338 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, aux_sym_10513⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.aux_lem_14374 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (aux_sym_10513.box ry).congr (of_eventually_lem_2 (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, aux_sym_10513⟩ := S.aux_le_lem_3417 (h q.1) q.2
    refine ⟨t • x, ?_, ((aux_sym_10513 _ (hE.comp (only q.1))).smul t).congr (of_eventually_lem_2 (both.mono fun p hp => ?_))⟩
    · rw [S.aux_sym_2338, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← aux_eq_lem_7732 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem aux_lem_21340 {Z : σ → auxDef_6683} (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem aux_lem_29677 [DecidableEq σ] {Z : σ → auxDef_6683} (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) {E} (hE : R.aux_sym_7357 Z E) (a) :
    S.aux_sym_22 (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.aux_lem_19153 (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', h_step_42058, red⟩ := good.2.choose_spec
    exact red.congr (S.aux_lem_23148 (aux_lem_8746 _ _ h_step_42058) hE a)
  · exact absurd ⟨aux_lem_21340 h, x, E, aux_lem_8746 _ _ hE, hx⟩ good

private theorem aux_eq_zero_lem_1036 {Z : σ → auxDef_6683} (hi : ¬ R.AuxNs1924 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@AuxNs6363.aux_sym_7357.aux_lem_29610 _ _ _ (_) _ _ hE l)

theorem aux_sym_1980 [DecidableEq σ] (Z : σ → auxDef_6683) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (hi : R.AuxNs1924 Z) :
    ∃ c : AuxNs3236 S.X (σ × Fin R.n) (aux_decl_156 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  have both := S.aux_sym_9699.and hE.1
  have red := S.aux_lem_29677 h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (of_eventually_lem_2 (both.mono fun p hp => hp.1.add _ a b hp.2))).aux_lem_392
      ((red a).box (red b))
  · exact ((red _).congr (of_eventually_lem_2 (both.mono fun p hp => hp.1.smul _ t a hp.2))).aux_lem_392 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_nhds_lem_260 (red b)) (tendsto_nhds_of_eventually_lem_14 hE.1 a b)
theorem aux_sym_3356 (Z : σ → auxDef_6683) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z)
    (hi : R.AuxNs1924 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  exact ((S.aux_lem_29677 h hE a).congr (of_eventually_lem_2 ((S.aux_sym_9699.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).aux_lem_392 (S.aux_lem_29677 (fun β => h (e β)) (hE.comp e) _)
theorem aux_sym_9002 (Z : σ → auxDef_6683) (g : aux_sym_7646) (a) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.AuxNs131 (g • Z α) z := fun α => (h α).imp fun z hz => AuxNs6363.AuxNs212.smul hz g
  by_cases hi : R.AuxNs1924 Z
  · obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
    exact (S.aux_lem_5077 hE (S.aux_lem_29677 h hE a) g).aux_lem_392 (S.aux_lem_29677 h' (hE.smul (aux_lem_21340 h) g) a)
  · rw [S.aux_eq_zero_lem_1036 hi, S.aux_eq_zero_lem_1036 fun hi' => hi
      (hi'.aux_lem_19118 (aux_lem_21340 h') (aux_lem_21340 h) (AuxNs6363.aux_lem_637 (aux_lem_21340 h) g))]
    have zero : S.auxDef_6148 g 0 = 0 := by simpa only [aux_sym_10020.zero_smul'] using S.eq_of_nnreal_lem_501 g 0 0
    exact Subtype.ext zero
theorem aux_sym_1419 (Z Z' : σ → auxDef_6683) (a) (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.AuxNs2649 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.AuxNs131 (Z' α) z := fun α => (h α).imp fun z hz =>
    AuxNs6363.AuxNs212.aux_lem_19118 hz (fun _ => l α) (AuxNs6363.aux_lem_31016 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.AuxNs1924 Z
  · obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
    exact (S.aux_lem_29677 h hE a).aux_lem_392 (S.aux_lem_29677 h' (hE.aux_lem_31228 e) a)
  · rw [S.aux_eq_zero_lem_1036 hi, S.aux_eq_zero_lem_1036 fun hi' => hi
      (hi'.aux_lem_19118 l (aux_lem_21340 h) (AuxNs6363.aux_lem_31016 (aux_lem_21340 h) l e).symm)]
theorem aux_sym_10435 [DecidableEq σ] (Z : σ → auxDef_6683) (α γ : σ) (β χ : auxDef_283) (a) (aux_sym_8036 : α ≠ γ)
    (h : ∀ α, ∃ z, R.AuxNs131 (Z α) z) (hi : R.AuxNs1924 Z) (hβ : R.AuxNs408 β) (h_step_4571 : R.AuxNs408 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.AuxNs131 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 (aux_lem_21340 h) hi
  have h' : ∀ δ, ∃ z, R.AuxNs131 (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.aux_lem_29677 h' (hE.aux_sym_4519 aux_sym_8036 hβ h0) a).congr (of_eventually_lem_2 ?_)).aux_lem_392 (S.aux_lem_29677 h hE a)
  filter_upwards [S.aux_sym_9699, hE.1, AuxNs594.zmod_eventually_of_filter_lem hβ h0] with p hζ hu unit using hζ.aux_sym_4519 _ a α γ _ _ aux_sym_8036 unit hu hl
theorem aux_sym_3358 (Z : auxDef_6683) (z) (a : Fin R.n → ℝ≥0) (h : R.AuxNs131 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ aux_sym_127 R.n S.κ a * R.aux_decl_53 z := by
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 h.1 (AuxNs6363.AuxNs212.aux_lem_17768 h)
  obtain ⟨x, hx, red⟩ := S.aux_lem_19153 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.aux_lem_29677 (fun _ => ⟨z, h⟩) hE _).aux_lem_392 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, aux_sym_127, Finset.sum_mul, mul_assoc]
end AuxStruct10

end aux_sym_4249.AuxNs1028
