import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u v

open TopologicalSpace AlgebraicGeometry

namespace SchemesCurvesNs936

open Order in
private theorem irred_prop_lem_16 {Z : Type*} [TopologicalSpace Z] :
    topologicalKrullDim Z =
      ⨆ p : LTSeries (IrreducibleCloseds Z), (p.length : WithBot ℕ∞) := rfl

private def irredClosedIrredDef {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) : IrreducibleCloseds X :=
  ⟨Subtype.val '' a.1, a.2.image _ continuous_subtype_val.continuousOn,
    hY.isClosedMap_subtype_val _ a.3⟩

private theorem irred_eq_of_closed_lem {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irredClosedIrredDef hY a : IrreducibleCloseds X) : Set X) = Subtype.val '' (a : Set ↥Y) := rfl

private theorem irred_subset_of_closed_lem {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((irredClosedIrredDef hY a : IrreducibleCloseds X) : Set X) ⊆ Y := by
  rw [irred_eq_of_closed_lem]
  rintro x ⟨y, -, rfl⟩
  exact y.2

private theorem schemes_curves_prop_of_closed_lem_10 {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : StrictMono (irredClosedIrredDef hY) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, irred_eq_of_closed_lem, irred_eq_of_closed_lem]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : Subtype.val '' (a : Set ↥Y) = Subtype.val '' (b : Set ↥Y) := by
      rw [← irred_eq_of_closed_lem hY a, ← irred_eq_of_closed_lem hY b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h1))

private theorem closed_irred_mem_lem {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsIrreducible s) :
    ∃ C : Set X, C ∈ irreducibleComponents X ∧ IsIrreducible C ∧ IsClosed C ∧ s ⊆ C := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_preirreducible s hs.2
  have h_irred_hyp_40 : IsIrreducible t := ⟨hs.1.mono hst, ht⟩
  have htc : closure t = t := hmax (closure t) ht.closure subset_closure
  exact ⟨t, ⟨h_irred_hyp_40, fun u hu htu => le_of_eq (hmax u hu.2 htu)⟩, h_irred_hyp_40,
    closure_eq_iff_isClosed.mp htc, hst⟩

private theorem irred_nonempty_lem {Z : Type u} [TopologicalSpace Z] (z : Z) :
    Nonempty (IrreducibleCloseds Z) :=
  ⟨⟨closure {z}, ⟨⟨z, subset_closure rfl⟩, isPreirreducible_singleton.closure⟩,
    isClosed_closure⟩⟩

open Order in
theorem schemes_curves_lt_of_closed_lem_2
    {X : Type u} [TopologicalSpace X] (Y : Set X) (hY : IsClosed Y) (coeff_ne_zero_of_val_lem : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim X < ⊤) :
    topologicalKrullDim ↥Y < topologicalKrullDim X := by
  have key : ∀ p : LTSeries (IrreducibleCloseds ↥Y),
      (((p.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    intro p
    obtain ⟨q, h_step_hyp_30040, h_step_hyp_26182⟩ :
        ∃ q : LTSeries (IrreducibleCloseds X),
          q.length = p.length ∧ q.last = irredClosedIrredDef hY p.last :=
      ⟨p.map (irredClosedIrredDef hY) (schemes_curves_prop_of_closed_lem_10 hY), rfl, rfl⟩
    obtain ⟨C, h_poly_hyp_52, h_step_hyp_45642, h_subset_hyp_198, hsub⟩ := closed_irred_mem_lem q.last.2
    have h_step_hyp_7400 : ((q.last : IrreducibleCloseds X) : Set X)
        ⊆ ((⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) : Set X) := hsub
    have hlt : q.last < (⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) := by
      refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp h_step_hyp_7400) ?_
      intro h
      refine hcomp C h_poly_hyp_52 ?_
      have hc : ((⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) : Set X) ⊆ Y := by
        rw [← h, h_step_hyp_26182]
        exact irred_subset_of_closed_lem hY p.last
      exact hc
    have hs1 : (q.snoc (⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) hlt).length = q.length + 1 := rfl
    have det_eq_lem_132 : (q.snoc (⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) hlt).length = p.length + 1 := by
      omega
    have h1 : ((q.snoc (⟨C, h_step_hyp_45642, h_subset_hyp_198⟩ : IrreducibleCloseds X) hlt).length : WithBot ℕ∞)
        ≤ ⨆ r : LTSeries (IrreducibleCloseds X), (r.length : WithBot ℕ∞) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) _
    rw [det_eq_lem_132] at h1
    rw [irred_prop_lem_16, WithBot.coe_natCast]
    exact h1
  obtain ⟨sumDef_200, hy0⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨a0⟩ := irred_nonempty_lem (⟨sumDef_200, hy0⟩ : ↥Y)
  have hp0 : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    key ⟨0, fun _ => a0, fun i => i.elim0⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro hb
    rw [hb] at hp0
    exact WithBot.coe_ne_bot (le_bot_iff.mp hp0)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have h_ne_hyp_62 : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp h_ne_hyp_62
  have hD : topologicalKrullDim X = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← he, ← hN]
  rw [hD] at hp0
  have hN1 : 1 ≤ N := by
    have h2 := WithBot.coe_le_coe.mp hp0
    exact_mod_cast h2
  have hbound : (⨆ p : LTSeries (IrreducibleCloseds ↥Y), (p.length : WithBot ℕ∞))
      ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
    refine iSup_le fun p => ?_
    show ((p.length : ℕ) : WithBot ℕ∞) ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞)
    have hk := key p
    rw [hD] at hk
    have h3 : p.length + 1 ≤ N := by
      have h2 := WithBot.coe_le_coe.mp hk
      exact_mod_cast h2
    have h4 : p.length ≤ N - 1 := by omega
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)
  have h5 : N - 1 < N := by omega
  have core_arithmetic_eq_lem_23628 : (((N - 1 : ℕ)) : ℕ∞) < ((N : ℕ) : ℕ∞) := by exact_mod_cast h5
  rw [irred_prop_lem_16 (Z := ↥Y), hD]
  exact lt_of_le_of_lt hbound (WithBot.coe_lt_coe.mpr core_arithmetic_eq_lem_23628)

private def irredIrredDef {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) : IrreducibleCloseds Y :=
  ⟨e '' a.1, a.2.image e e.continuous.continuousOn, e.isClosedMap _ a.3⟩

private theorem irred_eq_lem_16 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) :
    ((irredIrredDef e a : IrreducibleCloseds Y) : Set Y) = e '' (a : Set X) := rfl

private theorem schemes_curves_prop_lem_582 {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : StrictMono (irredIrredDef e) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, irred_eq_lem_16, irred_eq_lem_16]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : e '' (a : Set X) = e '' (b : Set X) := by
      rw [← irred_eq_lem_16 e a, ← irred_eq_lem_16 e b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr e.injective h1))

open Order in
private theorem schemes_curves_le_lem_54 {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [irred_prop_lem_16 (Z := X), irred_prop_lem_16 (Z := Y)]
  refine iSup_le fun p => ?_
  have h := le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞))
    (p.map (irredIrredDef e) (schemes_curves_prop_lem_582 e))
  exact h

theorem schemes_curves_eq_lem_3760 {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (schemes_curves_le_lem_54 e) (schemes_curves_le_lem_54 e.symm)

private theorem schemes_curves_lt_lem_42 {a b : WithBot ℕ∞} (h : a < b) (hb : b < ⊤) :
    absDef_482 a < absDef_482 b := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe n =>
    have hn : n ≠ ⊤ := by
      rintro rfl
      exact lt_irrefl _ hb
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [schemes_curves_eq_zero_lem_94, scheme_eq_lem_170]
      omega
    | coe m =>
      have hmn : m < n := WithBot.coe_lt_coe.mp h
      have hm : m ≠ ⊤ := ne_top_of_lt hmn
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hm
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hn
      subst hM
      subst hN
      rw [scheme_eq_lem_170, scheme_eq_lem_170]
      have hMN : M < N := by exact_mod_cast hmn
      have e1 : ((M : ℕ∞)).toNat = M := by simp
      have e2 : ((N : ℕ∞)).toNat = N := by simp
      omega

theorem schemes_curves_lt_of_scheme_lem_28 (Z X : Scheme.{u})
    (h : topologicalKrullDim ↥Z < topologicalKrullDim ↥X)
    (hfin : topologicalKrullDim ↥X < ⊤) :
    schemeSchemeDef_8 Z < schemeSchemeDef_8 X := schemes_curves_lt_lem_42 h hfin

theorem schemes_curves_lt_of_closed_scheme_lem_2 (X Z : Scheme.{u}) (Y : Set ↥X)
    (hY : IsClosed Y) (coeff_ne_zero_of_val_lem : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents ↥X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim ↥X < ⊤)
    (e : ↥Z ≃ₜ ↥Y) :
    schemeSchemeDef_8 Z < schemeSchemeDef_8 X := by
  have h := schemes_curves_lt_of_closed_lem_2 Y hY coeff_ne_zero_of_val_lem hcomp
    hfin
  refine schemes_curves_lt_of_scheme_lem_28 Z X ?_ hfin
  rw [schemes_curves_eq_lem_3760 e]
  exact h

end SchemesCurvesNs936
