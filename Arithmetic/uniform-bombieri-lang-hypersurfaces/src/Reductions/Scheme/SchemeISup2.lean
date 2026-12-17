import Mathlib
import Reductions.Scheme.SchemeSheafList60

universe u v

open TopologicalSpace AlgebraicGeometry

namespace AuxNs6572

open Order in
private theorem i_sup_lem_2 {Z : Type*} [TopologicalSpace Z] :
    topologicalKrullDim Z =
      ⨆ p : LTSeries (IrreducibleCloseds Z), (p.length : WithBot ℕ∞) := rfl

private def auxDef_11778 {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) : IrreducibleCloseds X :=
  ⟨Subtype.val '' a.1, a.2.image _ continuous_subtype_val.continuousOn,
    hY.isClosedMap_subtype_val _ a.3⟩

private theorem aux_eq_lem_11754 {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((auxDef_11778 hY a : IrreducibleCloseds X) : Set X) = Subtype.val '' (a : Set ↥Y) := rfl

private theorem aux_subset_lem_49 {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((auxDef_11778 hY a : IrreducibleCloseds X) : Set X) ⊆ Y := by
  rw [aux_eq_lem_11754]
  rintro x ⟨y, -, rfl⟩
  exact y.2

private theorem aux_lem_32194 {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : StrictMono (auxDef_11778 hY) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, aux_eq_lem_11754, aux_eq_lem_11754]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : Subtype.val '' (a : Set ↥Y) = Subtype.val '' (b : Set ↥Y) := by
      rw [← aux_eq_lem_11754 hY a, ← aux_eq_lem_11754 hY b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h1))

private theorem aux_mem_lem_834 {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsIrreducible s) :
    ∃ C : Set X, C ∈ irreducibleComponents X ∧ IsIrreducible C ∧ IsClosed C ∧ s ⊆ C := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_preirreducible s hs.2
  have h_step_17306 : IsIrreducible t := ⟨hs.1.mono hst, ht⟩
  have htc : closure t = t := hmax (closure t) ht.closure subset_closure
  exact ⟨t, ⟨h_step_17306, fun u hu htu => le_of_eq (hmax u hu.2 htu)⟩, h_step_17306,
    closure_eq_iff_isClosed.mp htc, hst⟩

private theorem aux_nonempty_lem_32 {Z : Type u} [TopologicalSpace Z] (z : Z) :
    Nonempty (IrreducibleCloseds Z) :=
  ⟨⟨closure {z}, ⟨⟨z, subset_closure rfl⟩, isPreirreducible_singleton.closure⟩,
    isClosed_closure⟩⟩

open Order in
theorem aux_lt_lem_1014
    {X : Type u} [TopologicalSpace X] (Y : Set X) (hY : IsClosed Y) (aux_sym_8036 : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim X < ⊤) :
    topologicalKrullDim ↥Y < topologicalKrullDim X := by
  have key : ∀ p : LTSeries (IrreducibleCloseds ↥Y),
      (((p.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    intro p
    obtain ⟨q, h_step_26530, h_step_23145⟩ :
        ∃ q : LTSeries (IrreducibleCloseds X),
          q.length = p.length ∧ q.last = auxDef_11778 hY p.last :=
      ⟨p.map (auxDef_11778 hY) (aux_lem_32194 hY), rfl, rfl⟩
    obtain ⟨C, h_step_27299, h_step_40295, h_step_42087, hsub⟩ := aux_mem_lem_834 q.last.2
    have h_step_6494 : ((q.last : IrreducibleCloseds X) : Set X)
        ⊆ ((⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) : Set X) := hsub
    have hlt : q.last < (⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) := by
      refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp h_step_6494) ?_
      intro h
      refine hcomp C h_step_27299 ?_
      have hc : ((⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) : Set X) ⊆ Y := by
        rw [← h, h_step_23145]
        exact aux_subset_lem_49 hY p.last
      exact hc
    have hs1 : (q.snoc (⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) hlt).length = q.length + 1 := rfl
    have aux_sym_4074 : (q.snoc (⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) hlt).length = p.length + 1 := by
      omega
    have h1 : ((q.snoc (⟨C, h_step_40295, h_step_42087⟩ : IrreducibleCloseds X) hlt).length : WithBot ℕ∞)
        ≤ ⨆ r : LTSeries (IrreducibleCloseds X), (r.length : WithBot ℕ∞) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) _
    rw [aux_sym_4074] at h1
    rw [i_sup_lem_2, WithBot.coe_natCast]
    exact h1
  obtain ⟨aux_sym_3129, hy0⟩ := aux_sym_8036
  obtain ⟨a0⟩ := aux_nonempty_lem_32 (⟨aux_sym_3129, hy0⟩ : ↥Y)
  have hp0 : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    key ⟨0, fun _ => a0, fun i => i.elim0⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro hb
    rw [hb] at hp0
    exact WithBot.coe_ne_bot (le_bot_iff.mp hp0)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have h_step_8689 : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp h_step_8689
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
  have aux_sym_10106 : (((N - 1 : ℕ)) : ℕ∞) < ((N : ℕ) : ℕ∞) := by exact_mod_cast h5
  rw [i_sup_lem_2 (Z := ↥Y), hD]
  exact lt_of_le_of_lt hbound (WithBot.coe_lt_coe.mpr aux_sym_10106)

private def auxDef_4681 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) : IrreducibleCloseds Y :=
  ⟨e '' a.1, a.2.image e e.continuous.continuousOn, e.isClosedMap _ a.3⟩

private theorem aux_eq_lem_12011 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) :
    ((auxDef_4681 e a : IrreducibleCloseds Y) : Set Y) = e '' (a : Set X) := rfl

private theorem aux_lem_12268 {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : StrictMono (auxDef_4681 e) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, aux_eq_lem_12011, aux_eq_lem_12011]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : e '' (a : Set X) = e '' (b : Set X) := by
      rw [← aux_eq_lem_12011 e a, ← aux_eq_lem_12011 e b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr e.injective h1))

open Order in
private theorem aux_le_lem_1257 {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [i_sup_lem_2 (Z := X), i_sup_lem_2 (Z := Y)]
  refine iSup_le fun p => ?_
  have h := le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞))
    (p.map (auxDef_4681 e) (aux_lem_12268 e))
  exact h

theorem aux_eq_lem_15281 {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (aux_le_lem_1257 e) (aux_le_lem_1257 e.symm)

private theorem aux_lt_lem_333 {a b : WithBot ℕ∞} (h : a < b) (hb : b < ⊤) :
    auxDef_11939 a < auxDef_11939 b := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe n =>
    have hn : n ≠ ⊤ := by
      rintro rfl
      exact lt_irrefl _ hb
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [aux_eq_zero_lem_1136, aux_eq_lem_8081]
      omega
    | coe m =>
      have hmn : m < n := WithBot.coe_lt_coe.mp h
      have hm : m ≠ ⊤ := ne_top_of_lt hmn
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hm
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hn
      subst hM
      subst hN
      rw [aux_eq_lem_8081, aux_eq_lem_8081]
      have hMN : M < N := by exact_mod_cast hmn
      have e1 : ((M : ℕ∞)).toNat = M := by simp
      have e2 : ((N : ℕ∞)).toNat = N := by simp
      omega

theorem lt_of_scheme_lem_17 (Z X : Scheme.{u})
    (h : topologicalKrullDim ↥Z < topologicalKrullDim ↥X)
    (hfin : topologicalKrullDim ↥X < ⊤) :
    schemeDef_59 Z < schemeDef_59 X := aux_lt_lem_333 h hfin

theorem lt_of_scheme_lem_24 (X Z : Scheme.{u}) (Y : Set ↥X)
    (hY : IsClosed Y) (aux_sym_8036 : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents ↥X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim ↥X < ⊤)
    (e : ↥Z ≃ₜ ↥Y) :
    schemeDef_59 Z < schemeDef_59 X := by
  have h := aux_lt_lem_1014 Y hY aux_sym_8036 hcomp
    hfin
  refine lt_of_scheme_lem_17 Z X ?_ hfin
  rw [aux_eq_lem_15281 e]
  exact h

end AuxNs6572
