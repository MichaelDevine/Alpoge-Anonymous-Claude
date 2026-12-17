module
public import Proofs.IntermediateField.IntermediateFieldDerivationTraceEq2

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_24 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem aux_lem_22599 {x : F} (hx : auxDef_12956 k x) :
    have := aux_lem_20822 (k := k) hx
    ∃ e : Option k ≃ aux_sym_360 k k⟮x⟯, ∀ (c : k) (b : aux_sym_360 k k⟮x⟯),
      b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := aux_lem_20822 (k := k) hx
  obtain ⟨e, -, he⟩ := alg_hom_option_eq_lem_2 (aux_eq_lem_24 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← aux_eq_lem_1001, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem aux_lem_10432 {x : F} (hx : auxDef_12956 k x) :
    have := aux_lem_20822 (k := k) hx
    ∃ e : Option k ≃ aux_sym_360 k k⟮x⟯, ∀ (c : k) (b : aux_sym_360 k k⟮x⟯),
      (b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := aux_lem_20822 (k := k) hx
  obtain ⟨e, he⟩ := aux_lem_22599 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : auxDef_12956 k x)
include hx

theorem aux_lem_5598 :
    have := aux_lem_20822 (k := k) hx
    ∃! b : aux_sym_360 k k⟮x⟯, b.aux_sym_61 (AdjoinSimple.gen k x) < 0 ∧ b.aux_sym_61 (AdjoinSimple.gen k x) = -1 := by
  have := aux_lem_20822 (k := k) hx
  obtain ⟨e, he⟩ := aux_lem_10432 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem aux_lem_27435 (Q : aux_sym_360 k F) :
    have := aux_lem_20822 (k := k) hx
    haveI : Nonempty (aux_sym_360 k k⟮x⟯) := inferInstance
    ∀ b : aux_sym_360 k k⟮x⟯, b.aux_sym_61 (AdjoinSimple.gen k x) < 0 →
      ((intermediateFieldDef_25 x).aux_sym_81 Q = b ↔ Q.aux_sym_61 x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := aux_lem_10432 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (intermediateFieldDef_25 x).aux_eq_lem_12350 Q (AdjoinSimple.gen k x)
  have hp := (intermediateFieldDef_25 x).aux_sym_1729 Q
  change Q.aux_sym_61 x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem aux_lem_8958 (c : k) :
    have := aux_lem_20822 (k := k) hx
    ∃! b : aux_sym_360 k k⟮x⟯, 0 < b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := aux_lem_20822 (k := k) hx
  obtain ⟨e, he⟩ := aux_lem_10432 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem aux_lem_14199 (c : k) (Q : aux_sym_360 k F) :
    have := aux_lem_20822 (k := k) hx
    haveI : Nonempty (aux_sym_360 k k⟮x⟯) := inferInstance
    ∀ b : aux_sym_360 k k⟮x⟯, 0 < b.aux_sym_61 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((intermediateFieldDef_25 x).aux_sym_81 Q = b ↔ 0 < Q.aux_sym_61 (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := aux_lem_10432 hx
  have h := he c
  have hm := (intermediateFieldDef_25 x).aux_eq_lem_12350 Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (intermediateFieldDef_25 x).aux_sym_1729 Q
  have hφ : (intermediateFieldDef_25 x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end AuxNs4718
