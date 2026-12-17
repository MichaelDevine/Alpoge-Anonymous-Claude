module

public import Proofs.ZMod.ZmodFinsetCard32
public import Proofs.Measure.MeasureZmodNnrealEq12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs1593
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem eq_of_zmod_lem_231 {h N : ℕ} [NeZero h] [NeZero N] {v v' : aux_sym_8728 D (h ^ 2)} {y y' : aux_sym_8728 D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := MeasureZmodNs130.eq_of_zmod_lem_20 (MeasureZmodNs130.aux_lt_lem_786 (ZMod.val_lt (v j)) (y j).val_lt)
      (MeasureZmodNs130.aux_lt_lem_786 (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := MeasureZmodNs130.aux_lem_33434 hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q aux_sym_2186 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem aux_lem_18519 (X : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α)) (Rx : aux_sym_1797 → ∀ α, Γ α)
    (U : aux_sym_1797 → ∀ α, aux_sym_8728 D (aux_sym_2186 α)) (V₀ : aux_sym_1797 → ∀ _ : ι, aux_sym_8728 D (h ^ 2)) (H : aux_sym_1797 → ∀ _ : ι, aux_sym_8728 D h)
    (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α))
    (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) Y₀))) :
    AuxNs2909 (fun ω α => (X ω α, zmodDef_67 (fun _ => h) n V₀ Y₀ ω α)) := by
  let aux_sym_5721 : ∀ α, aux_sym_8728 D (h ^ 2) → aux_sym_8728 D (n α) → aux_sym_8728 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, aux_sym_8728 D (q α)) × (∀ α, Γ α)) × (((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × ((∀ _ : ι, aux_sym_8728 D (h ^ 2)) ×
      ((∀ _ : ι, aux_sym_8728 D h) × (∀ α, aux_sym_8728 D (n α))))) × (∀ α, aux_sym_8728 D (n α))) →
      (∀ α, aux_sym_8728 D (q α) × aux_sym_8728 D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, aux_sym_8728 D (aux_sym_2186 α)) ×
        ((∀ _ : ι, aux_sym_8728 D h) × (∀ α, aux_sym_8728 D (n α))))) := fun p =>
    (fun α => (p.1.1 α, aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, aux_sym_4028, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_27179, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_step_269, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ aux_sym_4028 α = h_step_27179 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := eq_of_zmod_lem_231 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_step_51869 : aux_sym_4028 = h_step_27179 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_step_269 hl hx h_step_51869 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 aux_sym_6589 (Equiv.ofBijective f hf))

theorem aux_lem_10806 (b : Module.Basis D ℤ O) (π : O) (X : aux_sym_1797 → ∀ α, aux_sym_8728 D (q α)) (Rx : aux_sym_1797 → ∀ α, Γ α)
    (U : aux_sym_1797 → ∀ α, aux_sym_8728 D (aux_sym_2186 α)) (V₀ : aux_sym_1797 → ∀ _ : ι, aux_sym_8728 D (h ^ 2)) (H : aux_sym_1797 → ∀ _ : ι, aux_sym_8728 D h)
    (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 D (n α))
    (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) Y₀))) :
    AuxNs2909 (fun ω α => (auxDef_10241 b q aux_sym_2186 (fun _ => h) n (fun _ => π) X U (zmodDef_67 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - zmodDef_268 b (aux_sym_2186 α) (π * aux_sym_1850 b (zmodDef_67 (fun _ => h) n V₀ Y₀ ω α)),
      zmodDef_67 (fun _ => h) n V₀ Y₀ ω α)) := by
  let aux_sym_5721 : ∀ α, aux_sym_8728 D (h ^ 2) → aux_sym_8728 D (n α) → aux_sym_8728 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, aux_sym_8728 D (q α)) × (∀ α, Γ α)) × (((∀ α, aux_sym_8728 D (aux_sym_2186 α)) × ((∀ _ : ι, aux_sym_8728 D (h ^ 2)) ×
      ((∀ _ : ι, aux_sym_8728 D h) × (∀ α, aux_sym_8728 D (n α))))) × (∀ α, aux_sym_8728 D (n α))) →
      (∀ α, aux_sym_8728 D (q α) × aux_sym_8728 D (aux_sym_2186 α) × aux_sym_8728 D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, aux_sym_8728 D h) × (∀ α, aux_sym_8728 D (n α)))) := fun p =>
    (fun α => (p.1.1 α + zmodDef_268 b (q α) (π * aux_sym_1850 b (aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α))) -
        zmodDef_268 b (q α) (aux_sym_1850 b (p.2.1.1 α)),
      p.2.1.1 α - zmodDef_268 b (aux_sym_2186 α) (π * aux_sym_1850 b (aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α))),
      aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, aux_sym_4028, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_27179, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_step_269, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ aux_sym_4028 α = h_step_27179 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, aux_sym_1384, aux_sym_7699⟩ := e
        obtain ⟨e1, e2⟩ := eq_of_zmod_lem_231 aux_sym_7699
        rw [e1, e2] at eZ aux_sym_1384
        have aux_sym_538 := sub_left_inj.1 aux_sym_1384
        rw [aux_sym_538] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), aux_sym_538, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_step_51869 : aux_sym_4028 = h_step_27179 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_step_269 hl hx hu h_step_51869 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 aux_sym_6589 (Equiv.ofBijective f hf))

end aux_sym_9833.Field.AuxNs1593
