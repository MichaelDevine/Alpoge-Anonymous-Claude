module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterLog10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_lem_5835 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, AuxNs234 (f α)) :
    AuxNs234 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {a : ∀ α, Γ α // (fun α => f α (a α)) = c} ≃ ∀ α, {b : Γ α // f α b = c α} :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun α b => f α b = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

theorem zmod_lem_10 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) :
    AuxNs234 (fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) := by
  intro c
  have h_step_54887 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · exact absurd (by rw [hq, h, zero_mul]) (NeZero.ne q)
    · exact h
  have h_step_8070 : c.val < v := ZMod.val_lt c
  have hlt : ∀ k < Ω, c.val * Ω + k < q := fun k hk => by
    rw [hq]; nlinarith
  have e : {a : ZMod q // (((a.val / Ω : ℕ)) : ZMod v) = c} ≃ Fin Ω :=
    { toFun := fun a => ⟨a.1.val % Ω, Nat.mod_lt _ h_step_54887⟩
      invFun := fun k => ⟨((c.val * Ω + k.val : ℕ) : ZMod q), by
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_div_right _ _ h_step_54887,
          Nat.div_eq_of_lt k.2, zero_add, ZMod.natCast_zmod_val]⟩
      left_inv := fun a => by
        obtain ⟨a, ha⟩ := a
        apply Subtype.ext
        have hav : a.val / Ω < v := by
          rw [Nat.div_lt_iff_lt_mul h_step_54887, mul_comm, ← hq]; exact ZMod.val_lt a
        have hc : c.val = a.val / Ω := by
          rw [← ha, ZMod.val_natCast_of_lt hav]
        show ((c.val * Ω + a.val % Ω : ℕ) : ZMod q) = a
        rw [hc, Nat.div_add_mod', ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        show (((c.val * Ω + k.val : ℕ) : ZMod q)).val % Ω = k.val
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt k.2] }
  rw [Nat.card_congr e, Nat.card_fin, ZMod.card, ZMod.card, hq]

theorem aux_lem_30452 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    (f : ∀ α, Γ α → Δ α) : AuxNs2970 fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.aux_lem_24768
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  have h1 : AuxNs2970 fun α => aux_decl_574 g (f α ∘ Z α) := by
    refine of_finset_lem_367 (I := I) (fun α => ?_) hd
    intro x y hxy
    exact congrArg (f α) (hI α hxy)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have aux_sym_398 : Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α :=
    (Loc.aux_decl_151 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, aux_decl_574 g (f α ∘ Z α) ω = c α) = aux_decl_574 g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    aux_eq_lem_7317 g aux_sym_398] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => aux_decl_574 g (f α ∘ Z α) ω = c α) = aux_decl_574 g (fun ω => (f α ∘ Z α) ω = c α) from rfl]
  exact aux_eq_lem_7317 g (show Loc fun ω => (f α ∘ Z α) ω = c α from (hloc α).comp (fun y => y = c α))

end aux_sym_9833
