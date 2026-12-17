module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureZmodNnreal34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs325 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def zmodDef_6 [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → aux_sym_1797 → ZMod m) (V : σ → aux_sym_1797 → O) : Prop :=
  AuxNs2909 (fun o α => E α o) ∧ ∀ α, aux_sym_297 (fun o => E α o ≠ f (V α o)) ≤ τ

namespace RingHomZmodNs2

theorem aux_lem_22673 {Γ Δ : Type} {Y : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    auxDef_10189 Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev aux_sym_1782 (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : aux_sym_8728 D n ≃ ZMod n × aux_sym_1782 D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def auxDef_7613 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def ringHomZmodSumDef (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : aux_sym_1782 D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def ringHomZmodDef (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × aux_sym_1782 D j₀ n)) : aux_sym_8728 D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - ringHomZmodSumDef b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem lt_of_zmod_lem_15 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem zmod_eq_of_ring_hom_lem [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × aux_sym_1782 D j₀ n)) :
    (ringHomZmodDef b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - ringHomZmodSumDef b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [ringHomZmodDef, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_zmod_lem_15 _ _)]

theorem eq_of_ring_hom_zmod_lem_7 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × aux_sym_1782 D j₀ n)) (j : {j // j ≠ j₀}) : ringHomZmodDef b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [ringHomZmodDef, split, j.2]

theorem injective_of_ring_hom_zmod_lem [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (ringHomZmodDef b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := eq_of_ring_hom_zmod_lem_7 b ρ j₀ u n (e, k, r) j
    have h2 := eq_of_ring_hom_zmod_lem_7 b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have aux_sym_6589 := congrArg (fun x : aux_sym_8728 D n => (x j₀).val) h
  simp only [zmod_eq_of_ring_hom_lem] at aux_sym_6589
  set a := (u⁻¹ * (e - ringHomZmodSumDef b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - ringHomZmodSumDef b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) aux_sym_6589
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) aux_sym_6589
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem eq_of_ring_hom_zmod_lem_12 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × aux_sym_1782 D j₀ n)) :
    ρ (aux_sym_1850 b (ringHomZmodDef b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((ringHomZmodDef b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [eq_of_ring_hom_zmod_lem_7]
  unfold aux_sym_1850
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, zmod_eq_of_ring_hom_lem, map_zsmul, hu, zsmul_eq_mul]
  change _ + ringHomZmodSumDef b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem zmod_eq_of_ring_hom_lem_2 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : aux_sym_8728 D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = ringHomZmodDef b ρ j₀ u n ((u : ZMod m) * a + ringHomZmodSumDef b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [ringHomZmodDef, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [ringHomZmodDef, Equiv.apply_symm_apply]
    rfl

def auxDef_363 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × aux_sym_1782 D j₀ n ≃ ZMod m × (Fin (n / m) × aux_sym_1782 D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + ringHomZmodSumDef b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - ringHomZmodSumDef b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end RingHomZmodNs2

open RingHomZmodNs2 in
theorem zmod_le_of_ring_hom_lem_3 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → aux_sym_8728 D (q α)}
    (hX : AuxNs2909 fun o α => X α o) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → aux_sym_1797 → ZMod m) (Q : (α : σ) → aux_sym_1797 → Θ α) (dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e) ∧
        AuxNs2909 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, aux_sym_297 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, aux_sym_1391⟩ := hρ
  set u := aux_sym_1391.unit
  have hu : ρ (b j₀) = (u : ZMod m) := aux_sym_1391.unit_spec.symm
  let φ := (auxDef_7613 fun α => (split j₀ (q α)).symm).symm
  let aux_sym_5868 : aux_sym_1797 → ((α : σ) → aux_sym_8728 D (q α)) := fun o α => X α o
  let h_step_48443 : aux_sym_1797 → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let aux_sym_9391 : aux_sym_1797 → ((α : σ) → aux_sym_1782 D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (aux_sym_5868 o) = (h_step_48443 o, aux_sym_9391 o) := fun o => rfl
  have h_step_16059 : AuxNs2909 (aux_sym_352 h_step_48443 aux_sym_9391) := aux_lem_17925 hX φ
  obtain ⟨h_step_9611, h_step_23503, h_step_31368⟩ := aux_sym_3104.1 h_step_16059
  have h_step_38743 : Indep (aux_sym_352 h_step_48443 aux_sym_9391) Z :=
    hXZ.mono (aux_lem_22673 (fun x => φ x) fun o => (hφ o).symm) (aux_lem_22342 Z)
  have h1 : Indep Z (aux_sym_352 aux_sym_9391 h_step_48443) :=
    (h_step_38743.mono (aux_lem_22673 (fun p => (p.2, p.1)) fun _ => rfl) (aux_lem_22342 Z)).symm
  have h_step_44890 : Indep h_step_48443 (aux_sym_352 Z aux_sym_9391) := (Indep.aux_lem_58 h1 h_step_31368.symm).1.symm
  have h_step_24193 : Loc (aux_sym_352 Z aux_sym_9391) := aux_sym_9630 aux_sym_5944 h_step_23503.1 Prod.mk
  obtain ⟨E', Q', h_step_4984, hind, hpr⟩ := zmod_le_lem_13 h_step_9611 h_step_24193 h_step_44890 hm
  let aux_sym_10952 : aux_sym_1797 → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : aux_sym_1797 → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => h_step_48443 o α), (fun α => E' α o), (fun α => Q' α o))
  have h_step_40250 : Indep aux_sym_10952 aux_sym_9391 :=
    hind.mono (aux_lem_22673 (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (aux_sym_2975 Z aux_sym_9391)
  have h_step_13371 : AuxNs2909 (aux_sym_352 aux_sym_10952 aux_sym_9391) := aux_sym_3104.2 ⟨h_step_4984, h_step_23503, h_step_40250⟩
  have hTR : Indep (aux_sym_352 T aux_sym_9391) Z := by
    have h2 : Indep T (aux_sym_352 aux_sym_9391 Z) :=
      hind.mono (aux_lem_22342 T) (aux_lem_22673 (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep aux_sym_9391 Z :=
      hXZ.mono (aux_lem_22673 (fun x α j => x α j.1) fun _ => rfl) (aux_lem_22342 Z)
    exact (Indep.aux_lem_58 h2 h3).1
  let ψ := auxDef_7613 fun α => auxDef_363 b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × aux_sym_1782 D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + ringHomZmodSumDef b ρ j₀ (aux_sym_9391 o α), fun α o => (Q' α o, aux_sym_9391 o α),
    fun α => ringHomZmodDef b ρ j₀ u (q α), fun α => injective_of_ring_hom_zmod_lem b ρ j₀ u (q α),
    fun α e θ => eq_of_ring_hom_zmod_lem_12 b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact aux_lem_17925 h_step_13371 ψ
  · refine hTR.mono (aux_lem_22673 (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + ringHomZmodSumDef b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (aux_lem_22342 Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (aux_sym_5868 o)).symm
  · refine le_trans (aux_le_lem_3747 fun o aux_sym_8036 => ?_) (hpr α)
    intro hB
    exact aux_sym_8036 (zmod_eq_of_ring_hom_lem_2 b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end aux_sym_9833.Field
