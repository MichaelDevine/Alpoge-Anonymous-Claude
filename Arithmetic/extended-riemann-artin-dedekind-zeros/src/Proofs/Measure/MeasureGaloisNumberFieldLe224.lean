module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureRingHomZmod2
public import Proofs.ZMod.RingHomZmodSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_card_le_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)} (hU : AuxNs2909 (aux_sym_352 Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ aux_sym_2771 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (aux_sym_2771 α)) (_ : ∀ α, DecidableEq (aux_sym_2771 α)) (_ : ∀ α, Nonempty (aux_sym_2771 α))
      (dec : (α : σ) → aux_sym_8728 D m × Θ α → aux_sym_8728 D (q α)) (aux_sym_10547 : (α : σ) → aux_sym_8728 D m × aux_sym_2771 α → aux_sym_8728 D (q' α))
      (F F' : aux_sym_1797 → σ → aux_sym_8728 D m) (Q : aux_sym_1797 → (α : σ) → Θ α) (Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (aux_sym_10547 α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((aux_sym_10547 α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')) ∧
        (∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let aux_sym_8633 : σ × D → ℕ := fun k => q k.1
  let h_step_9436 : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (aux_sym_8633 k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (h_step_9436 k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let aux_sym_1443 : aux_sym_1797 → (k : σ × D) → ZMod (aux_sym_8633 k) := fun o k => Z o k.1 k.2
  let aux_sym_10491 : aux_sym_1797 → (k : σ × D) → ZMod (h_step_9436 k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → aux_sym_8728 D (q α)) × ((α : σ) → aux_sym_8728 D (q' α))) ≃
      (((k : σ × D) → ZMod (aux_sym_8633 k)) × ((k : σ × D) → ZMod (h_step_9436 k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : AuxNs2909 (aux_sym_352 aux_sym_1443 aux_sym_10491) := by
    convert aux_sym_1069.aux_lem_17925 hU e using 1
  obtain ⟨aux_sym_1752, h_step_6955, aux_sym_6353, h_step_1999, h_step_7463, h_step_10056, h_step_35875⟩ :=
    AuxStruct11.zmod_le_lem_30 (σ := σ × D) (q := aux_sym_8633) (q' := h_step_9436) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let aux_sym_7769 : ∀ {N : ℕ}, aux_sym_8728 D m × (D → Fin (N / m)) → aux_sym_8728 D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have aux_sym_1515 : ∀ {N : ℕ} (p : aux_sym_8728 D m × (D → Fin (N / m))) (j : D),
      (aux_sym_7769 p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have h_step_23599 : ∀ {N : ℕ} (p : aux_sym_8728 D m × (D → Fin (N / m))) (j : D),
      (((aux_sym_7769 p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [aux_sym_1515]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (aux_sym_7769 (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← aux_sym_1515 p j, ← aux_sym_1515 p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have aux_sym_3024 : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have aux_sym_2075 : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [aux_sym_3024 j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (aux_sym_3024 j)) (funext fun j => Fin.ext (aux_sym_2075 j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → aux_sym_1797 → Prop), aux_sym_297 (fun o => ∃ j, A j o) ≤ ∑ j, aux_sym_297 (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show aux_sym_7730.real {o | ∃ j, A j o} ≤ ∑ j, aux_sym_7730.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have h_step_40667 : ∀ {N : ℕ} [NeZero N] (z : aux_sym_8728 D N) (p : aux_sym_8728 D m × (D → Fin (N / m))),
      z ≠ aux_sym_7769 p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p aux_sym_8036
    by_contra hc
    push Not at hc
    apply aux_sym_8036
    funext j
    have h1 : (z j).val = (aux_sym_7769 p j).val := by
      rw [aux_sym_1515]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (aux_sym_8633 k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (h_step_9436 k / m)))) ≃
      (((σ → aux_sym_8728 D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → aux_sym_8728 D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => aux_sym_7769, fun α => aux_sym_7769,
    fun o α j => aux_sym_1752 o (α, j), fun o α j => h_step_6955 o (α, j), fun o α j => aux_sym_6353 o (α, j),
    fun o α j => h_step_1999 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => h_step_23599 (e, θ) j,
    fun α e θ j => h_step_23599 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert aux_sym_1069.aux_lem_17925 h_step_7463 e2 using 1
  · refine (measureReal_mono fun o ho => h_step_40667 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_step_10056 (α, j)
  · refine (measureReal_mono fun o ho => h_step_40667 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_step_35875 (α, j)

theorem alg_hom_of_zmod_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {q : ℕ} (x : aux_sym_8728 w.D q)
    (e : aux_sym_8728 w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.aux_sym_3555 P n (τ' • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) x) =
      sumDef_37 (w.aux_decl_33 1) (fun τ'' => (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [sumDef_37, aux_sym_9833.Field.aux_sym_1850, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end aux_sym_10207.AuxNs214
