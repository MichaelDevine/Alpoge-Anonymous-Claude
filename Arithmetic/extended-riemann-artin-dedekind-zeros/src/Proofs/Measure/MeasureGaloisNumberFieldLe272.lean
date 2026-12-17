module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.ZMod.ZmodFinsetCardLe12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs153
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_le_lem_240 {κ : Type} [Fintype κ] (A : κ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem aux_eq_lem_9834 {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : aux_sym_8728 D n) (j : D) : b.repr (aux_sym_9833.Field.aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  unfold aux_sym_9833.Field.aux_sym_1850
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [AuxNs3964.aux_sym_81, zmodDef_268]
  rw [aux_eq_lem_9834]

private theorem aux_sym_6813 (E : AuxNs3964 L) (hE : E.AuxNs149 1) {m r a b : ℕ} (ha : E.AuxNs421 m r a) (hb : E.AuxNs421 m r b)
    (ha0 : 0 < a) (aux_sym_989 : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, hlo, -⟩, -⟩ := E.aux_sym_7415
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_step_10953 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_45884 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have h_step_11548 : 0 < E.sc.lo := by nlinarith
  have h_step_45916 : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_step_37521
  have h_step_25930 := E.aux_sym_10850
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold AuxNs3964.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have h_step_36643 : E.Z ≤ E.sc.T := by simpa using hZT
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    unfold AuxNs3964.Υ
    push_cast
    exact this
  have h_step_15745 : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_step_2954
  have hq : ∀ c : ℕ, E.AuxNs421 m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have h_step_39290 : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ h_step_39290 (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast aux_sym_989
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb aux_sym_989]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h_step_2231 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) h_step_45884 4
    have h_step_34208 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ h_step_45916.le
      rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
    have h_step_504 : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have aux_sym_2708 : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right h_step_504 (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have h_step_49435 : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have h_step_31128 : 0 < E.sc.τ := by
      have := E.sc.aux_sym_3445; exact this
    have aux_sym_5336 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left h_step_2231 h_step_31128.le
    have aux_sym_5555 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have aux_sym_3657 : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) h_step_49435
      have aux_sym_10106 := mul_le_mul h_step_34208 h5 (by positivity) (by positivity)
      simpa using aux_sym_10106
    linarith [hd, h_step_36643, aux_sym_2708]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem aux_le_lem_7909 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)), (∀ z, E.AuxNs421 m r (q z)) →
      (∀ z, E.AuxNs421 m r (q' z)) → E.auxDef_4480 X →
      ∃ X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q' z), E.auxDef_4480 X' ∧
        ∀ z, aux_sym_297 (fun o => E.aux_sym_81 r (X z) o ≠ E.aux_sym_81 r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => ZmodFinsetNs6.aux_sym_7249 (q z) (q' z) (E.P ^ r)
  obtain ⟨W, h_step_29740, h_step_34015⟩ := aux_lem_9289 ((z : ι) → aux_sym_8728 E.w.D (q' z)) hX.1
  have h_step_16059 : AuxNs2909 (aux_sym_352 W fun o z => X z o) := aux_sym_3104.2 ⟨h_step_29740, hX, h_step_34015⟩
  let G : ((z : ι) → aux_sym_8728 E.w.D (q' z)) × ((z : ι) → aux_sym_8728 E.w.D (q z)) ≃
      ((z : ι) → aux_sym_8728 E.w.D (q' z)) × ((z : ι) → aux_sym_8728 E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := aux_sym_1069.aux_lem_17925 h_step_16059 G
  let X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', aux_sym_1069.aux_sym_9113 (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → aux_sym_8728 E.w.D (q' z)) × ((z : ι) → aux_sym_8728 E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := aux_sym_1069.aux_lem_17925 h_step_16059 H
  have h2 := ((aux_iff_lem_1763 (E := fun z o => H (aux_sym_352 W (fun o z => X z o) o) z)).1 h1).1 z
  have h_step_40667 : ∀ j, AuxNs2909 (fun o => (X z o j, W o z j)) := fun j =>
    ((aux_iff_lem_1763 (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.aux_sym_81 r (X z) o ≠ E.aux_sym_81 r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [zmod_eq_lem_172, zmod_eq_lem_172, hc j]
  have hj : ∀ j, aux_sym_297 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : aux_sym_297 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        aux_sym_10343.aux_sym_297 (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      aux_sym_1069.aux_eq_lem_2616 (h_step_40667 j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold aux_sym_10343.aux_sym_297
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have aux_sym_2439 : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right aux_sym_2439]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := aux_sym_6813 E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc aux_sym_297 (fun o => E.aux_sym_81 r (X z) o ≠ E.aux_sym_81 r (X' z) o)
      ≤ aux_sym_297 (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, aux_sym_297 (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        sum_le_lem_240 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end aux_sym_10207.AuxNs3964.MeasureGaloisNs153

end
