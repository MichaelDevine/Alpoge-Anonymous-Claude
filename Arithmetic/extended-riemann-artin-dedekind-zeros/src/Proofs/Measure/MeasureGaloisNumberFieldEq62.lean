module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem zmod_eq_lem_114 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold AuxNs3964.aux_sym_81 zmodDef_268
  change ((((E.w.aux_decl_33 1).repr (aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold aux_sym_9833.Field.aux_sym_1850
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem aux_le_lem_533 (E : AuxNs3964 L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_38957 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := E.aux_sym_7415.1.2.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_11548 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) h_step_38957
  have h_step_25930 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_29234 : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) h_step_25930
    linarith
  have aux_sym_10764 : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.fld_189
  have aux_sym_5417 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos h_step_5230 _) aux_sym_10764
    rw [Real.log_pow, Real.log_mul h_step_5230.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.aux_sym_8071 hsq
  have h_step_11329 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have h_step_35664 : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h_step_35664) (sub_nonneg.2 h_step_29234)]
  have h_step_52626 : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have h_step_41528 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have h_step_22641 : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem card_le_lem_277 (κ : ℕ) (E : AuxNs3964 L) (h : E.AuxNs149 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have h_step_37521 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_38957 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := E.aux_sym_7415.1.2.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_45884 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_step_38957
  have h_step_11548 : 1 ≤ E.sc.lo := by nlinarith
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    unfold AuxNs3964.Υ
    push_cast
    exact this
  have h_step_51132 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have aux_sym_7560 : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have h_step_42166 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.aux_sym_10850) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_step_10123 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have h_step_53543 : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have h_step_45916 : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_step_37521 (le_trans h_step_45884 h_step_51132) (by nlinarith) (by linarith [inv_pos.2 h_step_45916])
    rwa [← mul_assoc, inv_mul_cancel₀ h_step_45916.ne', one_mul] at this
  have h_step_20916 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h_step_20916 (by positivity)]
  have h_step_41695 : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [h_step_41695]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) h_step_10123.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem aux_lem_19124 {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, AuxNs234 (f i)) :
    AuxNs234 (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def zmodDef_200 (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem aux_lt_lem_1342 {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem zmod_lem_144 (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    AuxNs234 (fun p : ZMod q × (ZMod m × ZMod M) => (zmodDef_200 m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (zmodDef_200 m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := aux_lt_lem_1342 hy ha
            have aux_sym_1515 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [zmodDef_200, aux_sym_1515, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [zmodDef_200, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have aux_sym_6589 : v.val < m := ZMod.val_lt v
          have hlt := aux_lt_lem_1342 hx aux_sym_6589
          have aux_sym_1515 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have aux_sym_2075 : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt aux_sym_6589, add_zero]
          have aux_sym_3024 : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt aux_sym_6589]
          simp only [zmodDef_200, hx, ite_true] at hR
          simp only [hx, ite_true, aux_sym_1515, hlt, dite_true, aux_sym_2075]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (aux_lt_lem_1342 hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, aux_sym_3024]
        · simp only [zmodDef_200, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := aux_lt_lem_1342 hy ha
          have aux_sym_1515 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have aux_sym_2075 : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, aux_sym_1515, hlt, ite_true, aux_sym_2075]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem zmod_card_le_lem_3 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)) (hX : AuxNs2909 fun o i => X i o) :
    ∃ aux_sym_1849 : ι → aux_sym_1797 → aux_sym_8728 D N, AuxNs2909 (fun o i => aux_sym_1849 i o) ∧
      ∀ i, aux_sym_297 (fun o => ∃ j, (((aux_sym_1849 i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (ι → D → ZMod m × ZMod M) hX.1
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o i => X i o) V) := aux_sym_3104.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, aux_sym_8728 D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have aux_sym_8118 : AuxNs2909 (fun o => e (aux_sym_352 (fun o i => X i o) V o)) := aux_sym_1069.aux_lem_17925 h_step_16059 e
  have aux_sym_3777 := aux_sym_8118.comp (aux_lem_19124 (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (zmodDef_200 m (q i) p.1 p.2.1, p.2.2))
    (fun i => zmod_lem_144 m (q i) M))
  let aux_sym_4538 : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have h_step_832 := aux_sym_1069.aux_lem_17925 aux_sym_3777 aux_sym_4538
  obtain ⟨hR, h_step_11635⟩ := aux_sym_10207.AuxNs205.aux_decl_914 (D := ι × D) (k := m) (M := M)
    (fun o k => zmodDef_200 m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) h_step_832
  refine ⟨fun i o j => (((zmodDef_200 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), aux_sym_1069.aux_lem_17925 hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have h_step_42409 : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : aux_sym_297 (fun o => ∃ j, (((((zmodDef_200 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      aux_sym_297 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [h_step_11635 o (i, j)]
    simp only [zmodDef_200, hlt, ite_true]
  have hunion : aux_sym_297 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, aux_sym_297 (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold aux_sym_4249.aux_sym_1256.aux_sym_297
    have h_step_10179 : {ω : aux_sym_1797 | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : aux_sym_1797 | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [h_step_10179]
    exact measureReal_iUnion_fintype_le _
  have h_step_33693 : AuxNs2909 (X i) := (aux_iff_lem_1763.1 hX).1 i
  have aux_sym_3753 : ∀ j : D, aux_sym_297 (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have h_step_22776 := h_step_33693.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : aux_sym_297 (fun o => m * (q i / m) ≤ (X i o j).val) =
        aux_sym_10343.aux_sym_297 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      aux_sym_1069.aux_eq_lem_2616 h_step_22776 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold aux_sym_10343.aux_sym_297
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => aux_sym_3753 j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem aux_lem_31689 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.auxDef_4480 X →
      E.auxDef_4480 W →
      ∃ (aux_sym_1849 : ι → aux_sym_1797 → aux_sym_8728 E.w.D (auxDef_13921 E 2)) (D : ι → aux_sym_1797 → aux_sym_8728 E.w.D (auxDef_13921 E 3))
        (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
        E.auxDef_4480 aux_sym_1849 ∧ (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (aux_sym_1849 i) ω ≠ E.aux_sym_81 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.auxDef_4480 D ∧ AuxNs2909 (fun ω => ((fun i => aux_sym_1849 i ω), (fun i => D i ω))) ∧
        AuxNs2909 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        AuxNs2909 (fun ω => ((fun i => aux_sym_1849 i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        aux_sym_4249.aux_sym_1256.Indep (fun ω => ((fun i => aux_sym_1849 i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have h_step_50477 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ auxDef_13921 E 2 := pow_dvd_pow _ (aux_le_lem_533 E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_step_15745 : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨aux_sym_1849, h_step_22194, h_step_30175⟩ := zmod_card_le_lem_3 (E.P ^ r) (auxDef_13921 E 2) hdvd q X hX
  obtain ⟨aux_sym_8671, hI1⟩ := h_step_22194.1
  obtain ⟨aux_sym_10340, hI2⟩ := hW.1
  have h_step_16059 : DependsOn (fun ω => ((fun i => aux_sym_1849 i ω), (fun i => W i ω))) ((aux_sym_8671 ∪ aux_sym_10340 : Finset aux_sym_247) : Set aux_sym_247) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have h_step_37235 : DependsOn (fun ω i => aux_sym_1849 i ω) ((aux_sym_8671 ∪ aux_sym_10340 : Finset aux_sym_247) : Set aux_sym_247) :=
    fun x y h => congrArg Prod.fst (h_step_16059 h)
  obtain ⟨aux_sym_3495, J, hIJ, h_step_44809, h_step_47476⟩ :=
    aux_sym_4249.aux_sym_1256.aux_lem_31689 ((ι → aux_sym_8728 E.w.D (auxDef_13921 E 3)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) (aux_sym_8671 ∪ aux_sym_10340)
  have h_step_7619 : DependsOn aux_sym_3495 (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_47476
  have h_step_16601 : DependsOn (fun ω i => (aux_sym_3495 ω).1 i) (J : Set aux_sym_247) := fun x y h => congrArg Prod.fst (h_step_7619 h)
  have h_step_1984 : AuxNs2909 (aux_sym_352 (fun ω i => (aux_sym_3495 ω).1 i) (fun ω i => (aux_sym_3495 ω).2 i)) := h_step_44809
  have h_step_32482 : AuxNs2909 (fun ω i => (aux_sym_3495 ω).1 i) := (aux_sym_3104.1 h_step_1984).1
  refine ⟨aux_sym_1849, fun i ω => (aux_sym_3495 ω).1 i, fun i ω => (aux_sym_3495 ω).2 i, h_step_22194, fun i => ?_, h_step_32482,
    aux_sym_3104.2 ⟨h_step_22194, h_step_32482, of_finset_lem_76 h_step_37235 h_step_16601 hIJ⟩, h_step_1984,
    aux_sym_3104.2 ⟨h_step_22194, h_step_1984, of_finset_lem_76 h_step_37235 h_step_7619 hIJ⟩, of_finset_lem_76 h_step_16059 h_step_16601 hIJ⟩
  have hsub : aux_sym_297 (fun ω => E.aux_sym_81 r (aux_sym_1849 i) ω ≠ E.aux_sym_81 r (X i) ω) ≤
      aux_sym_297 (fun o => ∃ j, (((aux_sym_1849 i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [zmod_eq_lem_114, zmod_eq_lem_114]; exact hn j)
  have h_step_42409 : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have h_step_27044 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have h_step_20916 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_step_15745
  have aux_sym_2075 : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ h_step_27044 h_step_20916]
    push_cast
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_step_42409 aux_sym_6653]
  calc _ ≤ _ := hsub
    _ ≤ _ := h_step_30175 i
    _ ≤ _ := aux_sym_2075
    _ ≤ _ := card_le_lem_277 κ E hE

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
