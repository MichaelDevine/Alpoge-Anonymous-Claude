module

public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs129

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {q q' aux_sym_9563 M : ℕ} [NeZero q] [NeZero q'] [NeZero aux_sym_9563] [NeZero M]

def zmodDef_199 (X₁ : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod aux_sym_9563) (X' : aux_sym_1797 → ZMod q') : aux_sym_1797 → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)

def zmodDef_150 (r : aux_sym_1797 → ZMod aux_sym_9563) (B'' : aux_sym_1797 → ZMod M) (X₁ : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod aux_sym_9563) : aux_sym_1797 → ZMod (aux_sym_9563 * M) :=
  fun o => (((r o).val + aux_sym_9563 * (B'' o).val : ℕ) : ZMod (aux_sym_9563 * M)) - ((X₁ o).val : ZMod (aux_sym_9563 * M)) -
    ((E o).val : ZMod (aux_sym_9563 * M))

def zmodDef_247 (r : aux_sym_1797 → ZMod aux_sym_9563) (B'' : aux_sym_1797 → ZMod M) (X' : aux_sym_1797 → ZMod q') : aux_sym_1797 → ZMod (aux_sym_9563 * M) :=
  fun o => (((r o).val + aux_sym_9563 * (aux_sym_76 B'' (aux_sym_1850 X') o).val : ℕ) : ZMod (aux_sym_9563 * M))

theorem aux_lt_lem_786 {a b : ℕ} (ha : a < aux_sym_9563) (hb : b < M) : a + aux_sym_9563 * b < aux_sym_9563 * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : aux_sym_9563 * (b + 1) ≤ aux_sym_9563 * M := Nat.mul_le_mul (le_refl aux_sym_9563) hb'
  rw [mul_add_one] at h1
  omega

def aux_sym_102 (t : ZMod aux_sym_9563 × ZMod M) : ZMod (aux_sym_9563 * M) := ((t.1.val + aux_sym_9563 * t.2.val : ℕ) : ZMod (aux_sym_9563 * M))

theorem eq_of_zmod_lem_242 (t : ZMod aux_sym_9563 × ZMod M) : (aux_sym_102 t).val = t.1.val + aux_sym_9563 * t.2.val := by
  unfold aux_sym_102
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (aux_lt_lem_786 (ZMod.val_lt _) (ZMod.val_lt _))

theorem aux_injective_lem_348 : Function.Injective (aux_sym_102 (aux_sym_9563 := aux_sym_9563) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [eq_of_zmod_lem_242, eq_of_zmod_lem_242] at h'
  have hm : (s.1.val + aux_sym_9563 * s.2.val) % aux_sym_9563 = (t.1.val + aux_sym_9563 * t.2.val) % aux_sym_9563 := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne aux_sym_9563)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def zmodDef_22 : ZMod aux_sym_9563 × ZMod M ≃ ZMod (aux_sym_9563 * M) :=
  Equiv.ofBijective aux_sym_102 ((Fintype.bijective_iff_injective_and_card _).2
    ⟨aux_injective_lem_348, by simp [ZMod.card]⟩)

theorem aux_lem_31689 (X₁ : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod aux_sym_9563) (X' : aux_sym_1797 → ZMod q')
    (hU : AuxNs2909 (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : aux_sym_1797 → ZMod aux_sym_9563) (B'' : aux_sym_1797 → ZMod M), AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := aux_lem_9289 (ZMod aux_sym_9563 × ZMod M) hU.1
  have h2 : AuxNs2909 (aux_sym_352 R (fun o => (X₁ o, E o, X' o))) := aux_sym_3104.2 ⟨hR, hU, hi⟩
  let e : (ZMod aux_sym_9563 × ZMod M) × (ZMod q × ZMod aux_sym_9563 × ZMod q') ≃
      ZMod aux_sym_9563 × ZMod M × ZMod q' × ZMod q × ZMod aux_sym_9563 :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, aux_sym_1069.aux_lem_17925 h2 e⟩

variable {r : aux_sym_1797 → ZMod aux_sym_9563} {B'' : aux_sym_1797 → ZMod M} {X₁ : aux_sym_1797 → ZMod q} {E : aux_sym_1797 → ZMod aux_sym_9563} {X' : aux_sym_1797 → ZMod q'}

theorem aux_lem_29960 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    AuxNs2909 (aux_sym_352 r B'') ∧ Indep (aux_sym_352 r B'') (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
  let e1 : ZMod aux_sym_9563 × ZMod M × ZMod q' × ZMod q × ZMod aux_sym_9563 ≃
      (ZMod aux_sym_9563 × ZMod M) × (ZMod q' × (ZMod q × ZMod aux_sym_9563)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : AuxNs2909 (aux_sym_352 (aux_sym_352 r B'') (aux_sym_352 X' (aux_sym_352 X₁ E))) := aux_sym_1069.aux_lem_17925 hU e1
  have hs := aux_sym_3104.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem aux_lem_29196 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    AuxNs2909 (aux_sym_352 r (aux_sym_76 B'' (aux_sym_1850 X'))) ∧ Indep (aux_sym_352 r (aux_sym_76 B'' (aux_sym_1850 X'))) (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
  obtain ⟨hu, hi⟩ := aux_lem_29960 hU
  exact Indep.aux_sym_4519 hu hi
    (fun z => (Equiv.refl (ZMod aux_sym_9563)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem aux_lem_15147 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    AuxNs2909 (zmodDef_247 r B'' X') ∧ Indep (zmodDef_247 r B'' X') (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
  obtain ⟨hu, hi⟩ := aux_lem_29196 hU
  have hf : auxDef_10189 (zmodDef_247 r B'' X') (aux_sym_352 r (aux_sym_76 B'' (aux_sym_1850 X'))) := by
    intro ω ω' h
    exact congrArg aux_sym_102 h
  exact ⟨aux_sym_1069.aux_lem_17925 hu zmodDef_22, hi.mono hf (aux_sym_1069.aux_lem_22342 _)⟩

theorem aux_lem_25321 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    AuxNs2909 (zmodDef_150 r B'' X₁ E) ∧ Indep (zmodDef_150 r B'' X₁ E) (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
  obtain ⟨hu, hi⟩ := aux_lem_29960 hU
  have hf : auxDef_10189 (fun o => aux_sym_102 (r o, B'' o)) (aux_sym_352 r B'') := fun ω ω' h => congrArg aux_sym_102 h
  have h_step_29740 : AuxNs2909 (fun o => aux_sym_102 (r o, B'' o)) := aux_sym_1069.aux_lem_17925 hu zmodDef_22
  have h_step_34015 : Indep (fun o => aux_sym_102 (r o, B'' o)) (aux_sym_352 X' (aux_sym_352 X₁ E)) :=
    hi.mono hf (aux_sym_1069.aux_lem_22342 _)
  exact Indep.aux_sym_4519 h_step_29740 h_step_34015 (fun z => (Equiv.subRight ((z.2.1.val : ZMod (aux_sym_9563 * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (aux_sym_9563 * M)))))

theorem aux_lem_30366 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : AuxNs2909 X₁ ∧ Indep X₁ (aux_sym_352 E X') := by
  let e2 : ZMod aux_sym_9563 × ZMod M × ZMod q' × ZMod q × ZMod aux_sym_9563 ≃
      (ZMod q × (ZMod aux_sym_9563 × ZMod q')) × (ZMod aux_sym_9563 × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : AuxNs2909 (aux_sym_352 (aux_sym_352 X₁ (aux_sym_352 E X')) (aux_sym_352 r B'')) := aux_sym_1069.aux_lem_17925 hU e2
  have hs := aux_sym_3104.1 (aux_sym_1069.aux_sym_9113 h)
  exact ⟨hs.1, hs.2.2⟩

theorem aux_lem_18460 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : AuxNs2909 B'' ∧ Indep B'' X' := by
  let aux_sym_7858 : ZMod aux_sym_9563 × ZMod M × ZMod q' × ZMod q × ZMod aux_sym_9563 ≃
      (ZMod M × ZMod q') × (ZMod aux_sym_9563 × (ZMod q × ZMod aux_sym_9563)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : AuxNs2909 (aux_sym_352 (aux_sym_352 B'' X') (aux_sym_352 r (aux_sym_352 X₁ E))) := aux_sym_1069.aux_lem_17925 hU aux_sym_7858
  have hs := aux_sym_3104.1 (aux_sym_1069.aux_sym_9113 h)
  exact ⟨hs.1, hs.2.2⟩

theorem aux_lem_19566 : auxDef_10189 (zmodDef_199 X₁ E X') (aux_sym_352 X' (aux_sym_352 X₁ E)) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [zmodDef_199, h1, h2, h3]

theorem aux_lem_30795 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : AuxNs2909 (zmodDef_199 X₁ E X') := by
  obtain ⟨hu, hi⟩ := aux_lem_30366 hU
  have hm : zmodDef_199 X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((aux_sym_9563 * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [zmodDef_199, add_assoc]
  rw [hm]
  exact (Indep.aux_sym_4519 hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((aux_sym_9563 * z.2.val : ℕ) : ZMod q)))).1

theorem aux_sym_8186 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    AuxNs2909 (fun o => (r o, B'' o, X' o, aux_sym_352 X₁ E o)) ∧
    AuxNs2909 (aux_sym_76 B'' (aux_sym_1850 X')) ∧ Indep (aux_sym_76 B'' (aux_sym_1850 X')) r ∧
    AuxNs2909 (zmodDef_247 r B'' X') ∧ Indep (zmodDef_247 r B'' X') (aux_sym_352 X₁ E) ∧
    AuxNs2909 (zmodDef_199 X₁ E X') ∧ Indep (zmodDef_199 X₁ E X') (zmodDef_150 r B'' X₁ E) ∧
    Indep (zmodDef_150 r B'' X₁ E) (aux_sym_352 X' (aux_sym_352 X₁ E)) ∧
    auxDef_10189 (aux_sym_352 r (aux_sym_352 B'' (aux_sym_352 X₁ E))) (aux_sym_352 (zmodDef_150 r B'' X₁ E) (aux_sym_352 X₁ E)) := by
  have hV := aux_lem_29196 hU
  have hVs := aux_sym_3104.1 hV.1
  have hW := aux_lem_15147 hU
  have hB := aux_lem_25321 hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 _ _), aux_lem_30795 hU,
    hB.2.symm.mono aux_lem_19566 (aux_sym_1069.aux_lem_22342 _), hB.2, ?_⟩
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [zmodDef_150] at h1
  rw [h2, h3] at h1
  have hd : aux_sym_102 (r ω, B'' ω) = aux_sym_102 (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := aux_injective_lem_348 hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem aux_eq_lem_5112 (o : aux_sym_1797) : aux_sym_1850 (zmodDef_247 r B'' X') o = ((r o).val : ℤ) + (aux_sym_9563 : ℤ) * aux_sym_1850 (aux_sym_76 B'' (aux_sym_1850 X')) o := by
  show ((aux_sym_102 (r o, aux_sym_76 B'' (aux_sym_1850 X') o)).val : ℤ) =
    ((r o).val : ℤ) + (aux_sym_9563 : ℤ) * ((aux_sym_76 B'' (aux_sym_1850 X') o).val : ℤ)
  rw [eq_of_zmod_lem_242]
  push_cast
  ring

theorem aux_le_lem_7701 (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    aux_sym_297 (fun o => aux_sym_1850 (zmodDef_247 r B'' X') o ≠ ((zmodDef_150 r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * aux_sym_1850 (zmodDef_199 X₁ E X') o) ≤
      2 * aux_sym_9563 * q' / q + q' / M + q / (aux_sym_9563 * M) := by
  obtain ⟨h_step_53770, hBX⟩ := aux_lem_18460 hU
  obtain ⟨h_step_45997, h_step_33693⟩ := aux_lem_30366 hU
  obtain ⟨h_step_29740, h_step_34015⟩ := aux_lem_15147 hU
  have p1 := aux_le_lem_4354 (X := B'') (V := aux_sym_1850 X') h_step_53770
    (hBX.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' h => by simp only [aux_sym_1850, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [aux_sym_1850, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : aux_sym_76 X₁ (fun ω => ((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)) = zmodDef_199 X₁ E X' := by
    funext ω
    simp only [aux_sym_76, zmodDef_199]
    push_cast
    ring
  have p2 := aux_le_lem_4354 (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)) h_step_45997
    (h_step_33693.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (aux_sym_9563 : ℝ) * q')
    (fun ω => by
      have h := aux_lt_lem_786 (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (aux_sym_9563 : ℝ) * (X' ω).val ≤ (aux_sym_9563 : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have aux_sym_838 := aux_le_lem_4354 (X := zmodDef_247 r B'' X') (V := fun ω => -aux_sym_1850 (zmodDef_199 X₁ E X') ω) h_step_29740
    (h_step_34015.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' h => by simp only [aux_sym_1850, aux_lem_19566 ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (zmodDef_199 X₁ E X' ω)).le
      simp only [aux_sym_1850, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have h_step_53994 : aux_sym_297 (fun ω => aux_sym_1850 (zmodDef_199 X₁ E X') ω ≠ aux_sym_1850 X₁ ω + (((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)) ∨
      aux_sym_1850 (aux_sym_76 (zmodDef_247 r B'' X') (fun ω => -aux_sym_1850 (zmodDef_199 X₁ E X') ω)) ω ≠
        aux_sym_1850 (zmodDef_247 r B'' X') ω + -aux_sym_1850 (zmodDef_199 X₁ E X') ω) ≤ (aux_sym_9563 : ℝ) * q' / q + q / ((aux_sym_9563 * M : ℕ) : ℝ) :=
    (AuxNs325.aux_le_lem_2945
      (B := fun ω => aux_sym_1850 (zmodDef_199 X₁ E X') ω ≠ aux_sym_1850 X₁ ω + (((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => aux_sym_1850 (aux_sym_76 (zmodDef_247 r B'' X') (fun ω => -aux_sym_1850 (zmodDef_199 X₁ E X') ω)) ω ≠
        aux_sym_1850 (zmodDef_247 r B'' X') ω + -aux_sym_1850 (zmodDef_199 X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 aux_sym_838)
  refine (AuxNs325.aux_le_lem_2945 (B := fun ω => aux_sym_1850 (aux_sym_76 B'' (aux_sym_1850 X')) ω ≠ aux_sym_1850 B'' ω + aux_sym_1850 X' ω)
    (C := fun ω => aux_sym_1850 (zmodDef_199 X₁ E X') ω ≠ aux_sym_1850 X₁ ω + (((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)) ∨
      aux_sym_1850 (aux_sym_76 (zmodDef_247 r B'' X') (fun ω => -aux_sym_1850 (zmodDef_199 X₁ E X') ω)) ω ≠
        aux_sym_1850 (zmodDef_247 r B'' X') ω + -aux_sym_1850 (zmodDef_199 X₁ E X') ω) ?_).trans ?_
  · intro ω n1 h_step_51309
    push_neg at n1 h_step_51309
    obtain ⟨aux_sym_6544, aux_sym_1186⟩ := h_step_51309
    have hV : (aux_sym_76 B'' (aux_sym_1850 X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((aux_sym_76 B'' (aux_sym_1850 X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (zmodDef_199 X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + aux_sym_9563 * (X' ω).val) := by
      have h : ((zmodDef_199 X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (aux_sym_9563 : ℤ) * ((X' ω).val : ℤ)) := aux_sym_6544
      exact_mod_cast h
    have key : aux_sym_76 (zmodDef_247 r B'' X') (fun ω => -aux_sym_1850 (zmodDef_199 X₁ E X') ω) ω = zmodDef_150 r B'' X₁ E ω := by
      show (((r ω).val + aux_sym_9563 * (aux_sym_76 B'' (aux_sym_1850 X') ω).val : ℕ) : ZMod (aux_sym_9563 * M)) +
          ((-(((zmodDef_199 X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (aux_sym_9563 * M)) = zmodDef_150 r B'' X₁ E ω
      rw [hV, hX]
      simp only [zmodDef_150]
      push_cast
      ring
    have h3 : ((zmodDef_150 r B'' X₁ E ω).val : ℤ) = aux_sym_1850 (zmodDef_247 r B'' X') ω + -aux_sym_1850 (zmodDef_199 X₁ E X') ω := by
      rw [← key]
      exact aux_sym_1186
    intro aux_sym_8036
    apply aux_sym_8036
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 h_step_53994).trans ?_
    have hnn : 0 ≤ (aux_sym_9563 : ℝ) * q' / q := by positivity
    have e2 : 2 * (aux_sym_9563 : ℝ) * q' / q = (aux_sym_9563 : ℝ) * q' / q + (aux_sym_9563 : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end aux_sym_10207.AuxNs204.MeasureZmodNs129
