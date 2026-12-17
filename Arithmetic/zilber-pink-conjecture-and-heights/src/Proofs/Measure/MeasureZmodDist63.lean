module
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureNnreal16
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasureZmodNnreal34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace AuxStruct11

def zmodDef_81 {q q' : σ → ℕ} (Z : aux_sym_1797 → (α : σ) → ZMod (q α)) (X' : aux_sym_1797 → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → aux_sym_1797 → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem aux_lem_2198 {Γ Δ : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (h : Setoid.ker A = Setoid.ker B) :
    auxDef_10189 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem aux_le_lem_3054 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sum_le_lem_240 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem zmod_eq_lem_11 {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem zmod_eq_lem_37 {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem lt_of_zmod_lem_6 {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem eq_of_zmod_lem_203 {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_zmod_lem_6 f k),
    Nat.mod_eq_of_lt (lt_of_zmod_lem_6 f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def auxDef_1021 (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem aux_lem_24768 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : aux_sym_1797 → (α : σ) → ZMod (q α)) (X' : aux_sym_1797 → (α : σ) → ZMod (q' α)) (I I' : Finset aux_sym_247),
      Disjoint I I' ∧ AuxNs2909 (aux_sym_352 Z X') ∧ auxDef_10189 Z (aux_sym_9859 I) ∧ auxDef_10189 (aux_sym_9859 I) Z ∧ auxDef_10189 X' (aux_sym_9859 I') ∧ auxDef_10189 (aux_sym_9859 I') X' := by
  obtain ⟨Z, I, -, h_step_18853, h_step_5775⟩ := aux_lem_31689 ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, h_step_45997, h_step_49382⟩ := aux_lem_31689 ((α : σ) → ZMod (q' α)) I
  have h_step_4370 : Setoid.ker Z = Setoid.ker (aux_sym_9859 I) := by rw [eq_of_finset_lem_348]; exact aux_sym_1069.iff_of_finset_lem_31.1 h_step_5775
  have kX : Setoid.ker X' = Setoid.ker (aux_sym_9859 I') := by rw [eq_of_finset_lem_348]; exact aux_sym_1069.iff_of_finset_lem_31.1 h_step_49382
  exact ⟨Z, X', I, I', hd, aux_sym_3104.2 ⟨h_step_18853, h_step_45997, of_finset_lem_76 (aux_sym_1069.aux_sym_10659 h_step_5775)
    (aux_sym_1069.aux_sym_10659 h_step_49382) hd⟩, aux_lem_2198 h_step_4370.symm, aux_lem_2198 h_step_4370, aux_lem_2198 kX.symm,
    aux_lem_2198 kX⟩

theorem of_zmod_lem_67 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {X' : aux_sym_1797 → (α : σ) → ZMod (q' α)} (h : AuxNs2909 (aux_sym_352 Z X')) :
    AuxNs2909 fun o β => zmodDef_81 Z X' β o := by
  convert aux_sym_1069.aux_lem_17925 h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem aux_lem_15142 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {X' : aux_sym_1797 → (α : σ) → ZMod (q' α)} (h : AuxNs2909 (aux_sym_352 Z X')) :
    AuxNs2909 fun o α => aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α) o := by
  obtain ⟨aux_sym_5944, -, hI⟩ := aux_sym_3104.1 h
  convert (Indep.aux_sym_4519 aux_sym_5944 hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem zmod_le_lem_30 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {X' : aux_sym_1797 → (α : σ) → ZMod (q' α)}
    (hU : AuxNs2909 (aux_sym_352 Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : aux_sym_1797 → σ → ZMod m) (Q : aux_sym_1797 → (α : σ) → Fin (q α / m)) (Q' : aux_sym_1797 → (α : σ) → Fin (q' α / m)),
      AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')) ∧
        (∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => X' o α) o ≠ aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have aux_sym_5952 := of_zmod_lem_67 hU
  obtain ⟨I, hI⟩ := aux_sym_5952.1
  have hind : Indep (fun o β => zmodDef_81 Z X' β o) (fun _ : aux_sym_1797 => ()) :=
    of_finset_lem_76 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, h_step_4984, -, hb⟩ := zmod_le_lem_13 (q := Sum.elim q q') (X := fun β => zmodDef_81 Z X' β) aux_sym_5952
    (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, aux_sym_1069.aux_lem_17925 h_step_4984 (auxDef_1021 q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem of_zmod_lem_136 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {X' : aux_sym_1797 → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Fin (q α / m)} {Q' : aux_sym_1797 → (α : σ) → Fin (q' α / m)}
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => X' o α) o ≠ aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    AuxNs1163 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => aux_sym_1850 (zmodDef_81 Z X' β)) := by
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have hP : AuxNs2909 (aux_sym_352 F F') := aux_sym_3104.2 ⟨aux_sym_1069.aux_sym_9113 h_step_7463, aux_sym_1069.aux_sym_9113 h_step_18449,
    hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert aux_sym_1069.aux_lem_17925 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (aux_le_lem_3747 ?_).trans ((aux_sym_5944 α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_eq_lem_11 he
    · refine (aux_le_lem_3747 ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact zmod_eq_lem_11 he

theorem zmod_le_lem_37 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : aux_sym_1797 → σ → ZMod m}
    {Q : aux_sym_1797 → (α : σ) → Fin (q α / m)}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    aux_sym_297 (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (aux_le_lem_3747 ?_).trans (aux_sym_5944 α)
  intro o ho he
  exact ho (zmod_eq_lem_11 he)

theorem dist_log_le_of_zmod_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} (h_step_18853 : AuxNs2909 Z)
    {m : ℕ} [NeZero m] {F : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Fin (q α / m)} (h_step_7463 : AuxNs2909 (aux_sym_352 F Q))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 F Q)) ≤
      2 * aux_sym_406 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : aux_sym_1797 → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have aux_sym_5181 : Setoid.ker (aux_sym_352 F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => eq_of_zmod_lem_203 (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have h_step_39879 : aux_sym_9505 W (aux_sym_352 F Q) = aux_sym_9505 W G := by unfold aux_sym_9505; rw [aux_sym_5181]
  rw [h_step_39879]
  have h_step_22934 : Loc G := h_step_7463.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : aux_sym_1797 → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_log_le_lem_18 W h_step_18853.1 h_step_22934 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (aux_le_lem_3747 (B := fun o => ∃ α, aux_sym_1850 (fun o => Z o α) o ≠
    aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((sum_le_lem_240 _).trans (Finset.sum_le_sum fun α _ => aux_sym_5944 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => zmod_eq_lem_37 (hc α))

theorem le_of_zmod_lem_43 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} {X' : aux_sym_1797 → (α : σ) → ZMod (q' α)} (h_step_24688 : AuxNs2909 (aux_sym_352 Z X'))
    {m : ℕ} [NeZero m] {F F' : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Fin (q α / m)}
    {Q' : aux_sym_1797 → (α : σ) → Fin (q' α / m)} (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => X' o α) o ≠ aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (AuxNs2909 fun o α => F o α + F' o α) ∧
      ∀ α, aux_sym_297 (fun o => F o α + F' o α ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have h_step_21675 : Indep F' F :=
    (hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.aux_sym_4519 (aux_sym_1069.aux_sym_9113 h_step_18449) h_step_21675 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_step_1054, -, h_step_2788⟩ := aux_sym_3104.1 h_step_24688
  have h_step_37252 : AuxNs2909 fun o => Z o α := ((aux_iff_lem_1763 (E := fun α o => Z o α)).1 h_step_1054).1 α
  have h_step_23585 : Indep (fun o => Z o α) (aux_sym_1850 fun o => X' o α) :=
    h_step_2788.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := aux_le_lem_4354 h_step_37252 h_step_23585 (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, aux_sym_1850 (fun o => Z o α) o = aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      aux_sym_1850 (fun o => X' o α) o = aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α)) o = aux_sym_1850 (fun o => Z o α) o + aux_sym_1850 (fun o => X' o α) o →
      F o α + F' o α = aux_sym_4713 m (aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [aux_sym_4713]
    rw [h3, h1, h2]
    simp only [aux_sym_1850]
    push_cast
    simp
  calc aux_sym_297 (fun o => F o α + F' o α ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α))) o)
      ≤ aux_sym_297 (fun o => (aux_sym_1850 (fun o => Z o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          aux_sym_1850 (fun o => X' o α) o ≠ aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α)) o ≠ aux_sym_1850 (fun o => Z o α) o + aux_sym_1850 (fun o => X' o α) o) :=
        aux_le_lem_3747 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := aux_le_lem_3054 _ _
    _ ≤ _ := add_le_add (aux_le_lem_3054 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (aux_sym_5944 α) (hX α)) hw

theorem aux_le_lem_6000 {Γ : Type} (A B C : aux_sym_1797 → Γ) :
    aux_sym_297 (fun o => A o ≠ C o) ≤ aux_sym_297 (fun o => A o ≠ B o) + aux_sym_297 (fun o => C o ≠ B o) := by
  refine le_trans (aux_le_lem_3747 (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (aux_le_lem_3054 _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem zmod_log_le_lem_3 {Z : aux_sym_1797 → (α : σ) → ZMod (q α)} (aux_sym_5944 : AuxNs2909 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have aux_sym_5417 : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨aux_sym_5944.H ▸ aux_sym_5417, aux_sym_5417⟩

end AuxStruct11
end aux_sym_9833
