module
public import Proofs.ZMod.RingHomZmodFinset2
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Measure.MeasureZmodDist63

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace AuxStruct11

def auxDef_2921 {q q' : σ → ℕ} (Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)) (X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)) :
    (β : σ ⊕ σ) → aux_sym_1797 → aux_sym_8728 D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem aux_lem_27210 {Γ Δ : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} (h : Setoid.ker A = Setoid.ker B) :
    auxDef_10189 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem aux_le_lem_7980 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem aux_le_lem_8433 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sum_le_lem_242 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem aux_eq_lem_8662 (b : Module.Basis D ℤ O) {n : ℕ} (x : aux_sym_8728 D n) (j : D) :
    b.repr (aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  unfold aux_sym_1850
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem aux_le_lem_1847 (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : aux_sym_8728 D n) :
    finsetDef_86 b (aux_sym_1850 b x) ≤ n := by
  unfold finsetDef_86
  refine Finset.sup_le fun j _ => ?_
  rw [aux_eq_lem_8662, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem finset_exists_lem_11 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)) (X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)) (I I' : Finset aux_sym_247),
      Disjoint I I' ∧ AuxNs2909 (aux_sym_352 Z X') ∧ auxDef_10189 Z (aux_sym_9859 I) ∧ auxDef_10189 (aux_sym_9859 I) Z ∧ auxDef_10189 X' (aux_sym_9859 I') ∧
        auxDef_10189 (aux_sym_9859 I') X' := by
  obtain ⟨Z, I, -, h_step_18853, h_step_5775⟩ := aux_lem_31689 ((α : σ) → aux_sym_8728 D (q α)) ∅
  obtain ⟨X', I', hd, h_step_45997, h_step_49382⟩ := aux_lem_31689 ((α : σ) → aux_sym_8728 D (q' α)) I
  have h_step_4370 : Setoid.ker Z = Setoid.ker (aux_sym_9859 I) := by rw [eq_of_finset_lem_348]; exact aux_sym_1069.iff_of_finset_lem_31.1 h_step_5775
  have kX : Setoid.ker X' = Setoid.ker (aux_sym_9859 I') := by rw [eq_of_finset_lem_348]; exact aux_sym_1069.iff_of_finset_lem_31.1 h_step_49382
  exact ⟨Z, X', I, I', hd, aux_sym_3104.2 ⟨h_step_18853, h_step_45997, of_finset_lem_76 (aux_sym_1069.aux_sym_10659 h_step_5775)
    (aux_sym_1069.aux_sym_10659 h_step_49382) hd⟩, aux_lem_27210 h_step_4370.symm, aux_lem_27210 h_step_4370,
    aux_lem_27210 kX.symm, aux_lem_27210 kX⟩

theorem aux_lem_21172 {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)}
    (h : AuxNs2909 (aux_sym_352 Z X')) : AuxNs2909 fun o β => auxDef_2921 Z X' β o := by
  convert aux_sym_1069.aux_lem_17925 h (Equiv.sumPiEquivProdPi fun β => aux_sym_8728 D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem aux_lem_21056 (b : Module.Basis D ℤ O) {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)}
    {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)} (h : AuxNs2909 (aux_sym_352 Z X')) :
    AuxNs2909 fun o α => auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α)) := by
  obtain ⟨aux_sym_5944, -, hI⟩ := aux_sym_3104.1 h
  convert (Indep.aux_sym_4519 aux_sym_5944 hI fun x : (α : σ) → aux_sym_8728 D (q' α) =>
    Equiv.addRight fun α => zmodDef_268 b (q α) (aux_sym_1850 b (x α))).1 using 1
  funext o α
  rfl

private def zmodDef_149 (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem zmod_le_of_ring_hom_lem (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)}
    (hU : AuxNs2909 (aux_sym_352 Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ aux_sym_2771 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (aux_sym_2771 α)) (_ : ∀ α, DecidableEq (aux_sym_2771 α)) (_ : ∀ α, Nonempty (aux_sym_2771 α))
      (dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)) (aux_sym_10547 : (α : σ) → ZMod m × aux_sym_2771 α → aux_sym_8728 D (q' α))
      (F F' : aux_sym_1797 → σ → ZMod m) (Q : aux_sym_1797 → (α : σ) → Θ α) (Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (aux_sym_10547 α)) ∧
        (∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (aux_sym_1850 b (aux_sym_10547 α (e, θ))) = e) ∧
        AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')) ∧
        (∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have aux_sym_5952 := aux_lem_21172 hU
  obtain ⟨I, hI⟩ := aux_sym_5952.1
  have hind : Indep (fun o β => auxDef_2921 Z X' β o) (fun _ : aux_sym_1797 => ()) :=
    of_finset_lem_76 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨h_step_21429, _, _, _, E, Q, dec, hinj, h_step_31253, h_step_4984, -, hb⟩ := zmod_le_of_ring_hom_lem_3 b ρ hρ (q := Sum.elim q q')
    (X := fun β => auxDef_2921 Z X' β) aux_sym_5952 (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => h_step_21429 (Sum.inl α), fun α => h_step_21429 (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => h_step_31253 _, fun α => h_step_31253 _, aux_sym_1069.aux_lem_17925 h_step_4984 (zmodDef_149 m h_step_21429),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem le_of_ring_hom_zmod_lem (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (n α)} (h_step_31253 : ∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (n α)} {F : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Θ α}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    aux_sym_297 (fun o => F o α ≠ ρ (aux_sym_1850 b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (aux_le_lem_7980 ?_).trans (aux_sym_5944 α)
  intro o ho he
  apply ho
  rw [he, h_step_31253]

section AuxNs998

variable {m : ℕ} [NeZero m] {Θ aux_sym_2771 : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (aux_sym_2771 α)] [∀ α, DecidableEq (aux_sym_2771 α)]

theorem of_ring_hom_zmod_lem (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)}
    {aux_sym_10547 : (α : σ) → ZMod m × aux_sym_2771 α → aux_sym_8728 D (q' α)} (h_step_31253 : ∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e)
    (h_step_45849 : ∀ α e θ, ρ (aux_sym_1850 b (aux_sym_10547 α (e, θ))) = e) {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)}
    {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)} {F F' : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Θ α}
    {Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α} (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    zmodDef_6 ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => aux_sym_1850 b (auxDef_2921 Z X' β o)) := by
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have hP : AuxNs2909 (aux_sym_352 F F') := aux_sym_3104.2 ⟨aux_sym_1069.aux_sym_9113 h_step_7463, aux_sym_1069.aux_sym_9113 h_step_18449,
    hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert aux_sym_1069.aux_lem_17925 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (le_of_ring_hom_zmod_lem b ρ h_step_31253 aux_sym_5944 α).trans (ht α)
    · exact (le_of_ring_hom_zmod_lem b ρ h_step_45849 hX α).trans (ht' α)

theorem le_of_ring_hom_zmod_lem_2 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)} (h_step_31253 : ∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} {F : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Θ α}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    aux_sym_297 (fun o => F o α ≠ ρ (aux_sym_1850 b (Z o α))) ≤ (m : ℝ) / q α :=
  le_of_ring_hom_zmod_lem b ρ h_step_31253 aux_sym_5944 α

theorem dist_log_le_of_zmod_lem_10 {K : Type} [Field K] (W : AuxStruct53 K) {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)}
    (h_step_18853 : AuxNs2909 Z) {dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : aux_sym_1797 → σ → ZMod m} {Q : aux_sym_1797 → (α : σ) → Θ α} (h_step_7463 : AuxNs2909 (aux_sym_352 F Q))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 F Q)) ≤
      2 * aux_sym_406 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → aux_sym_8728 D (q α)))) := by
  set G : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have aux_sym_5181 : Setoid.ker (aux_sym_352 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_step_39879 : aux_sym_9505 W (aux_sym_352 F Q) = aux_sym_9505 W G := by unfold aux_sym_9505; rw [aux_sym_5181]
  rw [h_step_39879]
  have h_step_22934 : Loc G := h_step_7463.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → aux_sym_8728 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_log_le_lem_18 W h_step_18853.1 h_step_22934 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (aux_le_lem_7980 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sum_le_lem_242 _).trans (Finset.sum_le_sum fun α _ => aux_sym_5944 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem card_le_of_ring_hom_zmod_lem (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → aux_sym_8728 D (q α)}
    {aux_sym_10547 : (α : σ) → ZMod m × aux_sym_2771 α → aux_sym_8728 D (q' α)} (h_step_31253 : ∀ α e θ, ρ (aux_sym_1850 b (dec α (e, θ))) = e)
    (h_step_45849 : ∀ α e θ, ρ (aux_sym_1850 b (aux_sym_10547 α (e, θ))) = e) {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)}
    {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q' α)} (h_step_24688 : AuxNs2909 (aux_sym_352 Z X')) {F F' : aux_sym_1797 → σ → ZMod m}
    {Q : aux_sym_1797 → (α : σ) → Θ α} {Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α} (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q')))
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (AuxNs2909 fun o α => F o α + F' o α) ∧
      ∀ α, aux_sym_297 (fun o => F o α + F' o α ≠ ρ (aux_sym_1850 b (auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have h_step_21675 : Indep F' F :=
    (hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.aux_sym_4519 (aux_sym_1069.aux_sym_9113 h_step_18449) h_step_21675 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨h_step_1054, -, h_step_2788⟩ := aux_sym_3104.1 h_step_24688
  have h_step_37252 : AuxNs2909 fun o => Z o α := ((aux_iff_lem_1763 (E := fun α o => Z o α)).1 h_step_1054).1 α
  have h_step_23585 : Indep (fun o => Z o α) (fun o => aux_sym_1850 b (X' o α)) :=
    h_step_2788.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := card_le_lem_85 b h_step_37252 h_step_23585 (B := q' α) fun o => aux_le_lem_1847 b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = aux_sym_10547 α (F' o α, Q' o α) →
      aux_sym_1850 b (auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α))) = aux_sym_1850 b (Z o α) + aux_sym_1850 b (X' o α) →
      F o α + F' o α = ρ (aux_sym_1850 b (auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, h_step_31253, h_step_45849]
  calc aux_sym_297 (fun o => F o α + F' o α ≠ ρ (aux_sym_1850 b (auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α)))))
      ≤ aux_sym_297 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ∨
          aux_sym_1850 b (auxDef_3892 b (Z o α) (aux_sym_1850 b (X' o α))) ≠ aux_sym_1850 b (Z o α) + aux_sym_1850 b (X' o α)) :=
        aux_le_lem_7980 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := aux_le_lem_8433 _ _
    _ ≤ _ := add_le_add (aux_le_lem_8433 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (aux_sym_5944 α) (hX α)) hw

end AuxNs998

theorem log_card_le_lem_13 {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} (aux_sym_5944 : AuxNs2909 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → aux_sym_8728 D (q α))) ≤ S ^ 2 := by
  have aux_sym_5417 : Real.log (Fintype.card ((α : σ) → aux_sym_8728 D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (aux_sym_8728 D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (aux_sym_8728 D (q α)) = q α ^ Fintype.card D by
              simp [aux_sym_8728, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨aux_sym_5944.H ▸ aux_sym_5417, aux_sym_5417⟩

end AuxStruct11
end aux_sym_9833.Field
