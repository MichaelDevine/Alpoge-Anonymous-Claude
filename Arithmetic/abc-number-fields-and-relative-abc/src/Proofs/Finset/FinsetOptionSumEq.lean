module

public import Proofs.Polynomial.PolyFinsetOptionLe
public import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314
open Flat (aux_sym_9435)
variable (F : Flat) {a b : aux_sym_10314}

theorem aux_eq_lem_6618 {V : Type} [Fintype V] [DecidableEq V] (y : V → AuxNs119) : F.g y = aux_sym_9435 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => hV.elim u, zero_div, ← aux_eq_zero_lem_1873 (V := V) 0]
    exact congrArg aux_sym_9435 (Subsingleton.elim ..)
  · exact F.aux_eq_lem_6618 y

theorem aux_eq_lem_15715 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.aux_sym_9299 F = a.aux_sym_6643 := by
  rw [aux_sym_9299, show a.wt = 0 from Subsingleton.elim .., AuxNs2581.aux_eq_lem_5975 _ ha, aux_eq_lem_4486,
    F.aux_sym_10984 _ _ fun u => hV.elim u, zero_add]

theorem aux_ne_zero_lem_26 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem aux_eq_lem_8492 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).aux_sym_9299 F = a.aux_sym_9299 F + b.aux_sym_9299 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → AuxNs119 := Sum.elim a.y b.y
  have h1 := aux_lem_30558 F.toAuxStruct18 y (aux_ne_zero_lem_129 ha Sum.inl) (aux_ne_zero_lem_129 hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [sum_eq_lem_61 _ _ ha, sum_eq_lem_61 _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).h_step_24426
  have h2 : (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 a.T a.wt + (auxDef_11793 F.toAuxStruct18 b.y).auxDef_2674 b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (auxDef_11793 F.toAuxStruct18 y).aux_le_lem_5154 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (aux_ne_zero_lem_26 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (auxDef_11793 F.toAuxStruct18 y).aux_le_lem_5154 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (aux_ne_zero_lem_132 (aux_ne_zero_lem_129 ha _) (aux_ne_zero_lem_129 hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.aux_sym_6643 + b.aux_sym_6643) = _
  rw [h2, aux_sym_9299, aux_sym_9299]
  ring

open Classical in
@[reducible] def aux_decl_151 {M : Type} [Fintype M] (Y : M → aux_sym_10314) : aux_sym_10314 where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  aux_sym_6643 := ∑ m, (Y m).aux_sym_6643

theorem sum_eq_lem_795 {M : Type} [Fintype M] (Y : M → aux_sym_10314) (z : ∀ p, (aux_decl_151 Y).X p) :
    (aux_decl_151 Y).aux_decl_350 z = ∑ m, (Y m).aux_decl_350 fun l => z ⟨m, l⟩ := by
  have : (aux_decl_151 Y).aux_decl_350 z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).aux_sym_6643 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem aux_ne_zero_lem_19 {M : Type} [Fintype M] {Y : M → aux_sym_10314} (h : ∀ m, (Y m).T ≠ 0) : (aux_decl_151 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem aux_lem_6025 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → aux_sym_10314) :
    (aux_decl_151 Y).AuxNs57 (aux_decl_151 fun m => Y (e m)) :=
  AuxNs57.aux_lem_31278 (a := aux_decl_151 Y) (b := aux_decl_151 fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [sum_eq_lem_795, sum_eq_lem_795]
      exact (e.sum_comp fun m => (Y m).aux_decl_350 fun l => z ⟨m, l⟩).ge

theorem sum_eq_lem_193 {M : Type} [Fintype M] [IsEmpty M] (Y : M → aux_sym_10314) (h : ∀ m, (Y m).T ≠ 0) :
    (aux_decl_151 Y).aux_sym_9299 F = ∑ m, (Y m).aux_sym_9299 F := by
  rw [aux_eq_lem_15715 F (a := aux_decl_151 Y) ⟨fun p => isEmptyElim p.1⟩ (aux_ne_zero_lem_19 h)]
  simp

theorem eq_of_option_lem_25 {M : Type} [Fintype M] (Y : Option M → aux_sym_10314) (h : ∀ m, (Y m).T ≠ 0) :
    (aux_decl_151 Y).aux_sym_9299 F = ((Y none).mul (aux_decl_151 fun m => Y (some m))).aux_sym_9299 F := by
  refine le_antisymm (AuxNs57.aux_le_lem_319 F ?_ (aux_ne_zero_lem_19 h)) (AuxNs57.aux_le_lem_319 F ?_ (aux_ne_zero_lem_26 (h _) (aux_ne_zero_lem_19 fun _ => h _)))
  · refine AuxNs57.aux_lem_31278 (a := aux_decl_151 Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((sum_eq_lem_795 Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (aux_eq_lem_16271 ..).trans (congrArg _ (sum_eq_lem_795 ..))).le
  · refine AuxNs57.aux_lem_31278 (b := aux_decl_151 Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((sum_eq_lem_795 ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (aux_eq_lem_16271 ..).trans (congrArg _ (sum_eq_lem_795 ..))).ge

theorem sum_eq_lem_536 {M : Type} [Fintype M] (Y : M → aux_sym_10314) (h : ∀ m, (Y m).T ≠ 0) : (aux_decl_151 Y).aux_sym_9299 F = ∑ m, (Y m).aux_sym_9299 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → aux_sym_10314, (∀ m, (Y m).T ≠ 0) → (aux_decl_151 Y).aux_sym_9299 F = ∑ m, (Y m).aux_sym_9299 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (AuxNs57.aux_le_lem_319 F (aux_lem_6025 e Y) (aux_ne_zero_lem_19 h)) ?_
    have := AuxNs57.aux_le_lem_319 F (aux_lem_6025 e.symm fun m => Y (e m)) (aux_ne_zero_lem_19 fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact sum_eq_lem_193 F Y h
  · rw [eq_of_option_lem_25 F Y h, aux_eq_lem_8492 F (h _) (aux_ne_zero_lem_19 fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : aux_sym_10314) (n : ℕ) : aux_sym_10314 where
  V := a.V
  X v := Fin n → a.X v
  T := aux_sym_9569 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  aux_sym_6643 := n * a.aux_sym_6643

theorem aux_eq_lem_11083 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).aux_sym_9299 F = n * a.aux_sym_9299 F := by
  rw [aux_sym_9299, aux_sym_9299, mul_add, ← AuxNs2581.sum_eq_lem_345 _ ha]

theorem sum_eq_lem_452 (a : aux_sym_10314) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).aux_decl_350 z = ∑ i, a.aux_decl_350 fun v => z v i := by
  have : (pow a n).aux_decl_350 z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.aux_sym_6643 := rfl
  rw [this, sum_comm]
  simp [aux_decl_350, sum_add_distrib]

open Classical in
@[reducible] def aux_sym_5829 (a : aux_sym_10314) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : aux_sym_10314 :=
  { pow a n with T := fun z => if aux_sym_4293 c (z u) = k then aux_sym_9569 n a.T z else 0 }

theorem aux_le_lem_9806 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (aux_sym_5829 a u c n k).T ≠ 0 → (aux_sym_5829 a u c n k).aux_sym_9299 F ≤ n * s) : a.aux_sym_9299 F ≤ s := by
  classical
  rw [aux_sym_9299, ← le_sub_iff_add_le]
  refine AuxNs2581.aux_le_lem_2066 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, aux_sym_4293 (fun a => a) (z v) = τ v) :
      aux_decl_365 (fun _ a => a) a.T n τ z = (aux_sym_5829 a u c n (aux_sym_4293 c (z₀ u))).T z :=
    (aux_eq_lem_1556 _ _ hz).trans
      (ite_eq_left (aux_eq_lem_12646 c ((hz u).trans (aux_eq_lem_15171 hz₀ u).symm))).symm
  have h0 : (aux_sym_5829 a u c n (aux_sym_4293 c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (aux_eq_lem_15171 hz₀) ▸ hz₀⟩
  have h1 := (auxDef_11793 F.toAuxStruct18 a.y).le_of_sum_lem_20 (n := 1) (T := (aux_sym_5829 a u c n (aux_sym_4293 c (z₀ u))).T)
    (wt := (pow a n).wt) (w := sumDef_80 a.wt τ) (fun _ x _ => x) (fun v x => aux_sym_4293 (fun a => a) x = τ v)
    (fun z hz => by simp [aux_sym_9569, hT z hz]) (fun _ => aux_eq_zero_lem_478 _ _)
    (fun z hz => by simp [sum_eq_lem_371 a.wt hz]) hp
  have h2 : (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 (aux_sym_5829 a u c n (aux_sym_4293 c (z₀ u))).T (pow a n).wt + n * a.aux_sym_6643 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end aux_sym_4249.AuxNs65.AuxNs1794
