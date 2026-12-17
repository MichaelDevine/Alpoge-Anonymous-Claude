module

public import Proofs.Polynomial.PolyFinsetCoeffLe6
public import Proofs.Topology.TendstoNhdsFilterLe21

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314
open Flat (aux_sym_9435)
variable (F : Flat) {a b : aux_sym_10314}

theorem aux_eq_lem_6618 {V : Type} [Fintype V] [DecidableEq V] (y : V → AuxNs119) : F.g y = aux_sym_9435 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [aux_eq_zero_lem_1873, AuxStruct18.g, F.aux_sym_10984 _ _ fun u => hV.elim u, zero_div]
  · exact F.aux_eq_lem_6618 y

theorem aux_eq_lem_15715 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.aux_sym_9299 F = a.aux_sym_6643 := by
  have hw : a.wt = 0 := funext hV.elim
  rw [aux_sym_9299, hw, AuxNs2581.aux_eq_lem_5975 _ ha]
  simp [auxDef_11793, F.aux_sym_10984 _ _ fun u => hV.elim u]

theorem aux_ne_zero_lem_26 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem aux_eq_lem_8492 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).aux_sym_9299 F = a.aux_sym_9299 F + b.aux_sym_9299 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (AuxNs2581.aux_le_lem_5154 (auxDef_11793 F.toAuxStruct18 (a.mul b).y) (T := aux_sym_6806 (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [aux_sym_6806, push, aux_sym_10314.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (aux_ne_zero_lem_26 ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [aux_sym_10314.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [aux_sym_10314.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (AuxNs2581.aux_le_lem_5154 (auxDef_11793 F.toAuxStruct18 (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [aux_sym_10314.mul, filter_eq'])
  have k := aux_lem_30558 F.toAuxStruct18 (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (sum_eq_lem_61 F.toAuxStruct18 Sum.inl ha (a.mul b).y a.wt)
    (sum_eq_lem_61 F.toAuxStruct18 Sum.inr hb (a.mul b).y b.wt))
  change _ = (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 a.T a.wt + (auxDef_11793 F.toAuxStruct18 b.y).auxDef_2674 b.T b.wt at this
  have h0 : (a.mul b).aux_sym_6643 = a.aux_sym_6643 + b.aux_sym_6643 := rfl
  rw [aux_sym_9299, aux_sym_9299, aux_sym_9299]
  linarith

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
  simp [aux_decl_350, Fintype.sum_sigma, sum_add_distrib]

theorem aux_ne_zero_lem_19 {M : Type} [Fintype M] {Y : M → aux_sym_10314} (h : ∀ m, (Y m).T ≠ 0) :
    (aux_decl_151 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem aux_lem_6025 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → aux_sym_10314) :
    (aux_decl_151 Y).AuxNs57 (aux_decl_151 fun m => Y (e m)) := by
  refine AuxNs57.aux_lem_31278 (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [sum_eq_lem_795, sum_eq_lem_795]
  exact (e.sum_comp fun m => (Y m).aux_decl_350 fun l => z ⟨m, l⟩).ge

private def optionDef {M : Type} [Fintype M] (Y : Option M → aux_sym_10314) :
    (aux_decl_151 Y).V → ((Y none).mul (aux_decl_151 fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def optionDef_21 {M : Type} [Fintype M] (Y : Option M → aux_sym_10314) :
    ∀ p, ((Y none).mul (aux_decl_151 fun m => Y (some m))).X (optionDef Y p) → (aux_decl_151 Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem eq_of_option_lem_25 {M : Type} [Fintype M] (Y : Option M → aux_sym_10314) (h : ∀ m, (Y m).T ≠ 0) :
    (aux_decl_151 Y).aux_sym_9299 F = ((Y none).mul (aux_decl_151 fun m => Y (some m))).aux_sym_9299 F := by
  refine le_antisymm (AuxNs57.aux_le_lem_319 F ?_ (aux_ne_zero_lem_19 h))
    (AuxNs57.aux_le_lem_319 F ?_ (aux_ne_zero_lem_26 (h none) (aux_ne_zero_lem_19 fun m => h (some m))))
  · refine AuxNs57.aux_lem_31278 (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (aux_decl_151 Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (aux_decl_151 fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [aux_eq_lem_16271, sum_eq_lem_795, Fintype.sum_option]
      exact add_le_add le_rfl (sum_eq_lem_795 (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine AuxNs57.aux_lem_31278 (optionDef Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (optionDef_21 Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => optionDef_21 Y ⟨o, l⟩ (z (optionDef Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [aux_eq_lem_16271, sum_eq_lem_795 Y, Fintype.sum_option]
      exact add_le_add le_rfl (sum_eq_lem_795 _ _).le

theorem sum_eq_lem_536 {M : Type} [Fintype M] (Y : M → aux_sym_10314) (h : ∀ m, (Y m).T ≠ 0) :
    (aux_decl_151 Y).aux_sym_9299 F = ∑ m, (Y m).aux_sym_9299 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → aux_sym_10314, (∀ m, (Y m).T ≠ 0) → (aux_decl_151 Y).aux_sym_9299 F = ∑ m, (Y m).aux_sym_9299 F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := AuxNs57.aux_le_lem_319 F (aux_lem_6025 e Y) (aux_ne_zero_lem_19 h)
    have h2 := AuxNs57.aux_le_lem_319 F (aux_lem_6025 e.symm fun m => Y (e m)) (aux_ne_zero_lem_19 fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [aux_eq_lem_15715 (a := aux_decl_151 Y) F ⟨fun p => p.1.elim⟩ (aux_ne_zero_lem_19 h)]
    simp
  · intro α _ ih Y h
    rw [eq_of_option_lem_25 F Y h, aux_eq_lem_8492 F (h none) (aux_ne_zero_lem_19 fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : aux_sym_10314) (n : ℕ) : aux_sym_10314 where
  V := a.V
  X v := Fin n → a.X v
  T := aux_sym_9569 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  aux_sym_6643 := n * a.aux_sym_6643

theorem aux_eq_lem_11083 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).aux_sym_9299 F = n * a.aux_sym_9299 F := by
  simp only [aux_sym_9299, pow, AuxNs2581.sum_eq_lem_345 _ ha]
  ring

theorem sum_eq_lem_452 (a : aux_sym_10314) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).aux_decl_350 z = ∑ i, a.aux_decl_350 fun v => z v i := by
  simp only [aux_decl_350, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def aux_sym_5829 (a : aux_sym_10314) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    aux_sym_10314 :=
  { pow a n with T := fun z => if aux_sym_4293 c (z u) = k then aux_sym_9569 n a.T z else 0 }

theorem aux_le_lem_9806 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (aux_sym_5829 a u c n k).T ≠ 0 → (aux_sym_5829 a u c n k).aux_sym_9299 F ≤ n * s) : a.aux_sym_9299 F ≤ s := by
  rw [aux_sym_9299, ← le_sub_iff_add_le]
  refine AuxNs2581.aux_le_lem_2066 _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := aux_eq_lem_15171 hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, aux_sym_4293 (fun x => x) (z v) = τ v) →
      aux_sym_4293 c (z u) = aux_sym_4293 c (z₀ u) :=
    fun z hz => aux_eq_lem_12646 c ((hz u).trans (hτ u).symm)
  generalize aux_sym_4293 c (z₀ u) = k at hk
  have key := AuxNs2581.le_of_sum_lem_20 (auxDef_11793 F.toAuxStruct18 a.y) (T := (aux_sym_5829 a u c n k).T) (n := 1)
    (wt := (aux_sym_5829 a u c n k).wt) (w := sumDef_80 a.wt τ) (fun _ x _ => x)
    (fun v x => aux_sym_4293 (fun x => x) x = τ v)
    (fun z hz => (aux_eq_lem_1556 _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (aux_sym_5829 a u c n k).T z).symm))
    (fun _ => aux_eq_zero_lem_478 _ _) (fun z hz => by rw [sum_eq_lem_371 a.wt hz]; simp) hP
  have hL : (aux_sym_5829 a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [aux_sym_5829, hk z₀ hτ, aux_eq_lem_1556 _ _ hτ] using hz₀⟩
  have h0 : (aux_sym_5829 a u c n k).aux_sym_9299 F = (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 (aux_sym_5829 a u c n k).T (aux_sym_5829 a u c n k).wt +
    n * a.aux_sym_6643 := rfl
  rw [Nat.cast_one, one_mul] at key
  change (auxDef_11793 F.toAuxStruct18 a.y).val (aux_decl_365 (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end aux_sym_4249.AuxNs65.AuxNs1794
