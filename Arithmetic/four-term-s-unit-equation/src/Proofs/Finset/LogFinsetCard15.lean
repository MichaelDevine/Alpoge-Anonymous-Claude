module

public import Proofs.Convex.ConvexDistLog

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs733

variable (F : Flat) {A B ι : Type}

open Classical in
theorem option_lem_4 [Fintype ι] (E : aux_sym_340 B) :
    (aux_sym_340.aux_sym_7739 fun _ : ι => E).Loc (E.aux_sym_5829 Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.aux_sym_5829 (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.aux_sym_5829 (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (aux_sym_340.aux_sym_7739 fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = aux_sym_340.aux_sym_240 (fun _ => E) i y := (aux_sym_340.aux_iff_lem_908 _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine aux_sym_340.Loc.aux_lem_191 (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (aux_mem_lem_2255 (aux_sym_340.aux_sym_7739 fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, aux_sym_340.sum_eq_lem_139]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_eq_lem_849 _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (aux_iff_lem_373.1 h).trans (hφ _ _)
    exact ((aux_sym_340.aux_eq_lem_4136 (a := fun _ => E) y).trans (aux_sym_340.aux_eq_lem_13000 E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem aux_lem_27522 {n : ℕ} (e : Fin (n + 1) → aux_sym_340 A) (i : Fin (n + 1)) :
    (aux_sym_340.aux_decl_151 e).aux_sym_7606 (((e i).mul (aux_sym_340.aux_decl_151 fun p => e (i.succAbove p))).aux_sym_254 (split i)) := by
  refine (aux_sym_340.Loc.aux_lem_25595 (e := aux_sym_340.aux_decl_151 e) (e' := ((e i).mul (aux_sym_340.aux_decl_151 fun p => e (i.succAbove p))).aux_sym_254 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (aux_mem_lem_1741 1)
    (fun ω z => ?_) fun _ z _ => ?_).aux_sym_4418 ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((aux_sym_340.aux_eq_lem_16271 (e i) (aux_sym_340.aux_decl_151 fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (aux_sym_340.sum_eq_lem_795 ..)).trans ((aux_sym_340.sum_eq_lem_795 e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : aux_sym_340 A) (n : ℕ) (l : ℝ)

open Classical in
abbrev aux_sym_139 (i : Fin (n + 1)) : aux_sym_340 (Fin (n + 1) → A) := aux_sym_340.aux_decl_151 fun p => if p = i then aux_sym_340.aux_decl_189 A else c

abbrev auxDef_12766 : aux_sym_340 (A × (Fin n → A)) := (aux_sym_340.aux_decl_189 A).mul (aux_sym_340.aux_decl_151 fun _ : Fin n => c)

theorem aux_lem_17896 (i : Fin (n + 1)) : (aux_sym_139 c n i).aux_sym_7606 ((auxDef_12766 c n).aux_sym_254 (split i)) := by
  classical
  have h := aux_lem_27522 (fun p => if p = i then aux_sym_340.aux_decl_189 A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem aux_ne_zero_lem_726 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (aux_sym_139 c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then aux_sym_340.aux_decl_189 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact aux_ne_zero_lem_1013.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : aux_sym_10314 :=
  aux_sym_5631 l (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 A) (aux_sym_139 c n) fun _ _ => 1

theorem aux_ne_zero_lem_67 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (aux_sym_352 l (aux_sym_340.aux_decl_189 _) (aux_sym_139 c n 0)).T ≠ 0 := aux_ne_zero_lem_56 l (aux_ne_zero_lem_726 c n hc 0)
  have h₂ := ((aux_lem_9262 (aux_sym_340.aux_lem_26373 fun _ : Fin (n + 1) => A).2 (aux_sym_340.aux_sym_7606.aux_sym_169 _)).trans
    (matrix_lem_73 (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 A) (aux_sym_139 c n) () 0)).aux_sym_356 h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((aux_lem_18814 _ _ _ _ z).symm.trans_ne hz)⟩

abbrev optionDef_105 : aux_sym_340 (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((auxDef_12766 c n).aux_sym_5829 Prod.snd Prod.fst fun o : Option (auxDef_12766 c n).L => o.elim 0 (auxDef_12766 c n).d).aux_sym_254
    fun ω => (ω.1, split ω.1 ω.2)

abbrev auxDef_7333 : aux_sym_10314 := aux_sym_307 l (aux_sym_340.aux_decl_189 _) (optionDef_105 c n) fun β α => aux_sym_4076 (β = α.2)

open Classical in
theorem aux_eq_lem_4547 [Fintype ι] [Fintype B] (t : aux_sym_340 B) (U : aux_sym_340 (ι × B)) :
    (aux_sym_307 l (aux_sym_340.aux_sym_7739 fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).aux_sym_7606
      (aux_sym_307 l t U fun β α => aux_sym_4076 (β = α.2)) := by
  rw [← eq_of_sum_lem_22 l (aux_sym_340.aux_sym_7739 fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => aux_sym_4076 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (aux_lem_33094 (aux_sym_340.aux_lem_2517 (fun _ : Unit => t) ()) (aux_sym_340.Loc.aux_sym_169 U) _).aux_sym_4418

theorem log_card_lem : (row c n l).aux_sym_7606
    ((auxDef_7333 c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (aux_sym_340.aux_sym_7739 fun i : Fin (n + 1) => (auxDef_12766 c n).aux_sym_254 (split i)).Loc (optionDef_105 c n) :=
    (option_lem_4 (auxDef_12766 c n)).aux_sym_254 fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (of_matrix_lem_235 (fun _ => (aux_sym_340.aux_lem_26373 fun _ : Fin (n + 1) => A).1) (aux_lem_17896 c n) _).trans
    (aux_sym_10314.aux_sym_7606.up ((aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 _) h _).aux_sym_4418.trans (aux_eq_lem_4547 l _ _)) _)

abbrev auxDef_3754 : aux_sym_10314 := (sym c (aux_sym_340.aux_decl_189 A) n l 0).aux_sym_5038 (M := Fin (n + 1)) (auxDef_7540 c (aux_sym_340.aux_decl_189 A) n l 0)
  (fun i => i) (auxDef_12766 c n).d

theorem aux_lem_30203 : (auxDef_7333 c n l).aux_sym_7606 (auxDef_3754 c n l) := by
  let ψ (z : ∀ v, (auxDef_7333 c n l).X v) : ∀ v, (sym c (aux_sym_340.aux_decl_189 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine aux_lem_31326 (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (auxDef_12766 c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (optionDef_105 c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, aux_sym_4076 (β = α.2) * aux_sym_4076 (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (aux_eq_lem_5396 ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_eq_lem_27, sum_eq_lem_849]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (aux_eq_zero_lem_1474 fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((aux_eq_lem_3408 _).trans (congrArg₂ (· * ·) (congrArg aux_sym_4076 (propext ?_)) (aux_lem_21318 _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((aux_eq_lem_432 ..).trans ((congrArg₂ (· + ·) (aux_eq_zero_lem_34 _) (aux_sym_340.aux_eq_lem_13000 ..)).trans ((zero_add _).trans
      ((aux_sym_340.aux_eq_lem_16271 ..).trans ((congrArg _ (aux_sym_340.sum_eq_lem_795 ..)).trans (Eq.symm ?_)))))).le
    exact (aux_sym_10314.aux_eq_lem_10015 ..).trans (sum_eq_lem_320 _)

variable {c} in
theorem log_card_le_lem_45 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.aux_sym_6549 ≤ R) :
    (row c n l).aux_sym_9299 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (aux_sym_340.aux_decl_189 A) n l 0).aux_sym_9299 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.aux_le_lem_8747.trans hR
  have h₁ := ((log_card_lem c n l).trans ((aux_lem_30203 c n l).up _)).aux_le_lem_319 F (aux_ne_zero_lem_67 c n l hc)
  have h₂ := log_card_le_of_dist_lem F (M := Fin (n + 1)) (sym c (aux_sym_340.aux_decl_189 A) n l 0) (aux_ne_zero_lem_642 n l 0 hc aux_ne_zero_lem_1013)
    (auxDef_7540 c (aux_sym_340.aux_decl_189 A) n l 0) (fun i => i) (auxDef_12766 c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_lem_305 v).trans hR)])
  rw [aux_sym_10314.aux_eq_lem_4006, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end aux_sym_4249.AuxNs65.AuxNs733
