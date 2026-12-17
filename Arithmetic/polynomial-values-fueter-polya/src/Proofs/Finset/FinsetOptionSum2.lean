module

public import Proofs.Matrix.MatrixExpLog3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
open aux_sym_340
variable {A B ι : Type} [Fintype ι] {c : ι → aux_sym_340 A} {e : aux_sym_340 (ι × A)}

theorem of_sum_lem_47 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aux_sym_4076 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.aux_decl_350 (n i y) ≤ (c i).aux_decl_350 y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (aux_sym_3452 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, aux_sym_3452 l i = aux_sym_3452 l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = aux_sym_3452 l i) :
    e.Loc (aux_sym_7739 c) := by
  refine Loc.of_sum_lem_37 n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = aux_sym_3452 l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (aux_sym_3452 l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (aux_sym_8029 y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => aux_lem_28492 y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v aux_sym_6589
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((aux_sym_8029 y l).symm.trans aux_sym_6589)
        exact hr j y l
      · cases (aux_lem_28492 y hj l).symm.trans aux_sym_6589
    · intro h
      exact hn i y l fun l' hl => by cases (aux_sym_8029 y l').symm.trans (h ⟨i, l'⟩ hl)

theorem of_sum_lem_32 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aux_sym_4076 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).aux_decl_350 y ≤ e.aux_decl_350 (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (aux_sym_7739 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (aux_sym_7739 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = aux_sym_240 c i y) : (aux_sym_7739 c).Loc e := by
  refine Loc.aux_lem_191 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (aux_mem_lem_2255 (aux_sym_7739 c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, sum_eq_lem_139]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (aux_iff_lem_373.1 h).trans (hn _ _)
    exact (aux_eq_lem_4136 y).trans_le (hw _ y)

theorem of_option_sum_lem_2 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aux_sym_4076 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).aux_decl_350 y ≤ e.aux_decl_350 (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (aux_sym_7739 c).Loc (e.aux_sym_5829 id Prod.fst e.d) := by
  classical
  refine of_sum_lem_32 (e := e.aux_sym_5829 id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (aux_eq_lem_13000 e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (aux_iff_lem_908 _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem aux_lem_28056 (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.aux_sym_5829 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.aux_lem_25595 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => aux_sym_4076 (x (.inr ()) = idx fun l => x (.inl l)))
    (AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (aux_eq_lem_13000 e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (aux_sym_4076 · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → aux_sym_340 A) (a' : ι' → aux_sym_340 B)

def auxDef_1009 : aux_sym_340 ((ι × ι') × A × B) :=
  ((aux_sym_7739 a).mul (aux_sym_7739 a')).aux_sym_254 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def auxDef_13469 (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (auxDef_1009 a a').X l :=
  Sum.rec (aux_sym_240 a p.1 fun l => y (.inl l)) (aux_sym_240 a' p.2 fun l => y (.inr l))

private def auxDef_6682 : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (auxDef_1009 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem sum_eq_lem_334 (ω x) : (auxDef_1009 a a').T ω x =
    ∑ y, aux_sym_4076 (x = auxDef_13469 a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (sum_eq_lem_139 ..) (sum_eq_lem_139 ..)).trans
    ((sum_eq_lem_922 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((aux_eq_lem_3210 ..).symm.trans (congrArg aux_sym_4076 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem aux_eq_lem_16267 (p y) : (auxDef_1009 a a').aux_decl_350 (auxDef_13469 a a' p y) = ((a p.1).mul (a' p.2)).aux_decl_350 y :=
  (aux_eq_lem_16271 (aux_sym_7739 a) (aux_sym_7739 a') _).trans ((congrArg₂ (· + ·) (aux_eq_lem_4136 _) (aux_eq_lem_4136 _)).trans (aux_eq_lem_16271 ..).symm)

private theorem aux_eq_lem_9240 (q) : (auxDef_1009 a a').d (auxDef_6682 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem aux_lem_14699 : (auxDef_1009 a a').Loc (aux_sym_7739 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine of_sum_lem_47 (auxDef_13469 a a') (sum_eq_lem_334 a a') (fun p y => (aux_eq_lem_16267 a a' p y).le) (auxDef_6682 a a')
    (aux_eq_lem_9240 a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [aux_sym_8029 _ l, aux_sym_8029 _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact aux_lem_28492 _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact aux_lem_28492 _ (by rintro rfl; exact h (.inr l) rfl) l

theorem aux_lem_5952 : (aux_sym_7739 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((auxDef_1009 a a').aux_sym_5829 id Prod.fst (auxDef_1009 a a').d) := by
  refine of_option_sum_lem_2 (auxDef_13469 a a') (sum_eq_lem_334 a a') (fun p y => (aux_eq_lem_16267 a a' p y).ge) (auxDef_6682 a a')
    (aux_eq_lem_9240 a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [aux_sym_8029 _ l, aux_sym_8029 _ l]

theorem aux_lem_24462 : ((auxDef_1009 a a').aux_sym_5829 id Prod.fst fun _ : Unit => 0).Loc (auxDef_1009 a a') :=
  aux_lem_28056 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (aux_eq_zero_lem_1158 hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (aux_eq_zero_lem_1158 hx))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → aux_sym_340 A)

def auxDef_6375 (P : Type) [Fintype P] : aux_sym_340 ((P → ι) × (P → A)) :=
  (aux_sym_340.aux_decl_151 fun _ : P => aux_sym_7739 a).aux_sym_254 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def auxDef_4934 (f : P → ι) (y : ∀ l, (aux_sym_340.aux_decl_151 fun p => a (f p)).X l) : ∀ l, (auxDef_6375 a P).X l :=
  fun l => aux_sym_240 a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem sum_eq_lem_353 (ω : (P → ι) × (P → A)) (x) : (auxDef_6375 a P).T ω x =
    ∑ y, aux_sym_4076 (x = auxDef_4934 a ω.1 y) * (aux_sym_340.aux_decl_151 fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => sum_eq_lem_139 a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((prod_eq_lem_11 _).symm.trans (congrArg aux_sym_4076 ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem aux_eq_lem_12589 (f : P → ι) (y) : (auxDef_6375 a P).aux_decl_350 (auxDef_4934 a f y) = (aux_sym_340.aux_decl_151 fun p => a (f p)).aux_decl_350 y :=
  (sum_eq_lem_795 (fun _ : P => aux_sym_7739 a) (auxDef_4934 a f y)).trans
    ((sum_congr rfl fun p _ => aux_eq_lem_4136 fun l' => y ⟨p, l'⟩).trans (sum_eq_lem_795 (fun p => a (f p)) y).symm)

theorem aux_lem_29685 : (auxDef_6375 a P).Loc (aux_sym_7739 fun f : P → ι => aux_sym_340.aux_decl_151 fun p => a (f p)) := by
  refine of_sum_lem_47 (auxDef_4934 a) (sum_eq_lem_353 a) (fun f y => (aux_eq_lem_12589 a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => aux_sym_8029 _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact aux_lem_28492 _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end aux_sym_4249.AuxNs65.AuxNs2819
