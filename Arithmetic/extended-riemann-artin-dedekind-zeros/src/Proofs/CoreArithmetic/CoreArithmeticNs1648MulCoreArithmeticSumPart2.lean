module

public import Proofs.CoreArithmetic.CoreArithmeticNs1648SumEq1424Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
open TensorLiouvilleTellNs
variable {A B ι : Type} [Fintype ι] {c : ι → TensorLiouvilleTellNs A} {e : TensorLiouvilleTellNs (ι × A)}

theorem core_arithmetic_prop_of_sum_lem_134 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.witt_subspace_eq_lem_40 (n i y) ≤ (c i).witt_subspace_eq_lem_40 y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (matrixLinearDef_486 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, matrixLinearDef_486 l i = matrixLinearDef_486 l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = matrixLinearDef_486 l i) :
    e.Loc (core_arithmetic_eq_lem_17920 c) := by
  refine Loc.core_arithmetic_prop_of_sum_lem_108 n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = matrixLinearDef_486 l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have artin_galois_le_lem_2990 := (hbl l).elim (fun h0 => congrArg (matrixLinearDef_486 l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, artin_galois_le_lem_2990]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (core_arithmetic_eq_lem_18616 y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        core_arithmetic_eq_lem_22044 y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v core_arithmetic_eq_lem_15176
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((core_arithmetic_eq_lem_18616 y l).symm.trans core_arithmetic_eq_lem_15176)
        exact hr _ y l
      · simp [core_arithmetic_eq_lem_22044 y hj l] at core_arithmetic_eq_lem_15176
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((core_arithmetic_eq_lem_18616 y l').symm.trans (H _ hl'))

theorem core_arithmetic_prop_of_sum_lem_92 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).witt_subspace_eq_lem_40 y ≤ e.witt_subspace_eq_lem_40 (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (core_arithmetic_eq_lem_17920 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (core_arithmetic_eq_lem_17920 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = IsCoreArithmeticEqPred10 c i y) : (core_arithmetic_eq_lem_17920 c).Loc e := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (core_arithmetic_mem_lem_1082 (core_arithmetic_eq_lem_17920 c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, sum_eq_lem_436]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (core_arithmetic_iff_lem_216.1 h).trans (hn _ _)
    exact (sum_eq_lem_628 y).trans_le (hw _ y)

theorem core_arithmetic_prop_of_sum_lem_146 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).witt_subspace_eq_lem_40 y ≤ e.witt_subspace_eq_lem_40 (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (core_arithmetic_eq_lem_17920 c).Loc (e.convexMeasureDef_462 id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.convexMeasureDef_462 id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine core_arithmetic_prop_of_sum_lem_92 m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (core_arithmetic_eq_lem_20164 _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (core_arithmetic_iff_lem_484 _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prod_lt_lem_8 _ _).symm.trans
      (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem core_arithmetic_eq_lem_21724 (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.convexMeasureDef_462 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.core_arithmetic_prop_lem_3004 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x (.inr ()) = idx fun l => x (.inl l)))
    (CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (core_arithmetic_eq_lem_20164 _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → TensorLiouvilleTellNs A) (a' : ι' → TensorLiouvilleTellNs B)

def IsCoreArithmeticEqPred188 : TensorLiouvilleTellNs ((ι × ι') × A × B) :=
  ((core_arithmetic_eq_lem_17920 a).mul (core_arithmetic_eq_lem_17920 a')).tensorLiouvilleDef_10 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def IsCoreArithmeticEqPred2892 (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (IsCoreArithmeticEqPred188 a a').X l :=
  Sum.rec (IsCoreArithmeticEqPred10 a p.1 fun l => y (.inl l)) (IsCoreArithmeticEqPred10 a' p.2 fun l => y (.inr l))

private def sumAbsDef_2 : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (IsCoreArithmeticEqPred188 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem sum_eq_lem_956 (ω x) : (IsCoreArithmeticEqPred188 a a').T ω x =
    ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = IsCoreArithmeticEqPred2892 a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (sum_eq_lem_436 ..) (sum_eq_lem_436 ..)).trans
    ((sum_eq_lem_2580 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (prod_lt_lem_8 _ _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem core_arithmetic_eq_lem_25202 (p y) :
    (IsCoreArithmeticEqPred188 a a').witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred2892 a a' p y) = ((a p.1).mul (a' p.2)).witt_subspace_eq_lem_40 y :=
  (TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 (core_arithmetic_eq_lem_17920 a) (core_arithmetic_eq_lem_17920 a') _).trans ((congrArg₂ (· + ·) (sum_eq_lem_628 _) (sum_eq_lem_628 _)).trans
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 _ _ y).symm)

private theorem abs_lt_lem_272 (q) :
    (IsCoreArithmeticEqPred188 a a').d (sumAbsDef_2 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem abs_eq_lem_694 : (IsCoreArithmeticEqPred188 a a').Loc (core_arithmetic_eq_lem_17920 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine core_arithmetic_prop_of_sum_lem_134 (IsCoreArithmeticEqPred2892 a a') (sum_eq_lem_956 a a') (fun p y => (core_arithmetic_eq_lem_25202 a a' p y).le)
    (sumAbsDef_2 a a') (abs_lt_lem_272 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact core_arithmetic_eq_lem_18616 _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, core_arithmetic_eq_lem_22044 _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    core_arithmetic_eq_lem_22044 _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem core_arithmetic_eq_lem_4584 : (core_arithmetic_eq_lem_17920 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((IsCoreArithmeticEqPred188 a a').convexMeasureDef_462 id Prod.fst (IsCoreArithmeticEqPred188 a a').d) := by
  refine core_arithmetic_prop_of_sum_lem_146 (IsCoreArithmeticEqPred2892 a a') (sum_eq_lem_956 a a') (fun p y => (core_arithmetic_eq_lem_25202 a a' p y).ge)
    (sumAbsDef_2 a a') (abs_lt_lem_272 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact core_arithmetic_eq_lem_18616 _ l) (l₀ := .inl none) rfl

theorem core_arithmetic_eq_lem_18840 :
    ((IsCoreArithmeticEqPred188 a a').convexMeasureDef_462 id Prod.fst fun _ : Unit => 0).Loc (IsCoreArithmeticEqPred188 a a') :=
  core_arithmetic_eq_lem_21724 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (core_arithmetic_exists_lem_738 (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (core_arithmetic_exists_lem_738 (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → TensorLiouvilleTellNs A)

def IsCoreArithmeticEqPred1352 (P : Type) [Fintype P] : TensorLiouvilleTellNs ((P → ι) × (P → A)) :=
  (TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : P => core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def IsSumEqPred26 (f : P → ι) (y : ∀ l, (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p)).X l) : ∀ l, (IsCoreArithmeticEqPred1352 a P).X l :=
  fun l => IsCoreArithmeticEqPred10 a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem sum_eq_lem_1010 (ω : (P → ι) × (P → A)) (x) : (IsCoreArithmeticEqPred1352 a P).T ω x =
    ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = IsSumEqPred26 a ω.1 y) * (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => sum_eq_lem_436 a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((sum_prod_eq_lem_20 _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem core_arithmetic_eq_lem_19496 (f : P → ι) (y) :
    (IsCoreArithmeticEqPred1352 a P).witt_subspace_eq_lem_40 (IsSumEqPred26 a f y) = (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p)).witt_subspace_eq_lem_40 y :=
  (TensorLiouvilleTellNs.sum_eq_lem_2254 (fun _ : P => core_arithmetic_eq_lem_17920 a) (IsSumEqPred26 a f y)).trans
    ((sum_congr rfl fun p _ => sum_eq_lem_628 fun l => y ⟨p, l⟩).trans (TensorLiouvilleTellNs.sum_eq_lem_2254 _ y).symm)

theorem abs_eq_lem_1384 : (IsCoreArithmeticEqPred1352 a P).Loc (core_arithmetic_eq_lem_17920 fun f : P → ι => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p)) := by
  refine core_arithmetic_prop_of_sum_lem_134 (IsSumEqPred26 a) (sum_eq_lem_1010 a) (fun f y => (core_arithmetic_eq_lem_19496 a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => core_arithmetic_eq_lem_18616 _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, core_arithmetic_eq_lem_22044 _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1648
