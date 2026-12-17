module

public import Proofs.Metric.DistExpLogEq
public import Proofs.Matrix.MatrixEuclideanTendstoLe

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def optionDef_17 (a : ι → aux_sym_340 A) : AuxNs3734 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  fld_392 _ := rfl

@[reducible] def aux_decl_326 (a : ι → aux_sym_340 A) (v : Matrix ρ ι ℚ) : aux_sym_10453 (optionDef_17 a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * aux_sym_10314.aux_sym_1333 (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).aux_sym_6643

def aux_decl_1017 (ρ A : Type) [Fintype A] (c : ℝ) : ρ → aux_sym_340 A := fun _ => (aux_sym_340.aux_decl_189 A).up c

open Classical in
def optionDef_70 (c : ℝ) (k : ρ × A) : ∀ l, (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem aux_injective_lem_24 (c : ℝ) : Function.Injective (optionDef_70 (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, optionDef_70 c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem aux_eq_lem_6832 (c : ℝ) (k : ρ × A) : (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).T k (optionDef_70 c k) = 1 := by
  refine (ite_eq_left rfl).trans ((aux_eq_lem_14139 (X := fun r => (aux_decl_1017 ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem aux_sym_5894 {c : ℝ} {k : ρ × A} {z} (h : (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).T k z ≠ 0) : z = optionDef_70 c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := aux_ne_zero_lem_757 h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → aux_sym_340 A) (v : Matrix ρ ι ℚ)

def optionDef_90 (i : ι) (k : ρ × A) (x : ∀ l, (optionDef_17 a).X l) : ∀ l, (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).X l :=
  Sum.rec (optionDef_70 c k) (Option.rec i x)

theorem aux_lem_18814 (i k x) : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).T (optionDef_90 s c a v i k x) = (aux_decl_326 a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (aux_injective_lem_24 c (aux_sym_5894 h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (aux_eq_lem_6832 c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem aux_eq_lem_6523 (z) (h : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).T z ≠ 0) : ∃ i k x, z = optionDef_90 s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := aux_sym_5894 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem log_card_lem_2 (i k x) : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).aux_decl_350 (optionDef_90 s c a v i k x) =
    c + ((a i).aux_sym_6643 + ∑ l, (optionDef_17 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).wt l (optionDef_70 c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (optionDef_70 c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases optionDef_70 c k (some p) <;> rfl
  have h2 : ∑ l, (aux_sym_340.aux_sym_7739 a).wt l (Option.rec (motive := (aux_sym_340.aux_sym_7739 a).X) i x l) =
      (a i).aux_sym_6643 + ∑ l, (optionDef_17 a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem exp_log_lem_3 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (aux_decl_326 a v).ex F s s G := by
  let b := ((aux_decl_326 a v).auxDef_12847 s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.aux_sym_7606 (aux_sym_5631 s (aux_decl_1017 ρ A c) a v) ∧ (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).aux_sym_7606 b := by
    refine aux_lem_5508 (fun x => optionDef_90 s c a v (x .o) (x .t) fun l => x (.aux_sym_8526 l)) ?_ (fun x x' e => ?_)
      (fun x => (aux_lem_18814 s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (optionDef_70 c) this) l
      exacts [e .o rfl, e (.aux_sym_8526 p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, aux_injective_lem_24 c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := aux_eq_lem_6523 s c a v z hz
      exact ⟨aux_sym_7379.auxDef_202 i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
      refine Eq.trans ?_ (log_card_lem_2 s c a v i k x).symm
      have := (aux_decl_326 a v).sum_eq_lem_255 s s i () k x
      simp only [aux_sym_10314.aux_decl_350, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.aux_lem_7908 F hG) (key.1.aux_lem_7908 F hG)).trans (aux_sym_10314.aux_eq_lem_1656 F _ _)

@[reducible] def auxDef_8 : aux_sym_10453 (optionDef_17 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (aux_decl_326 a v).T (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).T
  w := Sum.elim (aux_decl_326 a v).w fun _ => 0

theorem aux_lem_28506 : (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).AuxNs451 (auxDef_8 a v) :=
  .aux_lem_8390 .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem aux_eq_lem_331 : (auxDef_8 a v).aux_sym_60 .inl = aux_decl_326 a v := rfl

def auxDef_2075 (ρ : Type) (a : ι → aux_sym_340 A) : ι ⊕ ρ → aux_sym_340 A := Sum.elim a (aux_decl_1017 ρ A 0)

open Classical in
def auxDef_9657 (o : ι ⊕ ρ × A) (x : ∀ l, (optionDef_17 a).X l) : ∀ l, (optionDef_17 (auxDef_2075 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem aux_lem_14252 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    aux_sym_10314.aux_sym_1333 (X := fun i => (a i).X) i T x =
      aux_sym_10314.aux_sym_1333 (X := fun j => (auxDef_2075 ρ a j).X) (.inl i) T (auxDef_9657 a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (aux_eq_lem_14139 h1 hy).trans (aux_eq_lem_14139 (X := fun j => (auxDef_2075 ρ a j).X) (i := .inl i) (x := y)
      (z := auxDef_9657 a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := aux_ne_zero_lem_757 h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := aux_ne_zero_lem_757 h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem aux_eq_lem_6226 (k : ρ × A) (ω : A) (x) :
    aux_sym_10314.aux_sym_1333 (X := fun j => (auxDef_2075 ρ a j).X) (.inr k.1) ((aux_sym_340.aux_decl_189 A).T ω) (auxDef_9657 a (.inr k) x) =
      if k.2 = ω ∧ x = (optionDef_17 a).blank then 1 else 0 := by
  by_cases hx : x = (optionDef_17 a).blank
  · refine (aux_eq_lem_14139 (X := fun j => (auxDef_2075 ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (aux_ne_zero_lem_757 h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_eq_lem_620 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (optionDef_17 (auxDef_2075 ρ a)).wt l (auxDef_9657 a o x l) = ∑ l, (optionDef_17 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (auxDef_9657 a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases auxDef_9657 a o x ⟨.inr r, l⟩ <;> rfl

theorem matrix_lem_133 [DecidableEq ρ] (h : ℝ) :
    ((auxDef_8 a v).auxDef_12847 h s).aux_sym_7606 ((aux_decl_326 (auxDef_2075 ρ a) (Matrix.fromCols v 1)).auxDef_12847 h s) := by
  classical
  refine aux_lem_31326 (fun x => aux_sym_7379.auxDef_202 (Sum.map id Prod.fst (x .o)) () (x .t) (auxDef_9657 a (x .o) fun l => x (.aux_sym_8526 l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.aux_sym_8526 ⟨i, l⟩) rfl,
      congrArg (fun o => auxDef_9657 a o (fun l => x₁ (.aux_sym_8526 l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (aux_lem_14252 a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (aux_eq_lem_6226 a k' k.2 x).symm)
      change (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
    refine (aux_sym_10453.sum_eq_lem_255 _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (aux_sym_10453.sum_eq_lem_255 _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_eq_lem_620 a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end aux_sym_4249.AuxNs65.AuxNs1448
