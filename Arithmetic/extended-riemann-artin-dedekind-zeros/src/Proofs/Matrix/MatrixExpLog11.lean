module

public import Proofs.Metric.DistExpLogEq2
public import Proofs.Matrix.MatrixEuclideanTendstoLe3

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
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [optionDef_70, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem aux_eq_lem_6832 (c : ℝ) (k : ρ × A) : (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).T k (optionDef_70 c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (aux_eq_lem_14139 (X := fun r => (aux_decl_1017 ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [optionDef_70, hj]
  · intro l
    simp [optionDef_70]
  · simp [aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189]

theorem aux_sym_5894 {c : ℝ} {k : ρ × A} {z} (h : (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).T k z ≠ 0) :
    z = optionDef_70 c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := aux_ne_zero_lem_757 h
    simp [aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem eq_zero_of_option_lem_2 {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem aux_eq_lem_1062 {L O Z K : Type} {X : L → Type} (x : ∀ v, aux_sym_7379.aux_sym_425 O Z K X v) :
    aux_sym_7379.auxDef_202 (x .o) (x .z) (x .t) (fun l => x (.aux_sym_8526 l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → aux_sym_340 A) (v : Matrix ρ ι ℚ)

def optionDef_90 (i : ι) (k : ρ × A) (x : ∀ l, (optionDef_17 a).X l) :
    ∀ l, (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).X l :=
  Sum.rec (optionDef_70 c k) (Option.rec i x)

theorem aux_lem_18814 (i k x) :
    (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).T (optionDef_90 s c a v i k x) = (aux_decl_326 a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (aux_sym_340.aux_sym_7739 (aux_decl_1017 ρ A c)).T β (fun l => optionDef_90 s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (aux_injective_lem_24 c (a₁ := k) (aux_sym_5894 h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [aux_eq_lem_6832, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ aux_sym_8036
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => aux_sym_8036 (by rw [e])
      simp [this]
    · have : (aux_sym_340.aux_sym_7739 a).T (j, ω) (fun l => optionDef_90 s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem aux_eq_lem_6523 (z) (h : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = optionDef_90 s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := aux_sym_5894 (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem log_card_lem_2 (i k x) : (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).aux_decl_350 (optionDef_90 s c a v i k x) =
    c + ((a i).aux_sym_6643 + ∑ l, (optionDef_17 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [aux_sym_10314.aux_decl_350]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739, aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189, optionDef_90]
  erw [Finset.sum_eq_zero fun p _ => eq_zero_of_option_lem_2 (optionDef_70 c k (some p))]
  ring

theorem exp_log_lem_3 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (aux_decl_326 a v).ex F s s G := by
  have hi := aux_lem_5508 (a := ((aux_decl_326 a v).auxDef_12847 s s).up (-(s * Real.log (Fintype.card A))))
    (b := aux_sym_5631 s (aux_decl_1017 ρ A c) a v) (fun x => optionDef_90 s c a v (x .o) (x .t) fun l => x (.aux_sym_8526 l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (aux_sym_10314.aux_sym_7606.aux_lem_7908 F hi.1 hG) (aux_sym_10314.aux_sym_7606.aux_lem_7908 F hi.2 hG), aux_sym_10314.aux_eq_lem_1656]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739, aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189, AuxNs3734.aux_sym_195]
        rfl)
      show optionDef_70 c (x₁ .t) l = optionDef_70 c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739, AuxNs3734.aux_sym_195])
    · exact hx (.aux_sym_8526 p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact aux_injective_lem_24 c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (aux_lem_18814 s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := aux_eq_lem_6523 s c a v x' hx'
    exact ⟨aux_sym_7379.auxDef_202 i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = aux_sym_7379.auxDef_202 i b k y := ⟨_, _, _, _, (aux_eq_lem_1062 x).symm⟩
    show _ = (aux_sym_5631 s (aux_decl_1017 ρ A c) a v).aux_decl_350 (optionDef_90 s c a v i k y)
    rw [log_card_lem_2]
    have hu : (((aux_decl_326 a v).auxDef_12847 s s).up (-(s * Real.log (Fintype.card A)))).aux_decl_350
        (aux_sym_7379.auxDef_202 i b k y) =
          ((aux_decl_326 a v).auxDef_12847 s s).aux_decl_350 (aux_sym_7379.auxDef_202 i b k y) - s * Real.log (Fintype.card A) := by
      simp only [aux_sym_10314.aux_decl_350, aux_sym_10314.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, aux_sym_10453.sum_eq_lem_255, hc]
    ring

@[reducible] def auxDef_8 : aux_sym_10453 (optionDef_17 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (aux_decl_326 a v).T (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).T
  w := Sum.elim (aux_decl_326 a v).w fun _ => 0

theorem aux_lem_28506 : (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).AuxNs451 (auxDef_8 a v) :=
  aux_sym_10453.AuxNs451.aux_lem_8390 Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem aux_eq_lem_331 : (auxDef_8 a v).aux_sym_60 .inl = aux_decl_326 a v := rfl

def auxDef_2075 (ρ : Type) (a : ι → aux_sym_340 A) : ι ⊕ ρ → aux_sym_340 A := Sum.elim a (aux_decl_1017 ρ A 0)

open Classical in
def auxDef_9657 (o : ι ⊕ ρ × A) (x : ∀ l, (optionDef_17 a).X l) : ∀ l, (optionDef_17 (auxDef_2075 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem aux_lem_14252 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    aux_sym_10314.aux_sym_1333 (X := fun i => (a i).X) i T x =
      aux_sym_10314.aux_sym_1333 (X := fun j => (auxDef_2075 ρ a j).X) (.inl i) T (auxDef_9657 a (.inl i) x) := by
  unfold aux_sym_10314.aux_sym_1333
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem aux_eq_lem_6226 (k : ρ × A) (ω : A) (x) :
    aux_sym_10314.aux_sym_1333 (X := fun j => (auxDef_2075 ρ a j).X) (.inr k.1) ((aux_sym_340.aux_decl_189 A).T ω)
        (auxDef_9657 a (.inr k) x) =
      if k.2 = ω ∧ x = (optionDef_17 a).blank then 1 else 0 := by
  by_cases hx : x = (optionDef_17 a).blank
  · subst hx
    refine (aux_eq_lem_14139 (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [aux_sym_340.aux_decl_189]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (aux_ne_zero_lem_757 h).1 (.inl i) l Sum.inl_ne_inr)

theorem sum_eq_lem_620 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (optionDef_17 (auxDef_2075 ρ a)).wt l (auxDef_9657 a o x l) = ∑ l, (optionDef_17 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [auxDef_9657, auxDef_2075, aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189, eq_zero_of_option_lem_2]
  rfl

theorem matrix_lem_133 [DecidableEq ρ] (h : ℝ) :
    ((auxDef_8 a v).auxDef_12847 h s).aux_sym_7606 ((aux_decl_326 (auxDef_2075 ρ a) (Matrix.fromCols v 1)).auxDef_12847 h s) := by
  refine aux_lem_31326 (fun x => aux_sym_7379.auxDef_202 (Sum.map id Prod.fst (x .o)) () (x .t)
    (auxDef_9657 a (x .o) fun l => x (.aux_sym_8526 l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.aux_sym_8526 ⟨j, l⟩) rfl
    · exact congrArg (fun o => auxDef_9657 a o (fun l => x₁ (.aux_sym_8526 l)) ⟨.inr r, l⟩)
        (hx .o (by simp [AuxNs3734.aux_sym_195, auxDef_2075, aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = aux_sym_7379.auxDef_202 o b k y := ⟨_, _, _, _, (aux_eq_lem_1062 x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, aux_lem_14252 (ρ := ρ)]
      rfl
    · show (aux_sym_10453.aux_sym_21 (optionDef_17 a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          aux_sym_10314.aux_sym_1333 (X := fun j => (auxDef_2075 ρ a j).X) (.inr k'.1) ((aux_sym_340.aux_decl_189 A).T k.2)
            (auxDef_9657 a (.inr k') y)
      rw [Matrix.one_apply, aux_eq_lem_6226]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = aux_sym_7379.auxDef_202 o b k y := ⟨_, _, _, _, (aux_eq_lem_1062 x).symm⟩
    apply le_of_eq
    erw [aux_sym_10453.sum_eq_lem_255, aux_sym_10453.sum_eq_lem_255, sum_eq_lem_620]
    rcases o with i | k'
    · rfl
    · simp [auxDef_2075, aux_decl_1017, aux_sym_340.up, aux_sym_340.aux_decl_189, aux_sym_7379.auxDef_202]

end aux_sym_4249.AuxNs65.AuxNs1448
