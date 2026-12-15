module

public import Proofs.CoreArithmetic.TensorLiouvilleTellNsLoc

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def IsCoreArithmeticEqPred10 (a : ι → TensorLiouvilleTellNs A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (core_arithmetic_eq_lem_17920 a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → TensorLiouvilleTellNs A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem core_arithmetic_eq_lem_18616 (l) : IsCoreArithmeticEqPred10 a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem core_arithmetic_eq_lem_22044 (h : j ≠ i) (l) : IsCoreArithmeticEqPred10 a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem core_arithmetic_iff_lem_484 {z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} : z = IsCoreArithmeticEqPred10 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => core_arithmetic_eq_lem_22044 y h l, core_arithmetic_eq_lem_18616 y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (core_arithmetic_eq_lem_18616 y l).symm
      · exact (h₁ j l h).trans (core_arithmetic_eq_lem_22044 y h l).symm

theorem inj_eq_lem_342 : Function.Injective (IsCoreArithmeticEqPred10 a i) := fun y y' h => funext fun l =>
  Option.some.inj ((core_arithmetic_eq_lem_18616 y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (core_arithmetic_eq_lem_18616 y' l)))

theorem sum_eq_lem_628 : (core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred10 a i y) = (a i).witt_subspace_eq_lem_40 y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (core_arithmetic_eq_lem_17920 a).wt (some p) (IsCoreArithmeticEqPred10 a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [core_arithmetic_eq_lem_22044 y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [core_arithmetic_eq_lem_18616 y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (core_arithmetic_eq_lem_17920 a).wt o (IsCoreArithmeticEqPred10 a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem sum_eq_lem_436 (a : ι → TensorLiouvilleTellNs A) (ω : ι × A) (z) :
    (core_arithmetic_eq_lem_17920 a).T ω z = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = IsCoreArithmeticEqPred10 a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (core_arithmetic_lt_lem_154 _).trans ((congrArg _ ((core_arithmetic_lt_lem_154 _).trans
    (congrArg _ (sum_congr rfl fun _ _ => core_arithmetic_lt_lem_154 _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [core_arithmetic_iff_lem_484, prod_lt_lem_8, mul_assoc]
  rfl

theorem core_arithmetic_exists_lem_1368 (a : ι → TensorLiouvilleTellNs A) (i : ι) (ω : A) (y) : (core_arithmetic_eq_lem_17920 a).T (i, ω) (IsCoreArithmeticEqPred10 a i y) = (a i).T ω y := by
  simp only [sum_eq_lem_436, inj_eq_lem_342.eq_iff, sum_eq_lem_2386]

theorem core_arithmetic_exists_lem_738 {a : ι → TensorLiouvilleTellNs A} {ω : ι × A} {z} (h : (core_arithmetic_eq_lem_17920 a).T ω z ≠ 0) : ∃ y, z = IsCoreArithmeticEqPred10 a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (sum_eq_lem_436 a ω z ▸ h)
  exact ⟨y, core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hy)⟩

theorem core_arithmetic_eq_zero_lem_554 {a : ι → TensorLiouvilleTellNs A} {ω : ι × A} {z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} (h : z none ≠ ω.1) : (core_arithmetic_eq_lem_17920 a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := core_arithmetic_exists_lem_738 h'; h (hy ▸ rfl)

theorem sum_eq_lem_1104 [Fintype A] (a : ι → TensorLiouvilleTellNs A) (f : ι × A → ℚ) (z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) :
    ∑ α, f α * (core_arithmetic_eq_lem_17920 a).T α z = ∑ ω, f (z none, ω) * (core_arithmetic_eq_lem_17920 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [core_arithmetic_eq_zero_lem_554 hi.symm, mul_zero]

theorem core_arithmetic_mem_lem_994 (a : ι → TensorLiouvilleTellNs A) (i : ι) :
    (fun z y => polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = IsCoreArithmeticEqPred10 a i y)) ∈ IsCoreArithmeticPropPred24 (core_arithmetic_eq_lem_17920 a).X (a i).X (core_arithmetic_eq_lem_17920 a).d (a i).d := by
  refine core_arithmetic_mem_lem_1082 (core_arithmetic_eq_lem_17920 a).d (fun o z y => z o = IsCoreArithmeticEqPred10 a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : IsCoreArithmeticEqPred10 a i y o = IsCoreArithmeticEqPred10 a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [core_arithmetic_eq_lem_18616, core_arithmetic_eq_lem_18616, h' l rfl]
      · rw [core_arithmetic_eq_lem_22044 y hj, core_arithmetic_eq_lem_22044 y' hj]
  simp only [e, h o rfl]

theorem core_arithmetic_eq_lem_1826 (a : ι → TensorLiouvilleTellNs A) (i : ι) : ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)).Loc (a i) :=
  ⟨_, core_arithmetic_mem_lem_994 a i, fun ω z => sum_eq_lem_436 a (i, ω) z, fun _ _ y _ h => (core_arithmetic_iff_lem_216.1 h).symm ▸ (sum_eq_lem_628 y).le⟩

theorem core_arithmetic_eq_lem_16130 (a : ι → TensorLiouvilleTellNs A) (i : ι) : (a i).Loc ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)) := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (fun _ => IsCoreArithmeticEqPred10 a i) (a i).T (fun ω z => sum_eq_lem_436 a (i, ω) z) (core_arithmetic_mem_lem_886 (core_arithmetic_mem_lem_994 a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [inj_eq_lem_342.eq_iff, sum_eq_lem_94]
  · obtain rfl : y' = y := inj_eq_lem_342 (core_arithmetic_iff_lem_216.1 h)
    exact (sum_eq_lem_628 y').ge

theorem Loc.core_arithmetic_prop_of_sum_lem_108 {a : ι → TensorLiouvilleTellNs A} {e : TensorLiouvilleTellNs (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.witt_subspace_eq_lem_40 (n i y) ≤ (a i).witt_subspace_eq_lem_40 y)
    {J : Type} [Finite J] (z : J → EuclideanPlaneR2) (R : J → (∀ l, e.X l) → (∀ o, (core_arithmetic_eq_lem_17920 a).X o) → Prop)
    (hR : ∀ j, CoreArithmeticClosureNs2 e.d (core_arithmetic_eq_lem_17920 a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (IsCoreArithmeticEqPred10 a i y)) ↔ x = n i y) :
    e.Loc (core_arithmetic_eq_lem_17920 a) := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (fun ω => IsCoreArithmeticEqPred10 a ω.1) (fun ω => (a ω.1).T ω.2) (sum_eq_lem_436 a) (core_arithmetic_mem_lem_1082 z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (core_arithmetic_iff_lem_216.1 hx)
  exact (hw _ y).trans (sum_eq_lem_628 y).ge

theorem core_arithmetic_eq_lem_3086 (a : ι → TensorLiouvilleTellNs A) (g : P → ι) : ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.map g id)).Loc (core_arithmetic_eq_lem_17920 fun p => a (g p)) := by
  refine Loc.core_arithmetic_prop_of_sum_lem_108 (fun p => IsCoreArithmeticEqPred10 a (g p)) (fun ω => sum_eq_lem_436 a _) (fun _ y => (sum_eq_lem_628 y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (core_arithmetic_iff_lem_484 y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, coeff_ne_zero_of_val_lem⟩
    refine coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_22044 (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := core_arithmetic_eq_lem_18616 (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((core_arithmetic_eq_lem_18616 y l).trans (core_arithmetic_eq_lem_18616 (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (core_arithmetic_eq_lem_22044 (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (core_arithmetic_eq_lem_18616 (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (core_arithmetic_eq_lem_22044 y hj l)

open Classical in
private def IsCoreArithmeticExistsPred22 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def IsCoreArithmeticEqZeroPred18 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def CombinatoricsGraphNs384 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def IsCoreArithmeticEqPred2896 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def coreArithmeticDef_2666 (a a' : ι → TensorLiouvilleTellNs A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlaneR2)
    (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) (x' : ∀ o, (core_arithmetic_eq_lem_17920 a').X o) : ℚ :=
  polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqZeroPred18 a' i z x') * IsCoreArithmeticExistsPred22 B (fun p => CombinatoricsGraphNs384 a i z x p.1 ∧ CombinatoricsGraphNs384 a' i z x' p.2) +
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (¬IsCoreArithmeticEqZeroPred18 a' i z x') * polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqPred2896 a i z x)

section factor
variable {a a' : ι → TensorLiouvilleTellNs A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlaneR2}

private theorem core_arithmetic_eq_lem_21274 {x₁ x₂ : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} (h : ∀ o, (core_arithmetic_eq_lem_17920 a).d o = z → x₁ o = x₂ o) :
    IsCoreArithmeticEqZeroPred18 a i z x₁ = IsCoreArithmeticEqZeroPred18 a i z x₂ ∧ CombinatoricsGraphNs384 a i z x₁ = CombinatoricsGraphNs384 a i z x₂ ∧ IsCoreArithmeticEqPred2896 a i z x₁ = IsCoreArithmeticEqPred2896 a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem core_arithmetic_exists_lem_1338 : CoreArithmeticClosureNs2 (core_arithmetic_eq_lem_17920 a).d (core_arithmetic_eq_lem_17920 a').d z (coreArithmeticDef_2666 a a' i B z) := fun _ _ _ _ h h' => by
  rw [coreArithmeticDef_2666, coreArithmeticDef_2666, (core_arithmetic_eq_lem_21274 h').1, (core_arithmetic_eq_lem_21274 h').2.1, (core_arithmetic_eq_lem_21274 h).2.1,
    (core_arithmetic_eq_lem_21274 h).2.2]

private theorem core_arithmetic_eq_lem_14204 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' j y') = polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqPred2896 a i z x) := by
  have h : ¬IsCoreArithmeticEqZeroPred18 a' i z (IsCoreArithmeticEqPred10 a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (core_arithmetic_eq_lem_22044 y' hj l)
  rw [coreArithmeticDef_2666, core_arithmetic_iff_lem_722 h, core_arithmetic_eq_zero_lem_854 h, zero_mul, zero_add, one_mul]

private theorem core_arithmetic_eq_lem_19190 (x) (y' : ∀ l, (a' i).X l) : coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' i y') =
    IsCoreArithmeticExistsPred22 B fun p => CombinatoricsGraphNs384 a i z x p.1 ∧ CombinatoricsGraphNs384 a' i z (IsCoreArithmeticEqPred10 a' i y') p.2 := by
  have h : IsCoreArithmeticEqZeroPred18 a' i z (IsCoreArithmeticEqPred10 a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (core_arithmetic_eq_lem_18616 y' l).symm.trans e⟩
  rw [coreArithmeticDef_2666, core_arithmetic_eq_zero_lem_854 h, core_arithmetic_iff_lem_722 (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem core_arithmetic_eq_lem_18214 (hB : CoreArithmeticClosureNs2 (a i).d (a' i).d z B) (y) (y') :
    coreArithmeticDef_2666 a a' i B z (IsCoreArithmeticEqPred10 a i y) (IsCoreArithmeticEqPred10 a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, CombinatoricsGraphNs384 a i z (IsCoreArithmeticEqPred10 a i y) p.1 ∧ CombinatoricsGraphNs384 a' i z (IsCoreArithmeticEqPred10 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => core_arithmetic_eq_lem_18616 y l, fun l _ => core_arithmetic_eq_lem_18616 y' l⟩
  refine (core_arithmetic_eq_lem_19190 _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (core_arithmetic_eq_lem_18616 y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (core_arithmetic_eq_lem_18616 y' l))

private theorem core_arithmetic_exists_lem_1234 {x} {y'} (h : coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((core_arithmetic_eq_lem_19190 x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem abs_eq_lem_1000 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a i).CoreArithmeticNs14 (a' i)) : (core_arithmetic_eq_lem_17920 a).CoreArithmeticNs14 (core_arithmetic_eq_lem_17920 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem core_arithmetic_prop_lem_2932 {a a' : ι → TensorLiouvilleTellNs A} (ho : ∀ i, (a i).CoreArithmeticNs14 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (core_arithmetic_eq_lem_17920 a).Loc (core_arithmetic_eq_lem_17920 a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset EuclideanPlaneR2 := fun i => insert 0 (univ.image (a' i).d)
  have IsConvexMeasureExistsPred82 (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB h_step_hyp_46810 using fun i => prod_mem_lem_126 (hK i) (Z i) ((IsConvexMeasureExistsPred82 i 0).2 (Or.inl rfl)) (fun l => (IsConvexMeasureExistsPred82 i _).2 (ho i l))
    fun l => (IsConvexMeasureExistsPred82 i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (core_arithmetic_eq_lem_17920 a).X o) → (∀ o, (core_arithmetic_eq_lem_17920 a').X o) → ℚ := fun x x' =>
    polynomial_rings_prop_of_mvpoly_poly_lem_412 ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, coreArithmeticDef_2666 a a' i (B i z) z x x'
  have hL : L ∈ IsCoreArithmeticPropPred24 (core_arithmetic_eq_lem_17920 a).X (core_arithmetic_eq_lem_17920 a').X (core_arithmetic_eq_lem_17920 a).d (core_arithmetic_eq_lem_17920 a').d :=
    core_arithmetic_mem_lem_196 (CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prod_mem_lem_132 _ fun i _ => prod_mem_lem_132 _ fun z _ => core_arithmetic_exists_lem_1338.convex_measure_mem_lem_12)
  have h_eq_hyp_2418 (i y y') : L (IsCoreArithmeticEqPred10 a i y) (IsCoreArithmeticEqPred10 a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (core_arithmetic_eq_zero_lem_854 rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (core_arithmetic_eq_lem_14204 hj ((IsConvexMeasureExistsPred82 j z).1 hz) _ _).trans (core_arithmetic_eq_zero_lem_854 fun l _ => core_arithmetic_eq_lem_22044 y hj l)
    · rw [one_mul, h_step_hyp_46810]
      exact prod_congr rfl fun z _ => core_arithmetic_eq_lem_18214 (hB i z) y y'
  have hsupp (i x y') (h : L x (IsCoreArithmeticEqPred10 a' i y') ≠ 0) : ∃ y, x = IsCoreArithmeticEqPred10 a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((IsConvexMeasureExistsPred82 j _).2 (ho j l))
    choose y hy using fun l => core_arithmetic_exists_lem_1234 (hf i l) rfl
    refine ⟨y, (core_arithmetic_iff_lem_484 y).2 ⟨core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact core_arithmetic_iff_lem_216.1 ((core_arithmetic_eq_lem_14204 hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.polynomial_rings_prop_of_matrix_lem (fun ω => IsCoreArithmeticEqPred10 a' ω.1) (fun ω => (a' ω.1).T ω.2) (sum_eq_lem_436 a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = IsCoreArithmeticEqPred10 a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [h_eq_hyp_2418, ← hT]
      exact core_arithmetic_exists_lem_1368 a ω.1 ω.2 y
    · rw [not_not.1 (mt core_arithmetic_exists_lem_738 hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [sum_eq_lem_628, sum_eq_lem_628]
    exact hw _ _ y y' h (h_eq_hyp_2418 _ y y' ▸ h')

theorem core_arithmetic_eq_lem_24836 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a i).TensorLiouvilleNs146 (a' i)) : (core_arithmetic_eq_lem_17920 a).TensorLiouvilleNs146 (core_arithmetic_eq_lem_17920 a') :=
  Relation.ReflTransGen.lift core_arithmetic_eq_lem_17920 (fun _ _ h => core_arithmetic_iff_lem_448.2 ⟨abs_eq_lem_1000 fun i => (core_arithmetic_iff_lem_448.1 (h i)).1,
    core_arithmetic_prop_lem_2932 (fun i => (core_arithmetic_iff_lem_448.1 (h i)).1) fun i => (core_arithmetic_iff_lem_448.1 (h i)).2⟩) _ _
    (core_arithmetic_eq_lem_9020 (r := fun _ => CoreArithmeticNs24) (fun _ => CoreArithmeticNs24.core_arithmetic_eq_lem_114) h)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
