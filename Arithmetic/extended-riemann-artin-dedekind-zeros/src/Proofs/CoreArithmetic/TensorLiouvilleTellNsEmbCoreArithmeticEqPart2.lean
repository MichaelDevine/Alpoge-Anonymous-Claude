module

public import Proofs.CoreArithmetic.TensorLiouvilleTellNsLocPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def IsCoreArithmeticEqPred10 (a : ι → TensorLiouvilleTellNs A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (core_arithmetic_eq_lem_17920 a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → TensorLiouvilleTellNs A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem core_arithmetic_eq_lem_18616 (l) : IsCoreArithmeticEqPred10 a i y (some ⟨i, l⟩) = some (y l) := by
  simp [IsCoreArithmeticEqPred10]; rfl

open Classical in
theorem core_arithmetic_eq_lem_22044 (h : j ≠ i) (l) : IsCoreArithmeticEqPred10 a i y (some ⟨j, l⟩) = none := by
  simp [IsCoreArithmeticEqPred10, Function.update_of_ne h]; rfl

theorem core_arithmetic_iff_lem_484 {z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} : z = IsCoreArithmeticEqPred10 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => core_arithmetic_eq_lem_22044 y h l, core_arithmetic_eq_lem_18616 y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, core_arithmetic_eq_lem_18616]
  · rw [h1 j l h, core_arithmetic_eq_lem_22044 y h]

theorem inj_eq_lem_342 : Function.Injective (IsCoreArithmeticEqPred10 a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((core_arithmetic_eq_lem_18616 y l).symm.trans ((congrFun h _).trans (core_arithmetic_eq_lem_18616 y' l)))

theorem sum_eq_lem_628 : (core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred10 a i y) = (a i).witt_subspace_eq_lem_40 y := by
  show ∑ o : Option (Σ j, (a j).L), (core_arithmetic_eq_lem_17920 a).wt o (IsCoreArithmeticEqPred10 a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((core_arithmetic_eq_lem_17920 a).wt _) (core_arithmetic_eq_lem_22044 y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((core_arithmetic_eq_lem_17920 a).wt _) (core_arithmetic_eq_lem_18616 y l)).trans rfl) rfl
end emb

theorem sum_eq_lem_436 (a : ι → TensorLiouvilleTellNs A) (ω : ι × A) (z) :
    (core_arithmetic_eq_lem_17920 a).T ω z = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = IsCoreArithmeticEqPred10 a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [core_arithmetic_iff_lem_484, prod_lt_lem_8, mul_assoc]
  simp only [core_arithmetic_eq_lem_17920, CoreArithmeticNs3752.coreArithmeticDef_350, core_arithmetic_lt_lem_154, mul_sum]

theorem core_arithmetic_exists_lem_1368 (a : ι → TensorLiouvilleTellNs A) (i : ι) (ω : A) (y) :
    (core_arithmetic_eq_lem_17920 a).T (i, ω) (IsCoreArithmeticEqPred10 a i y) = (a i).T ω y := by
  rw [sum_eq_lem_436]; simp only [inj_eq_lem_342.eq_iff, sum_eq_lem_2386]

theorem core_arithmetic_exists_lem_738 {a : ι → TensorLiouvilleTellNs A} {ω : ι × A} {z} (h : (core_arithmetic_eq_lem_17920 a).T ω z ≠ 0) :
    ∃ y, z = IsCoreArithmeticEqPred10 a ω.1 y := by
  rw [sum_eq_lem_436] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hy)⟩

theorem core_arithmetic_eq_zero_lem_554 {a : ι → TensorLiouvilleTellNs A} {ω : ι × A} {z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} (h : z none ≠ ω.1) :
    (core_arithmetic_eq_lem_17920 a).T ω z = 0 := by
  exact if_neg h

theorem sum_eq_lem_1104 [Fintype A] (a : ι → TensorLiouvilleTellNs A) (f : ι × A → ℚ) (z : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) :
    ∑ α, f α * (core_arithmetic_eq_lem_17920 a).T α z = ∑ ω, f (z none, ω) * (core_arithmetic_eq_lem_17920 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [core_arithmetic_eq_zero_lem_554 (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem core_arithmetic_mem_lem_994 (a : ι → TensorLiouvilleTellNs A) (i : ι) :
    (fun z y => polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = IsCoreArithmeticEqPred10 a i y)) ∈ IsCoreArithmeticPropPred24 (core_arithmetic_eq_lem_17920 a).X (a i).X (core_arithmetic_eq_lem_17920 a).d (a i).d := by
  refine core_arithmetic_mem_lem_1082 (core_arithmetic_eq_lem_17920 a).d (fun o z y => z o = IsCoreArithmeticEqPred10 a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : IsCoreArithmeticEqPred10 a i y₁ o = IsCoreArithmeticEqPred10 a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [core_arithmetic_eq_lem_18616, core_arithmetic_eq_lem_18616, h' l rfl]
    · rw [core_arithmetic_eq_lem_22044 _ hj, core_arithmetic_eq_lem_22044 _ hj]
  dsimp only
  rw [h o rfl, this]

theorem core_arithmetic_eq_lem_1826 (a : ι → TensorLiouvilleTellNs A) (i : ι) : ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, core_arithmetic_mem_lem_994 a i, fun ω z => sum_eq_lem_436 a (i, ω) z, fun ω z y _ h => by
    obtain rfl := core_arithmetic_iff_lem_216.1 h; exact (sum_eq_lem_628 y).le⟩

theorem core_arithmetic_eq_lem_16130 (a : ι → TensorLiouvilleTellNs A) (i : ι) : (a i).Loc ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)) := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun _ => ∀ l, (a i).X l) (fun _ => IsCoreArithmeticEqPred10 a i) (fun ω => (a i).T ω)
    (fun ω => sum_eq_lem_436 a (i, ω)) (core_arithmetic_mem_lem_886 (core_arithmetic_mem_lem_994 a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [inj_eq_lem_342.eq_iff, sum_eq_lem_94]
  · obtain rfl := inj_eq_lem_342 (core_arithmetic_iff_lem_216.1 h); exact (sum_eq_lem_628 _).ge

theorem Loc.core_arithmetic_prop_of_sum_lem_108 {a : ι → TensorLiouvilleTellNs A} {e : TensorLiouvilleTellNs (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.witt_subspace_eq_lem_40 (n i y) ≤ (a i).witt_subspace_eq_lem_40 y)
    {J : Type} [Finite J] (z : J → EuclideanPlaneR2) (R : J → (∀ l, e.X l) → (∀ o, (core_arithmetic_eq_lem_17920 a).X o) → Prop)
    (hR : ∀ j, CoreArithmeticClosureNs2 e.d (core_arithmetic_eq_lem_17920 a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (IsCoreArithmeticEqPred10 a i y)) ↔ x = n i y) :
    e.Loc (core_arithmetic_eq_lem_17920 a) := by
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => IsCoreArithmeticEqPred10 a ω.1) (fun ω => (a ω.1).T ω.2)
    (sum_eq_lem_436 a) (core_arithmetic_mem_lem_1082 z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (core_arithmetic_iff_lem_216.1 hK); exact (hw _ y).trans (sum_eq_lem_628 y).ge

theorem core_arithmetic_eq_lem_3086 (a : ι → TensorLiouvilleTellNs A) (g : P → ι) :
    ((core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.map g id)).Loc (core_arithmetic_eq_lem_17920 fun p => a (g p)) := by
  refine Loc.core_arithmetic_prop_of_sum_lem_108 (fun p => IsCoreArithmeticEqPred10 a (g p)) (fun ω => sum_eq_lem_436 a _) (fun p y => (sum_eq_lem_628 y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (core_arithmetic_iff_lem_484 (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (core_arithmetic_eq_lem_22044 (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [core_arithmetic_eq_lem_18616] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [core_arithmetic_eq_lem_18616]; exact h2 l)
    · exact Or.inl (core_arithmetic_eq_lem_22044 (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [core_arithmetic_eq_lem_18616]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def IsCoreArithmeticExistsPred22 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def IsCoreArithmeticEqZeroPred18 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def CombinatoricsGraphNs384 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def IsCoreArithmeticEqPred2896 (a : ι → TensorLiouvilleTellNs A) (i : ι) (z : EuclideanPlaneR2) (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def coreArithmeticDef_2666 (a a' : ι → TensorLiouvilleTellNs A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlaneR2)
    (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) (x' : ∀ o, (core_arithmetic_eq_lem_17920 a').X o) : ℚ :=
  polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqZeroPred18 a' i z x') * IsCoreArithmeticExistsPred22 B (fun p => CombinatoricsGraphNs384 a i z x p.1 ∧ CombinatoricsGraphNs384 a' i z x' p.2) +
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (¬IsCoreArithmeticEqZeroPred18 a' i z x') * polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqPred2896 a i z x)

section factor
variable {a a' : ι → TensorLiouvilleTellNs A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlaneR2}

private theorem core_arithmetic_eq_lem_21274 {x₁ x₂ : ∀ o, (core_arithmetic_eq_lem_17920 a).X o} (h : ∀ o, (core_arithmetic_eq_lem_17920 a).d o = z → x₁ o = x₂ o) :
    IsCoreArithmeticEqZeroPred18 a i z x₁ = IsCoreArithmeticEqZeroPred18 a i z x₂ ∧ CombinatoricsGraphNs384 a i z x₁ = CombinatoricsGraphNs384 a i z x₂ ∧
      IsCoreArithmeticEqPred2896 a i z x₁ = IsCoreArithmeticEqPred2896 a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [IsCoreArithmeticEqZeroPred18, CombinatoricsGraphNs384, IsCoreArithmeticEqPred2896, e, e0]

private theorem core_arithmetic_exists_lem_1338 : CoreArithmeticClosureNs2 (core_arithmetic_eq_lem_17920 a).d (core_arithmetic_eq_lem_17920 a').d z (coreArithmeticDef_2666 a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := core_arithmetic_eq_lem_21274 (i := i) h
  obtain ⟨s, e₁', -⟩ := core_arithmetic_eq_lem_21274 (i := i) h'
  unfold coreArithmeticDef_2666
  rw [e₁, e₂, s, e₁']

private theorem core_arithmetic_eq_lem_14204 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' j y') = polynomial_rings_prop_of_mvpoly_poly_lem_412 (IsCoreArithmeticEqPred2896 a i z x) := by
  have hs : ¬IsCoreArithmeticEqZeroPred18 a' i z (IsCoreArithmeticEqPred10 a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (core_arithmetic_eq_lem_22044 y' hj l)
  rw [coreArithmeticDef_2666, core_arithmetic_iff_lem_722 hs, core_arithmetic_eq_zero_lem_854 hs, zero_mul, zero_add, one_mul]

private theorem core_arithmetic_eq_lem_19190 (x) (y' : ∀ l, (a' i).X l) :
    coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' i y') =
    IsCoreArithmeticExistsPred22 B fun p => CombinatoricsGraphNs384 a i z x p.1 ∧ CombinatoricsGraphNs384 a' i z (IsCoreArithmeticEqPred10 a' i y') p.2 := by
  have hs : IsCoreArithmeticEqZeroPred18 a' i z (IsCoreArithmeticEqPred10 a' i y') :=
    ⟨fun _ => rfl, fun l _ => (core_arithmetic_eq_lem_18616 y' l).trans_ne (Option.some_ne_none _)⟩
  rw [coreArithmeticDef_2666, core_arithmetic_eq_zero_lem_854 hs, core_arithmetic_iff_lem_722 (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem core_arithmetic_eq_lem_18214 (hB : CoreArithmeticClosureNs2 (a i).d (a' i).d z B) (y) (y') :
    coreArithmeticDef_2666 a a' i B z (IsCoreArithmeticEqPred10 a i y) (IsCoreArithmeticEqPred10 a' i y') = B y y' := by
  have h : ∃ p : _ × _, CombinatoricsGraphNs384 a i z (IsCoreArithmeticEqPred10 a i y) p.1 ∧ CombinatoricsGraphNs384 a' i z (IsCoreArithmeticEqPred10 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => core_arithmetic_eq_lem_18616 y l, fun l _ => core_arithmetic_eq_lem_18616 y' l⟩
  rw [core_arithmetic_eq_lem_19190, IsCoreArithmeticExistsPred22, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (core_arithmetic_eq_lem_18616 y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (core_arithmetic_eq_lem_18616 y' l))

private theorem core_arithmetic_exists_lem_1234 {x} {y'} (h : coreArithmeticDef_2666 a a' i B z x (IsCoreArithmeticEqPred10 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [core_arithmetic_eq_lem_19190, IsCoreArithmeticExistsPred22] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem abs_eq_lem_1000 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a i).CoreArithmeticNs14 (a' i)) : (core_arithmetic_eq_lem_17920 a).CoreArithmeticNs14 (core_arithmetic_eq_lem_17920 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem core_arithmetic_prop_lem_2932 {a a' : ι → TensorLiouvilleTellNs A} (ho : ∀ i, (a i).CoreArithmeticNs14 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (core_arithmetic_eq_lem_17920 a).Loc (core_arithmetic_eq_lem_17920 a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have IsConvexMeasureExistsPred82 : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB h_step_hyp_46810 using fun i => prod_mem_lem_126 (hK i) (Z i) (mem_insert_self 0 _) (IsConvexMeasureExistsPred82 i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (core_arithmetic_eq_lem_17920 a).X o) (x' : ∀ o, (core_arithmetic_eq_lem_17920 a').X o) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (x none = x' none) * ∏ i, ∏ z ∈ Z i, coreArithmeticDef_2666 a a' i (B i z) z x x'
  have hE : ∀ i y y', L (IsCoreArithmeticEqPred10 a i y) (IsCoreArithmeticEqPred10 a' i y') = K i y y' := fun i y y' => by
    have h0 : IsCoreArithmeticEqPred10 a i y none = IsCoreArithmeticEqPred10 a' i y' none := rfl
    dsimp only [L]
    rw [h_step_hyp_46810, core_arithmetic_eq_zero_lem_854 h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => core_arithmetic_eq_lem_18214 (hB i z) y y'
    · rw [core_arithmetic_eq_lem_14204 hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        core_arithmetic_eq_zero_lem_854 (show IsCoreArithmeticEqPred2896 a j z (IsCoreArithmeticEqPred10 a i y) from fun l _ => core_arithmetic_eq_lem_22044 y hj l)]
  have hL : ∀ i x y', L x (IsCoreArithmeticEqPred10 a' i y') ≠ 0 → ∃ y, x = IsCoreArithmeticEqPred10 a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, core_arithmetic_iff_lem_216] at hx
    choose y hy using fun l => core_arithmetic_exists_lem_1234 (hx.2 i (mem_univ i) _ (IsConvexMeasureExistsPred82 i l)) rfl
    refine ⟨y, (core_arithmetic_iff_lem_484 y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (IsConvexMeasureExistsPred82 j l)
    rw [core_arithmetic_eq_lem_14204 hj (ho j l)] at this
    exact core_arithmetic_iff_lem_216.1 this l rfl
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => IsCoreArithmeticEqPred10 a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (sum_eq_lem_436 a') (K := L)
    (core_arithmetic_mem_lem_196 (CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) ?_) (prod_mem_lem_132 _ fun i _ => prod_mem_lem_132 _ fun z _ =>
      (core_arithmetic_exists_lem_1338 (B := B i z)).convex_measure_mem_lem_12)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = IsCoreArithmeticEqPred10 a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [core_arithmetic_exists_lem_1368, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (core_arithmetic_eq_lem_17920 a).T (i, ω) x = 0 from by_contra fun h0 => hx (core_arithmetic_exists_lem_738 h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (sum_eq_lem_628 y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (sum_eq_lem_628 y').ge)

theorem core_arithmetic_eq_lem_24836 {a a' : ι → TensorLiouvilleTellNs A} (h : ∀ i, (a i).TensorLiouvilleNs146 (a' i)) : (core_arithmetic_eq_lem_17920 a).TensorLiouvilleNs146 (core_arithmetic_eq_lem_17920 a') := by
  exact (core_arithmetic_eq_lem_9020 (fun _ => CoreArithmeticNs24.core_arithmetic_eq_lem_114) h).lift core_arithmetic_eq_lem_17920 fun _ _ hs => core_arithmetic_iff_lem_448.2
    ⟨abs_eq_lem_1000 fun i => (core_arithmetic_iff_lem_448.1 (hs i)).1,
      core_arithmetic_prop_lem_2932 (fun i => (core_arithmetic_iff_lem_448.1 (hs i)).1) fun i => (core_arithmetic_iff_lem_448.1 (hs i)).2⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
