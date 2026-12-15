module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798Matrix316Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762

section tot
variable (a : CoreArithmeticNs3752) {M : Type} [Fintype M] (v₀ : a.V)

private theorem sum_eq_lem_1594 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2)
    (z) : (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.IsTensorLiouvillePropPred4, Fintype.sum_sum_type]

private theorem sum_eq_lem_484 (c : a.X v₀ → M) (Y : M → CoreArithmeticNs3752)
    (z : ∀ v, (a.coreArithmeticDef_46 v₀ c Y).X v) : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).polynomial_rings_lt_lem_158 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.coreArithmeticDef_46, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : CoreArithmeticNs3752 := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (V := Empty) Unit Empty.elim

theorem core_arithmetic_ne_zero_lem_30 (x) : triv.T x = 1 := by simp [triv, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]

theorem core_arithmetic_ne_zero_lem_394 : triv.T ≠ 0 := fun h => by
  simpa [core_arithmetic_ne_zero_lem_30] using congrFun h fun e => Empty.elim e

namespace CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def core_arithmetic_eq_lem_10314 (H : CoreArithmeticNs2198) (K : Type) [Fintype K] : CoreArithmeticNs3798 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : CoreArithmeticNs3798 H K') (Z : CoreArithmeticNs3798 H K) (h s : ℝ)

def computable_abs_exists_lem : Bool → CoreArithmeticNs3752 := Bool.rec triv (P.coreArithmeticDef_2640 h h)

def val_iff_lem_392 : CoreArithmeticNs3752 := ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s).coreArithmeticDef_46 .o (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s .o) (computable_abs_exists_lem P h)

def IsCoreArithmeticEqPred2612 : CoreArithmeticNs3752 := ((P.matrixDef_316 K ⊞ Z).coreArithmeticDef_2640 h s).IsTensorLiouvillePropPred4 .o (convexMeasureDef_462 (P.matrixDef_316 K) Z h s .o) H.d

def IsCoreArithmeticPropPred26 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v := Sum.rec (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) β

def IsCoreArithmeticPropPred28 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.coreArithmeticDef_2640 h h).X v)) : ∀ v, (val_iff_lem_392 P Z h s).X v :=
  Sum.rec (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem abs_exists_lem_174 (x : ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v) :
    ∃ a b k y β, x = IsCoreArithmeticPropPred26 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.coreArithmeticDef_2274 l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem abs_exists_lem_82 (x : ∀ v, (val_iff_lem_392 P Z h s).X v) : ∃ a b k x' y, x = IsCoreArithmeticPropPred28 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.coreArithmeticDef_2274 l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def IsCoreArithmeticPropPred (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.coreArithmeticDef_2640 h h).X v) :=
  CoreArithmeticNs2748.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def IsCoreArithmeticEqPred2496 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v) : ∀ v, (val_iff_lem_392 P Z h s).X v :=
  IsCoreArithmeticPropPred28 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (IsCoreArithmeticEqPred2496 (fun l => x (.inl (.coreArithmeticDef_2274 l))) fun l => x (.inr l))
    (IsCoreArithmeticPropPred P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.coreArithmeticDef_2274 l))) fun l => x (.inr l))

theorem core_arithmetic_eq_lem_15238 (a b k x β) : split P Z h s (IsCoreArithmeticPropPred26 P Z h s a b k x β) =
    IsCoreArithmeticPropPred28 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (IsCoreArithmeticEqPred2496 x β) (IsCoreArithmeticPropPred P Z h a b x β) :=
  rfl

theorem abs_eq_lem_1218 : Loc (IsCoreArithmeticEqPred2612 P Z h s) (val_iff_lem_392 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.coreArithmeticDef_2274 l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.coreArithmeticDef_2274 l)) rfl)

theorem inj_eq_lem_466 : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := abs_exists_lem_174 P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := abs_exists_lem_174 P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, IsCoreArithmeticEqPred2496 x β l = IsCoreArithmeticEqPred2496 x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.coreArithmeticDef_2274 l)), e (.inr ⟨true, .coreArithmeticDef_2274 l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have h_step_hyp_21112 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [IsCoreArithmeticEqPred2496] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (h_step_hyp_21112 l).1
  obtain rfl : β = β' := funext fun l => (h_step_hyp_21112 l).2
  rfl

open Classical in
theorem core_arithmetic_eq_lem_23866 (a b k x β) : (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.matrixDef_316 K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem core_arithmetic_prop_lem_1356 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x' v)) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) true (computable_abs_exists_lem P h true).T
      (fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (core_arithmetic_eq_lem_21938 (i := true) (x := CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem core_arithmetic_prop_lem_2276 {a b k x y} (hy : ∀ v, y v = none) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) false (computable_abs_exists_lem P h false).T
      (fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p)) = 1 :=
  (core_arithmetic_eq_lem_21938 (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (core_arithmetic_ne_zero_lem_30 _)

theorem core_arithmetic_eq_lem_16340 (a b k x y) : (val_iff_lem_392 P Z h s).T (IsCoreArithmeticPropPred28 P Z h s a b k x y) = (core_arithmetic_eq_lem_10314 H K ⊞ Z).T a b k x *
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) a.isLeft (computable_abs_exists_lem P h a.isLeft).T
      fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p) :=
  rfl

theorem core_arithmetic_exists_lem_552 {a b k x y} (hx : (val_iff_lem_392 P Z h s).T (IsCoreArithmeticPropPred28 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := tensor_liouville_exists_lem_68 h2
    obtain ⟨a', b', k', x'', rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (tensor_liouville_exists_lem_68 h2).1 true v fun e => Bool.noConfusion e⟩

theorem core_arithmetic_eq_lem_6796 (a b k' k x) :
    split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      IsCoreArithmeticPropPred28 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k' x v) := by
  rw [core_arithmetic_eq_lem_15238]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem core_arithmetic_eq_lem_25458 (a b k x) :
    split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      IsCoreArithmeticPropPred28 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [core_arithmetic_eq_lem_15238]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem core_arithmetic_exists_lem_1042 (x) (hx : (val_iff_lem_392 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := abs_exists_lem_82 P Z h s x
  rcases core_arithmetic_exists_lem_552 P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [core_arithmetic_eq_lem_6796, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [core_arithmetic_eq_lem_25458, funext hy]⟩

theorem core_arithmetic_exists_lem_478 (x) (hx : (IsCoreArithmeticEqPred2612 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := abs_exists_lem_174 P Z h s x
  rw [core_arithmetic_eq_lem_23866] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem core_arithmetic_eq_lem_16078 (a b k' k x) :
    (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (val_iff_lem_392 P Z h s).T
        (split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [core_arithmetic_eq_lem_23866, core_arithmetic_eq_lem_6796, core_arithmetic_eq_lem_16340]
  simp [core_arithmetic_prop_lem_1356 P Z h s (y := fun v => some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k' x v)) fun _ => rfl, CoreArithmeticNs3798.add]

theorem core_arithmetic_eq_lem_9752 (a b k x) :
    (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (val_iff_lem_392 P Z h s).T (split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [core_arithmetic_eq_lem_23866, core_arithmetic_eq_lem_25458, core_arithmetic_eq_lem_16340]
  simp [core_arithmetic_prop_lem_2276 P Z h s (y := fun _ => none) fun _ => rfl, CoreArithmeticNs3798.add]

theorem abs_eq_zero_lem_24 (x) : (IsCoreArithmeticEqPred2612 P Z h s).T x = (val_iff_lem_392 P Z h s).T (split P Z h s x) := by
  by_cases hx : (IsCoreArithmeticEqPred2612 P Z h s).T x = 0
  · by_contra coeff_ne_zero_of_val_lem
    rw [hx] at coeff_ne_zero_of_val_lem
    rcases core_arithmetic_exists_lem_1042 P Z h s _ (Ne.symm coeff_ne_zero_of_val_lem) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := inj_eq_lem_466 P Z h s e <;> simp_all [core_arithmetic_eq_lem_16078, core_arithmetic_eq_lem_9752]
  rcases core_arithmetic_exists_lem_478 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [core_arithmetic_eq_lem_16078 P Z h s a b k' k y, core_arithmetic_eq_lem_9752 P Z h s a b k y]

theorem sum_eq_lem_2238 (a b k x y) : (val_iff_lem_392 P Z h s).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred28 P Z h s a b k x y) =
    (core_arithmetic_eq_lem_10314 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.coreArithmeticDef_2640 h h).wt v) := by
  have : IsEmpty (computable_abs_exists_lem P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (computable_abs_exists_lem P h m).polynomial_rings_lt_lem_158 = 0 := fun m => by cases m <;> rfl
  refine (sum_eq_lem_484 ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (computable_abs_exists_lem P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (sum_eq_lem_758 (core_arithmetic_eq_lem_10314 H K ⊞ Z) h s a b k x)

theorem abs_eq_lem_804 (x) (hx : (IsCoreArithmeticEqPred2612 P Z h s).T x ≠ 0) :
    (IsCoreArithmeticEqPred2612 P Z h s).witt_subspace_eq_lem_40 x = (val_iff_lem_392 P Z h s).witt_subspace_eq_lem_40 (split P Z h s x) := by
  rcases core_arithmetic_exists_lem_478 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.coreArithmeticDef_2640 h h).wt v (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (sum_eq_lem_758 P h h a b k' y)
    refine ((sum_eq_lem_1594 ..).trans (sum_eq_lem_758 _ h s _ _ k y)).trans ?_
    rw [core_arithmetic_eq_lem_6796, sum_eq_lem_2238]
    simp [hP, H.prop_fld_292, matrixDef_316, core_arithmetic_eq_lem_10314]
  · refine ((sum_eq_lem_1594 ..).trans (sum_eq_lem_758 _ h s _ _ k y)).trans ?_
    rw [core_arithmetic_eq_lem_25458, sum_eq_lem_2238]
    simp

theorem abs_lt_lem_414 : (IsCoreArithmeticEqPred2612 P Z h s).TensorLiouvilleNs146 (val_iff_lem_392 P Z h s) ∧ (val_iff_lem_392 P Z h s).TensorLiouvilleNs146 (IsCoreArithmeticEqPred2612 P Z h s) :=
  tensor_liouville_prop_of_inj_lem _ (abs_eq_lem_1218 P Z h s) (inj_eq_lem_466 P Z h s) (abs_eq_zero_lem_24 P Z h s)
    (fun x hx => (core_arithmetic_exists_lem_1042 P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (abs_eq_lem_804 P Z h s)

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
