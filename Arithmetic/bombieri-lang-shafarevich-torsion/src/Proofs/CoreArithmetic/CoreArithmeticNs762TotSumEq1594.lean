module

public import Proofs.CoreArithmetic.CoreArithmeticNs3798Matrix316

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762

section tot
variable (a : CoreArithmeticNs3752) {M : Type} [Fintype M] (v₀ : a.V)

theorem sum_eq_lem_1594 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (z) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 fun v => z (.inl v) := by
  have : (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.polynomial_rings_lt_lem_158 :=
    congrArg (· + a.polynomial_rings_lt_lem_158) (Fintype.sum_sum_type _)
  simpa [CoreArithmeticNs3752.witt_subspace_eq_lem_40] using this

theorem sum_eq_lem_1388 (g : a.X v₀ → ℝ) (x) : (a.coreArithmeticDef_2944 v₀ g).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + g (x v₀) := by
  have : (a.coreArithmeticDef_2944 v₀ g).witt_subspace_eq_lem_40 x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.polynomial_rings_lt_lem_158 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  ring

theorem sum_eq_lem_484 (c : a.X v₀ → M) (Y : M → CoreArithmeticNs3752) (z) : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z =
    a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).polynomial_rings_lt_lem_158 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).polynomial_rings_lt_lem_158 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.polynomial_rings_lt_lem_158 := by
    refine (congrArg (· + a.polynomial_rings_lt_lem_158) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  ring
end tot

def triv : CoreArithmeticNs3752 := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (V := Empty) Unit Empty.elim

theorem core_arithmetic_ne_zero_lem_30 (x) : triv.T x = 1 := by simp [triv, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]

theorem core_arithmetic_ne_zero_lem_394 : triv.T ≠ 0 := fun h => one_ne_zero ((core_arithmetic_ne_zero_lem_30 fun u : Empty => u.elim).symm.trans (congrFun h _))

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

def IsCoreArithmeticPropPred26 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v := Sum.rec (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) β

def IsCoreArithmeticPropPred28 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.coreArithmeticDef_2640 h h).X v)) :
    ∀ v, (val_iff_lem_392 P Z h s).X v :=
  Sum.rec (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem abs_exists_lem_174 (x : ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v) : ∃ a b k y β, x = IsCoreArithmeticPropPred26 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.coreArithmeticDef_2274 l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem abs_exists_lem_82 (x : ∀ v, (val_iff_lem_392 P Z h s).X v) : ∃ a b k x' y, x = IsCoreArithmeticPropPred28 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.coreArithmeticDef_2274 l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def IsCoreArithmeticPropPred (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.coreArithmeticDef_2640 h h).X v) :=
  CoreArithmeticNs2748.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def IsCoreArithmeticEqPred2496 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (IsCoreArithmeticEqPred2612 P Z h s).X v) : ∀ v, (val_iff_lem_392 P Z h s).X v :=
  IsCoreArithmeticPropPred28 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (IsCoreArithmeticEqPred2496 (fun l => x (.inl (.coreArithmeticDef_2274 l))) fun l => x (.inr l))
    (IsCoreArithmeticPropPred P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.coreArithmeticDef_2274 l))) fun l => x (.inr l))

theorem core_arithmetic_eq_lem_15238 (a b k x β) : split P Z h s (IsCoreArithmeticPropPred26 P Z h s a b k x β) =
    IsCoreArithmeticPropPred28 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (IsCoreArithmeticEqPred2496 x β) (IsCoreArithmeticPropPred P Z h a b x β) := rfl

theorem abs_eq_lem_1218 : Loc (IsCoreArithmeticEqPred2612 P Z h s) (val_iff_lem_392 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.coreArithmeticDef_2274 l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.coreArithmeticDef_2274 l)) rfl)

theorem inj_eq_lem_466 : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := abs_exists_lem_174 P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := abs_exists_lem_174 P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have mvpoly_poly_eq_lem_1986 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have polynomial_rings_eq_lem_4406 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have polynomial_rings_eq_lem_3516 : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have linear_recurrence_eq_lem_486 : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.coreArithmeticDef_2274 l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .coreArithmeticDef_2274 l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [linear_recurrence_eq_lem_486]

open Classical in
theorem core_arithmetic_eq_lem_23866 (a b k x β) : (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.matrixDef_316 K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem core_arithmetic_prop_lem_1356 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x' v)) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) true (computable_abs_exists_lem P h true).T (fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  core_arithmetic_eq_lem_21938 (X := fun m => (computable_abs_exists_lem P h m).X) (i := true) (x := CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem core_arithmetic_prop_lem_2276 {a b k x y} (hy : ∀ v, y v = none) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) false (computable_abs_exists_lem P h false).T (fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p)) = 1 :=
  (core_arithmetic_eq_lem_21938 (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (core_arithmetic_ne_zero_lem_30 _)

theorem core_arithmetic_eq_lem_16340 (a b k x y) : (val_iff_lem_392 P Z h s).T (IsCoreArithmeticPropPred28 P Z h s a b k x y) = (core_arithmetic_eq_lem_10314 H K ⊞ Z).T a b k x *
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun m => (computable_abs_exists_lem P h m).X) a.isLeft (computable_abs_exists_lem P h a.isLeft).T fun p => IsCoreArithmeticPropPred28 P Z h s a b k x y (.inr p) :=
  rfl

theorem core_arithmetic_exists_lem_552 {a b k x y} (hx : (val_iff_lem_392 P Z h s).T (IsCoreArithmeticPropPred28 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [core_arithmetic_eq_lem_16340] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := tensor_liouville_exists_lem_68 (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem core_arithmetic_eq_lem_6796 (a b k' k x) : split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    IsCoreArithmeticPropPred28 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 a b k' x v) := by
  rw [core_arithmetic_eq_lem_15238]
  congr 1
  funext v
  cases v <;> rfl

theorem core_arithmetic_eq_lem_25458 (a b k x) : split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    IsCoreArithmeticPropPred28 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [core_arithmetic_eq_lem_15238]
  congr 1
  funext v
  cases v <;> rfl

theorem core_arithmetic_exists_lem_1042 (x) (hx : (val_iff_lem_392 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := abs_exists_lem_82 P Z h s x
  rcases core_arithmetic_exists_lem_552 P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [core_arithmetic_eq_lem_6796, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [core_arithmetic_eq_lem_25458, funext hy]⟩

theorem core_arithmetic_exists_lem_478 (x) (hx : (IsCoreArithmeticEqPred2612 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := abs_exists_lem_174 P Z h s x
  rw [core_arithmetic_eq_lem_23866] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem core_arithmetic_eq_lem_16078 (a b k' k x) : (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (val_iff_lem_392 P Z h s).T (split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [core_arithmetic_eq_lem_6796, core_arithmetic_eq_lem_16340, core_arithmetic_eq_lem_23866]
  exact Eq.trans (by simp) (congrArg _ (core_arithmetic_prop_lem_1356 P Z h s fun _ => rfl).symm)

theorem core_arithmetic_eq_lem_9752 (a b k x) : (IsCoreArithmeticEqPred2612 P Z h s).T (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (val_iff_lem_392 P Z h s).T (split P Z h s (IsCoreArithmeticPropPred26 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [core_arithmetic_eq_lem_25458, core_arithmetic_eq_lem_16340, core_arithmetic_eq_lem_23866]
  exact Eq.trans (by simp) (congrArg _ (core_arithmetic_prop_lem_2276 P Z h s fun _ => rfl).symm)

theorem abs_eq_zero_lem_24 (x) : (IsCoreArithmeticEqPred2612 P Z h s).T x = (val_iff_lem_392 P Z h s).T (split P Z h s x) := by
  by_cases h1 : (IsCoreArithmeticEqPred2612 P Z h s).T x = 0
  · by_contra coeff_ne_zero_of_val_lem
    rcases core_arithmetic_exists_lem_1042 P Z h s _ fun h2 => coeff_ne_zero_of_val_lem (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact coeff_ne_zero_of_val_lem (inj_eq_lem_466 P Z h s e ▸ core_arithmetic_eq_lem_16078 P Z h s a b k' k y)
    · exact coeff_ne_zero_of_val_lem (inj_eq_lem_466 P Z h s e ▸ core_arithmetic_eq_lem_9752 P Z h s a b k y)
  · rcases core_arithmetic_exists_lem_478 P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [core_arithmetic_eq_lem_16078 P Z h s a b k' k y, core_arithmetic_eq_lem_9752 P Z h s a b k y]

theorem sum_eq_lem_2238 (a b k x y) : (val_iff_lem_392 P Z h s).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred28 P Z h s a b k x y) =
    (core_arithmetic_eq_lem_10314 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.coreArithmeticDef_2640 h h).wt v) := by
  have h0 : ∀ m, (computable_abs_exists_lem P h m).polynomial_rings_lt_lem_158 = 0 := by rintro (_ | _) <;> rfl
  refine (sum_eq_lem_484 _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← sum_eq_lem_758 (core_arithmetic_eq_lem_10314 H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem abs_eq_lem_804 (x) (hx : (IsCoreArithmeticEqPred2612 P Z h s).T x ≠ 0) : (IsCoreArithmeticEqPred2612 P Z h s).witt_subspace_eq_lem_40 x = (val_iff_lem_392 P Z h s).witt_subspace_eq_lem_40 (split P Z h s x) := by
  refine (sum_eq_lem_1594 _ _ _ _ _).trans ?_
  rcases core_arithmetic_exists_lem_478 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [core_arithmetic_eq_lem_6796, sum_eq_lem_2238]
    refine (sum_eq_lem_758 (P.matrixDef_316 K ⊞ Z) h s _ _ _ _).trans ?_
    have := sum_eq_lem_758 P h h a b k' y
    simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, add_zero] at this
    simp [H.prop_fld_292, this]
  · rw [core_arithmetic_eq_lem_25458, sum_eq_lem_2238]
    refine (sum_eq_lem_758 (P.matrixDef_316 K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem abs_lt_lem_414 : (IsCoreArithmeticEqPred2612 P Z h s).TensorLiouvilleNs146 (val_iff_lem_392 P Z h s) ∧ (val_iff_lem_392 P Z h s).TensorLiouvilleNs146 (IsCoreArithmeticEqPred2612 P Z h s) :=
  tensor_liouville_prop_of_inj_lem (split P Z h s) (abs_eq_lem_1218 P Z h s) (inj_eq_lem_466 P Z h s) (abs_eq_zero_lem_24 P Z h s)
    (fun x hx => by rcases core_arithmetic_exists_lem_1042 P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (abs_eq_lem_804 P Z h s)

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
