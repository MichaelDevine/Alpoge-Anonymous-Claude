module

public import Proofs.ConvexMeasure.CoreArithmeticNs384Sym

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384

variable (F : Flat) {A B ι : Type}

open Classical in
theorem core_arithmetic_eq_lem_6372 [Fintype ι] (E : TensorLiouvilleTellNs B) :
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun _ : ι => E).Loc (E.convexMeasureDef_462 Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.convexMeasureDef_462 (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.convexMeasureDef_462 (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 (fun _ => E) i y := (TensorLiouvilleTellNs.core_arithmetic_iff_lem_484 _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine TensorLiouvilleTellNs.Loc.polynomial_rings_prop_of_matrix_lem (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (core_arithmetic_mem_lem_1082 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, TensorLiouvilleTellNs.sum_eq_lem_436]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_eq_lem_2386 _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prod_lt_lem_8 _ _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun h => funext ?_, ?_⟩)))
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
  · obtain rfl := (core_arithmetic_iff_lem_216.1 h).trans (hφ _ _)
    exact ((TensorLiouvilleTellNs.sum_eq_lem_628 (a := fun _ => E) y).trans (TensorLiouvilleTellNs.core_arithmetic_eq_lem_20164 E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem core_arithmetic_eq_lem_21296 {n : ℕ} (e : Fin (n + 1) → TensorLiouvilleTellNs A) (i : Fin (n + 1)) :
    (TensorLiouvilleTellNs.coreArithmeticDef_34 e).TensorLiouvilleNs146 (((e i).mul (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => e (i.succAbove p))).tensorLiouvilleDef_10 (split i)) := by
  refine (TensorLiouvilleTellNs.Loc.core_arithmetic_prop_lem_3004 (e := TensorLiouvilleTellNs.coreArithmeticDef_34 e) (e' := ((e i).mul (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => e (i.succAbove p))).tensorLiouvilleDef_10 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (core_arithmetic_mem_lem_828 1)
    (fun ω z => ?_) fun _ z _ => ?_).IsAbsExistsPred156 ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 (e i) (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (TensorLiouvilleTellNs.sum_eq_lem_2254 ..)).trans ((TensorLiouvilleTellNs.sum_eq_lem_2254 e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : TensorLiouvilleTellNs A) (n : ℕ) (l : ℝ)

open Classical in
abbrev suppSumDef (i : Fin (n + 1)) : TensorLiouvilleTellNs (Fin (n + 1) → A) := TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c

abbrev coreArithmeticDef_2618 : TensorLiouvilleTellNs (A × (Fin n → A)) := (TensorLiouvilleTellNs.polynomialRingsDef_20 A).mul (TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin n => c)

theorem core_arithmetic_eq_lem_13844 (i : Fin (n + 1)) : (suppSumDef c n i).TensorLiouvilleNs146 ((coreArithmeticDef_2618 c n).tensorLiouvilleDef_10 (split i)) := by
  classical
  have h := core_arithmetic_eq_lem_21296 (fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem core_arithmetic_exists_lem_850 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (suppSumDef c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact core_arithmetic_exists_lem_1190.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : CoreArithmeticNs3752 :=
  poly_exists_lem_16 l (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A) (suppSumDef c n) fun _ _ => 1

theorem matrix_det_ne_zero_lem_4 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (suppSumDef c n 0)).T ≠ 0 := tensor_liouville_ne_zero_lem l (core_arithmetic_exists_lem_850 c n hc 0)
  have h₂ := ((matrix_eq_lem_876 (TensorLiouvilleTellNs.tensor_liouville_eq_lem_774 fun _ : Fin (n + 1) => A).2 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _)).trans
    (matrix_norm_sum_le_lem_6 (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A) (suppSumDef c n) () 0)).matrix_linear_ne_zero_lem_18 h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((tensor_liouville_eq_of_matrix_lem_40 _ _ _ _ z).symm.trans_ne hz)⟩

abbrev coreArithmeticDef_2014 : TensorLiouvilleTellNs (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((coreArithmeticDef_2618 c n).convexMeasureDef_462 Prod.snd Prod.fst fun o : Option (coreArithmeticDef_2618 c n).L => o.elim 0 (coreArithmeticDef_2618 c n).d).tensorLiouvilleDef_10
    fun ω => (ω.1, split ω.1 ω.2)

abbrev coreArithmeticDef_1542 : CoreArithmeticNs3752 := core_arithmetic_eq_of_matrix_zmod_lem l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (coreArithmeticDef_2014 c n) fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α.2)

open Classical in
theorem core_arithmetic_eq_lem_7000 [Fintype ι] [Fintype B] (t : TensorLiouvilleTellNs B) (U : TensorLiouvilleTellNs (ι × B)) :
    (core_arithmetic_eq_of_matrix_zmod_lem l (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).TensorLiouvilleNs146
      (core_arithmetic_eq_of_matrix_zmod_lem l t U fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α.2)) := by
  rw [← core_arithmetic_eq_of_sum_lem_50 l (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_1826 (fun _ : Unit => t) ()) (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 U) _).IsAbsExistsPred156

theorem log_card_prop_lem : (row c n l).TensorLiouvilleNs146
    ((coreArithmeticDef_1542 c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun i : Fin (n + 1) => (coreArithmeticDef_2618 c n).tensorLiouvilleDef_10 (split i)).Loc (coreArithmeticDef_2014 c n) :=
    (core_arithmetic_eq_lem_6372 (coreArithmeticDef_2618 c n)).tensorLiouvilleDef_10 fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (tensor_liouville_prop_of_matrix_lem_8 (fun _ => (TensorLiouvilleTellNs.tensor_liouville_eq_lem_774 fun _ : Fin (n + 1) => A).1) (core_arithmetic_eq_lem_13844 c n) _).trans
    (CoreArithmeticNs3752.TensorLiouvilleNs146.up ((core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 _) h _).IsAbsExistsPred156.trans (core_arithmetic_eq_lem_7000 l _ _)) _)

abbrev coreArithmeticDef_792 : CoreArithmeticNs3752 := (sym c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0).IsTensorLiouvillePropPred4 (M := Fin (n + 1)) (IsConvexMeasureEqPred142 c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0)
  (fun i => i) (coreArithmeticDef_2618 c n).d

theorem core_arithmetic_eq_lem_23334 : (coreArithmeticDef_1542 c n l).TensorLiouvilleNs146 (coreArithmeticDef_792 c n l) := by
  let ψ (z : ∀ v, (coreArithmeticDef_1542 c n l).X v) : ∀ v, (sym c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine tensor_liouville_prop_lem_224 (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (coreArithmeticDef_2618 c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (coreArithmeticDef_2014 c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α.2) * polynomial_rings_prop_of_mvpoly_poly_lem_412 (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (core_arithmetic_eq_zero_lem_368 ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_eq_lem_94, sum_eq_lem_2386]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (core_arithmetic_iff_lem_722 fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((core_arithmetic_lt_lem_154 _).trans (congrArg₂ (· * ·) (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ?_)) (core_arithmetic_eq_lem_16472 _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((core_arithmetic_eq_lem_524 ..).trans ((congrArg₂ (· + ·) (tensor_liouville_exists_lem_4 _) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_20164 ..)).trans ((zero_add _).trans
      ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 ..).trans ((congrArg _ (TensorLiouvilleTellNs.sum_eq_lem_2254 ..)).trans (Eq.symm ?_)))))).le
    exact (CoreArithmeticNs3752.sum_eq_lem_1594 ..).trans (sum_eq_zero_lem_106 _)

variable {c} in
theorem log_card_le_lem_98 [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    (row c n l).IsMatrixDetNeZeroPred8 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0).IsMatrixDetNeZeroPred8 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.norm_le_lem_1004.trans hR
  have h₁ := ((log_card_prop_lem c n l).trans ((core_arithmetic_eq_lem_23334 c n l).up _)).combinatorics_graph_le_lem_76 F (matrix_det_ne_zero_lem_4 c n l hc)
  have h₂ := log_card_le_lem_168 F (M := Fin (n + 1)) (sym c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0) (convex_measure_ne_zero_lem_108 n l 0 hc core_arithmetic_exists_lem_1190)
    (IsConvexMeasureEqPred142 c (TensorLiouvilleTellNs.polynomialRingsDef_20 A) n l 0) (fun i => i) (coreArithmeticDef_2618 c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_lem_1134 v).trans hR)])
  rw [CoreArithmeticNs3752.exp_eq_lem_26, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
