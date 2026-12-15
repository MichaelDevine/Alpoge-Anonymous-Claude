module

public import Proofs.CoreArithmetic.TensorLiouvilleTellNsEmbCoreArithmeticEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 (a : CoreArithmeticNs3752) (c : ℝ) (x) : (a.up c).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + c := (add_assoc _ _ _).symm

theorem CoreArithmeticNs3752.TensorLiouvilleNs146.up {a b : CoreArithmeticNs3752} (h : a.TensorLiouvilleNs146 b) (c : ℝ) : (a.up c).TensorLiouvilleNs146 (b.up c) :=
  Relation.ReflTransGen.lift (CoreArithmeticNs3752.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.core_arithmetic_eq_lem_6570 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.core_arithmetic_eq_lem_6570 c x').symm)⟩) _ _ h

theorem CoreArithmeticNs3752.core_arithmetic_eq_lem_8274 (G : ℝ) (a : CoreArithmeticNs3752) (wt : ∀ v, a.X v → ℝ) (polynomial_rings_lt_lem_158 : ℝ) (h : ∀ x, (a.core_arithmetic_mem_lem_676 a.y wt polynomial_rings_lt_lem_158).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x) :
    (a.core_arithmetic_mem_lem_676 a.y wt polynomial_rings_lt_lem_158).ex F G = a.ex F G :=
  CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G
    (CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem CoreArithmeticNs3752.exp_eq_zero_lem_4 (G : ℝ) (a : CoreArithmeticNs3752) (c : EuclideanPlaneR2) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.combinatorics_graph_eq_lem_92 F h c)).trans
      (ite_eq_right h).symm)

theorem CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_184 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (G : ℝ) (a : CoreArithmeticNs3752) : a.ex F' G = a.matrix_lt_lem.ex F G := by
  rw [CoreArithmeticNs3752.ex, CoreArithmeticNs3752.combinatorics_graph_eq_lem_1622 h]
  rfl

theorem CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 (G : ℝ) {a : CoreArithmeticNs3752} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def TensorLiouvilleTellNs.shift (e : TensorLiouvilleTellNs A) (p : EuclideanPlaneR2) : TensorLiouvilleTellNs A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem TensorLiouvilleTellNs.Loc.shift {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (p : EuclideanPlaneR2) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, core_arithmetic_mem_lem_1260 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem core_arithmetic_eq_lem_524 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).witt_subspace_eq_lem_40 z = t.witt_subspace_eq_lem_40 (fun l => z (.inl l)) + u.witt_subspace_eq_lem_40 fun l => z (.inr l) := TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 t u z

private theorem core_arithmetic_eq_lem_5382 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).T z = (((t.shift !₂[0, s]).mul u).matrix_linear_prop_of_mvpoly_poly_lem_16 fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem core_arithmetic_prop_lem_3928 {s : ℝ} {t t' : TensorLiouvilleTellNs B} {u u' : TensorLiouvilleTellNs A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).CoreArithmeticNs24 (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').matrix_linear_prop_of_mvpoly_poly_lem_16 fun _ : Unit => Function.uncurry k
  exact CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 hK (fun x => (core_arithmetic_eq_lem_5382 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (core_arithmetic_eq_lem_5382 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((core_arithmetic_eq_lem_5382 s t' u' k x').symm.trans_ne h₀)

theorem core_arithmetic_prop_lem_730 {s : ℝ} {t t' : TensorLiouvilleTellNs B} {u u' : TensorLiouvilleTellNs A} (h : t.TensorLiouvilleNs146 t') (h' : u.TensorLiouvilleNs146 u') (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).TensorLiouvilleNs146 (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k) :=
  CoreArithmeticNs3752.TensorLiouvilleNs146.trans (Relation.ReflTransGen.lift (core_arithmetic_eq_of_matrix_zmod_lem s · u k)
      (fun _ _ h => core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_iff_lem_448.1 h).2 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 u) k) _ _ h)
    (Relation.ReflTransGen.lift (core_arithmetic_eq_of_matrix_zmod_lem s t' · k)
      (fun _ _ h => core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t') (TensorLiouvilleTellNs.core_arithmetic_iff_lem_448.1 h).2 k) _ _ h')

theorem core_arithmetic_eq_of_sum_lem_50 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    core_arithmetic_eq_of_matrix_zmod_lem s (t.tensorLiouvilleDef_10 φ) (u.tensorLiouvilleDef_10 ψ) k' = core_arithmetic_eq_of_matrix_zmod_lem s t u k := by
  refine congrArg (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem core_arithmetic_eq_lem_16424 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    core_arithmetic_eq_of_matrix_zmod_lem s t u k = core_arithmetic_eq_of_matrix_zmod_lem s t (u.matrix_linear_prop_of_mvpoly_poly_lem_16 k) fun β β' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = β') := by
  refine congrArg (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_lem_2386 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem core_arithmetic_prop_lem_880 {s : ℝ} (t : TensorLiouvilleTellNs B) {u : TensorLiouvilleTellNs A} {u' : TensorLiouvilleTellNs A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.matrix_linear_prop_of_mvpoly_poly_lem_16 k).Loc (u'.matrix_linear_prop_of_mvpoly_poly_lem_16 k')) : (core_arithmetic_eq_of_matrix_zmod_lem s t u k).CoreArithmeticNs24 (core_arithmetic_eq_of_matrix_zmod_lem s t u' k') := by
  rw [core_arithmetic_eq_lem_16424 s t u, core_arithmetic_eq_lem_16424 s t u']
  exact core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.Loc.core_arithmetic_eq_lem_114 t) h _

theorem core_arithmetic_eq_lem_10072 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (c c' : ℝ) :
    core_arithmetic_eq_of_matrix_zmod_lem s (t.up c) (u.up c') k = (core_arithmetic_eq_of_matrix_zmod_lem s t u k).up (c + c') :=
  congrArg ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).core_arithmetic_mem_lem_676 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).y (core_arithmetic_eq_of_matrix_zmod_lem s t u k).wt) (add_add_add_comm ..)

theorem core_arithmetic_eq_lem_1312 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (c : ℚ) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => c * k β α).TensorLiouvilleNs146 (core_arithmetic_eq_of_matrix_zmod_lem s t u k) := by
  refine (core_arithmetic_prop_lem_880 t (TensorLiouvilleTellNs.Loc.core_arithmetic_prop_lem_3004 (e := u.matrix_linear_prop_of_mvpoly_poly_lem_16 fun β α => c * k β α) (e' := u.matrix_linear_prop_of_mvpoly_poly_lem_16 k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (core_arithmetic_mem_lem_828 c) (fun β x => ?_) fun _ _ _ => le_rfl)).IsAbsExistsPred156
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem core_arithmetic_eq_lem_5954 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (p q : EuclideanPlaneR2)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).shift p).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem (-s) u t fun α β => k β α).shift q) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((core_arithmetic_eq_lem_524 s t u k z).trans (Eq.symm ((core_arithmetic_eq_lem_524 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem core_arithmetic_eq_lem_21428 (G s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G = (core_arithmetic_eq_of_matrix_zmod_lem (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : EuclideanPlaneR2) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : EuclideanPlaneR2) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := core_arithmetic_eq_lem_5954 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem_4 F G _ 0, CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G (core_arithmetic_eq_lem_5954 s t u k _ _ h h') h₂, CoreArithmeticNs3752.exp_eq_zero_lem_4]

theorem core_arithmetic_eq_lem_15686 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).matrix_lt_lem = core_arithmetic_eq_of_matrix_zmod_lem (-s) t.matrix_lt_lem u.matrix_lt_lem k := by
  refine congrArg (fun y => (core_arithmetic_eq_of_matrix_zmod_lem s t u k).core_arithmetic_mem_lem_676 y (core_arithmetic_eq_of_matrix_zmod_lem s t u k).wt (core_arithmetic_eq_of_matrix_zmod_lem s t u k).polynomial_rings_lt_lem_158) (funext ?_)
  rintro (l | l)
  · change coreArithmeticDef_1164 (t.d l + !₂[0, s]) = coreArithmeticDef_1164 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [coreArithmeticDef_1164, add_comm]
  · rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction
