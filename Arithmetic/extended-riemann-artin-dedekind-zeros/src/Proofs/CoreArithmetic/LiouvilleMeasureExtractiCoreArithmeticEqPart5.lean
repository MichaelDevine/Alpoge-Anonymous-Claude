module

public import Proofs.CoreArithmetic.TensorLiouvilleTellNsEmbCoreArithmeticEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 (a : CoreArithmeticNs3752) (c : ℝ) (x) : (a.up c).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + c := by
  exact (add_assoc _ _ _).symm

theorem CoreArithmeticNs3752.TensorLiouvilleNs146.up {a b : CoreArithmeticNs3752} (h : a.TensorLiouvilleNs146 b) (c : ℝ) : (a.up c).TensorLiouvilleNs146 (b.up c) :=
  Relation.ReflTransGen.lift (fun a : CoreArithmeticNs3752 => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [CoreArithmeticNs3752.core_arithmetic_eq_lem_6570, CoreArithmeticNs3752.core_arithmetic_eq_lem_6570]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem CoreArithmeticNs3752.core_arithmetic_eq_lem_8274 (G : ℝ) (a : CoreArithmeticNs3752) (wt : ∀ v, a.X v → ℝ) (polynomial_rings_lt_lem_158 : ℝ)
    (h : ∀ x, (a.core_arithmetic_mem_lem_676 a.y wt polynomial_rings_lt_lem_158).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x) : (a.core_arithmetic_mem_lem_676 a.y wt polynomial_rings_lt_lem_158).ex F G = a.ex F G :=
  core_arithmetic_eq_zero_lem_432 F G
    (TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [core_arithmetic_mem_lem_676])
      fun x _ => (h x).le)
    (TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [core_arithmetic_mem_lem_676])
      fun x _ => (h x).ge)

theorem CoreArithmeticNs3752.exp_eq_zero_lem_4 (G : ℝ) (a : CoreArithmeticNs3752) (c : EuclideanPlaneR2) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [combinatorics_graph_eq_lem_92 F a h]

theorem CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_184 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (G : ℝ) (a : CoreArithmeticNs3752) :
    a.ex F' G = a.matrix_lt_lem.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [combinatorics_graph_eq_lem_1622 h a]

theorem CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 (G : ℝ) {a : CoreArithmeticNs3752} (h : a.T = 0) : a.ex F G = 0 :=
  exp_ne_zero_lem_16 F G h

def TensorLiouvilleTellNs.shift (e : TensorLiouvilleTellNs A) (p : EuclideanPlaneR2) : TensorLiouvilleTellNs A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem TensorLiouvilleTellNs.Loc.shift {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (p : EuclideanPlaneR2) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, core_arithmetic_mem_lem_1260 hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem core_arithmetic_eq_lem_524 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).witt_subspace_eq_lem_40 z = t.witt_subspace_eq_lem_40 (fun l => z (.inl l)) + u.witt_subspace_eq_lem_40 fun l => z (.inr l) :=
  TensorLiouvilleTellNs.core_arithmetic_eq_lem_25208 t u z

private theorem core_arithmetic_eq_lem_5382 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (z) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).T z =
      (((t.shift !₂[0, s]).mul u).matrix_linear_prop_of_mvpoly_poly_lem_16 fun _ : Unit => Function.uncurry k).T () z := by
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_16, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem core_arithmetic_prop_lem_3928 {s : ℝ} {t t' : TensorLiouvilleTellNs B} {u u' : TensorLiouvilleTellNs A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (core_arithmetic_eq_of_matrix_zmod_lem s t u k).CoreArithmeticNs24 (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').matrix_linear_prop_of_mvpoly_poly_lem_16 fun _ : Unit => Function.uncurry k
  exact CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 hK (fun x => by simp only [core_arithmetic_eq_lem_5382]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [core_arithmetic_eq_lem_5382] using h0)

theorem core_arithmetic_prop_lem_730 {s : ℝ} {t t' : TensorLiouvilleTellNs B} {u u' : TensorLiouvilleTellNs A} (h : t.TensorLiouvilleNs146 t') (h' : u.TensorLiouvilleNs146 u')
    (k : B → A → ℚ) : (core_arithmetic_eq_of_matrix_zmod_lem s t u k).TensorLiouvilleNs146 (core_arithmetic_eq_of_matrix_zmod_lem s t' u' k) :=
  (Relation.ReflTransGen.lift (core_arithmetic_eq_of_matrix_zmod_lem s · u k)
    (fun _ _ hs => core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_iff_lem_448.1 hs).2 (.core_arithmetic_eq_lem_114 u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (core_arithmetic_eq_of_matrix_zmod_lem s t' · k)
    (fun _ _ hs => core_arithmetic_prop_lem_3928 (.core_arithmetic_eq_lem_114 t') (TensorLiouvilleTellNs.core_arithmetic_iff_lem_448.1 hs).2 k) _ _ h')

theorem core_arithmetic_eq_of_sum_lem_50 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    core_arithmetic_eq_of_matrix_zmod_lem s (t.tensorLiouvilleDef_10 φ) (u.tensorLiouvilleDef_10 ψ) k' = core_arithmetic_eq_of_matrix_zmod_lem s t u k := by
  show (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 _ = (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).T
  congr 1; funext z
  simpa only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.tensorLiouvilleDef_10, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem core_arithmetic_eq_lem_16424 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    core_arithmetic_eq_of_matrix_zmod_lem s t u k = core_arithmetic_eq_of_matrix_zmod_lem s t (u.matrix_linear_prop_of_mvpoly_poly_lem_16 k) fun β β' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = β') := by
  show (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).T = (core_arithmetic_eq_of_matrix_zmod_lem s t u k).IsCoreArithmeticEqPred1516 _
  congr 1; funext z
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_assoc, sum_eq_lem_2386]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem core_arithmetic_prop_lem_880 {s : ℝ} (t : TensorLiouvilleTellNs B) {u : TensorLiouvilleTellNs A} {u' : TensorLiouvilleTellNs A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.matrix_linear_prop_of_mvpoly_poly_lem_16 k).Loc (u'.matrix_linear_prop_of_mvpoly_poly_lem_16 k')) : (core_arithmetic_eq_of_matrix_zmod_lem s t u k).CoreArithmeticNs24 (core_arithmetic_eq_of_matrix_zmod_lem s t u' k') := by
  rw [core_arithmetic_eq_lem_16424 s t u k, core_arithmetic_eq_lem_16424 s t u' k']; exact core_arithmetic_prop_lem_3928 (.core_arithmetic_eq_lem_114 t) h _

theorem core_arithmetic_eq_lem_10072 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (c c' : ℝ) :
    core_arithmetic_eq_of_matrix_zmod_lem s (t.up c) (u.up c') k = (core_arithmetic_eq_of_matrix_zmod_lem s t u k).up (c + c') := by
  simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.up, CoreArithmeticNs3752.up]; congr 1; ring

theorem core_arithmetic_eq_lem_1312 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (c : ℚ) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => c * k β α).TensorLiouvilleNs146 (core_arithmetic_eq_of_matrix_zmod_lem s t u k) :=
  CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 <| core_arithmetic_prop_lem_880 t <| TensorLiouvilleTellNs.Loc.core_arithmetic_prop_lem_3004 id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (core_arithmetic_mem_lem_828 c) (fun _ _ => by simp only [TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem core_arithmetic_eq_lem_5954 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (p q : EuclideanPlaneR2)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).shift p).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem (-s) u t fun α β => k β α).shift q) := by
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, core_arithmetic_eq_of_matrix_zmod_lem, h', add_assoc]
    · simp [CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, core_arithmetic_eq_of_matrix_zmod_lem, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [CoreArithmeticNs3752.shift, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, core_arithmetic_eq_of_matrix_zmod_lem, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (core_arithmetic_eq_lem_524 (-s) u t (fun α β => k β α) _).symm)
    exact (core_arithmetic_eq_lem_524 s t u k z).trans (add_comm _ _)

theorem core_arithmetic_eq_lem_21428 (G s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).ex F G = (core_arithmetic_eq_of_matrix_zmod_lem (-s) u t fun α β => k β α).ex F G := by
  have h₁ := core_arithmetic_eq_lem_5954 s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := core_arithmetic_eq_lem_5954 (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem_4 F G (core_arithmetic_eq_of_matrix_zmod_lem s t u k) 0,
    ← CoreArithmeticNs3752.exp_eq_zero_lem_4 F G (core_arithmetic_eq_of_matrix_zmod_lem (-s) u t fun α β => k β α) !₂[0, s]]
  exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G h₁ h₂

theorem core_arithmetic_eq_lem_15686 (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t u k).matrix_lt_lem = core_arithmetic_eq_of_matrix_zmod_lem (-s) t.matrix_lt_lem u.matrix_lt_lem k := by
  simp only [CoreArithmeticNs3752.matrix_lt_lem, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.matrix_lt_lem]; congr 1; funext v
  rcases v with l | l <;> simp [coreArithmeticDef_1164]
  ext i; fin_cases i <;> simp [add_comm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
