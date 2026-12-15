module

public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticEqPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def coreArithmeticDef_408 (a : ι → TensorLiouvilleTellNs A) : CoreArithmeticNs2198 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  prop_fld_292 _ := rfl

@[reducible] def poly_deriv_ne_zero_lem (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ) : CoreArithmeticNs3798 (coreArithmeticDef_408 a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).polynomial_rings_lt_lem_158

def matrixDef_912 (ρ A : Type) [Fintype A] (c : ℝ) : ρ → TensorLiouvilleTellNs A := fun _ => (TensorLiouvilleTellNs.polynomialRingsDef_20 A).up c

open Classical in
def IsInjEqPred2 (c : ℝ) (k : ρ × A) : ∀ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem inj_eq_lem_32 (c : ℝ) : Function.Injective (IsInjEqPred2 (ρ := ρ) (A := A) c) := by
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [IsInjEqPred2, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem core_arithmetic_eq_lem_10616 (c : ℝ) (k : ρ × A) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).T k (IsInjEqPred2 c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (core_arithmetic_eq_lem_21938 (X := fun r => (matrixDef_912 ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [IsInjEqPred2, hj]
  · intro l
    simp [IsInjEqPred2]
  · simp [matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20]

theorem core_arithmetic_eq_lem_13464 {c : ℝ} {k : ρ × A} {z} (h : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).T k z ≠ 0) :
    z = IsInjEqPred2 c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := tensor_liouville_exists_lem_68 h
    simp [matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem core_arithmetic_eq_zero_lem_98 {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem core_arithmetic_eq_lem_1472 {L O Z K : Type} {X : L → Type} (x : ∀ v, CoreArithmeticNs2748.lin_indep_exists_lem O Z K X v) :
    CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (x .o) (x .z) (x .t) (fun l => x (.coreArithmeticDef_2274 l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → TensorLiouvilleTellNs A) (v : Matrix ρ ι ℚ)

def IsCoreArithmeticEqPred1756 (i : ι) (k : ρ × A) (x : ∀ l, (coreArithmeticDef_408 a).X l) :
    ∀ l, (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).X l :=
  Sum.rec (IsInjEqPred2 c k) (Option.rec i x)

theorem tensor_liouville_eq_of_matrix_lem_40 (i k x) :
    (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).T (IsCoreArithmeticEqPred1756 s c a v i k x) = (poly_deriv_ne_zero_lem a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 (matrixDef_912 ρ A c)).T β (fun l => IsCoreArithmeticEqPred1756 s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (inj_eq_lem_32 c (a₁ := k) (core_arithmetic_eq_lem_13464 h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [core_arithmetic_eq_lem_10616, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ coeff_ne_zero_of_val_lem
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => coeff_ne_zero_of_val_lem (by rw [e])
      simp [this]
    · have : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).T (j, ω) (fun l => IsCoreArithmeticEqPred1756 s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem core_arithmetic_exists_lem_550 (z) (h : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = IsCoreArithmeticEqPred1756 s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := core_arithmetic_eq_lem_13464 (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem log_card_sum_eq_lem (i k x) : (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1756 s c a v i k x) =
    c + ((a i).polynomial_rings_lt_lem_158 + ∑ l, (coreArithmeticDef_408 a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20, IsCoreArithmeticEqPred1756]
  erw [Finset.sum_eq_zero fun p _ => core_arithmetic_eq_zero_lem_98 (IsInjEqPred2 c k (some p))]
  ring

theorem log_exp_card_eq_lem_4 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (poly_deriv_ne_zero_lem a v).ex F s s G := by
  have hi := tensor_liouville_prop_of_inj_lem (a := ((poly_deriv_ne_zero_lem a v).coreArithmeticDef_2640 s s).up (-(s * Real.log (Fintype.card A))))
    (b := poly_exists_lem_16 s (matrixDef_912 ρ A c) a v) (fun x => IsCoreArithmeticEqPred1756 s c a v (x .o) (x .t) fun l => x (.coreArithmeticDef_2274 l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F hi.1 hG) (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F hi.2 hG), CoreArithmeticNs3752.exp_eq_zero_lem]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20, CoreArithmeticNs2198.norm_iff_lem]
        rfl)
      show IsInjEqPred2 c (x₁ .t) l = IsInjEqPred2 c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, CoreArithmeticNs2198.norm_iff_lem])
    · exact hx (.coreArithmeticDef_2274 p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact inj_eq_lem_32 c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (tensor_liouville_eq_of_matrix_lem_40 s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := core_arithmetic_exists_lem_550 s c a v x' hx'
    exact ⟨CoreArithmeticNs2748.IsCoreArithmeticEqPred18 i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = CoreArithmeticNs2748.IsCoreArithmeticEqPred18 i b k y := ⟨_, _, _, _, (core_arithmetic_eq_lem_1472 x).symm⟩
    show _ = (poly_exists_lem_16 s (matrixDef_912 ρ A c) a v).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred1756 s c a v i k y)
    rw [log_card_sum_eq_lem]
    have hu : (((poly_deriv_ne_zero_lem a v).coreArithmeticDef_2640 s s).up (-(s * Real.log (Fintype.card A)))).witt_subspace_eq_lem_40
        (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 i b k y) =
          ((poly_deriv_ne_zero_lem a v).coreArithmeticDef_2640 s s).witt_subspace_eq_lem_40 (CoreArithmeticNs2748.IsCoreArithmeticEqPred18 i b k y) - s * Real.log (Fintype.card A) := by
      simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, CoreArithmeticNs3798.sum_eq_lem_758, hc]
    ring

@[reducible] def coreArithmeticDef_4 : CoreArithmeticNs3798 (coreArithmeticDef_408 a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (poly_deriv_ne_zero_lem a v).T (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).T
  w := Sum.elim (poly_deriv_ne_zero_lem a v).w fun _ => 0

theorem core_arithmetic_eq_lem_22064 : (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).TensorRestricts (coreArithmeticDef_4 a v) :=
  CoreArithmeticNs3798.TensorRestricts.core_arithmetic_prop_lem_984 Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem core_arithmetic_eq_lem_386 : (coreArithmeticDef_4 a v).core_arithmetic_prop_lem_12 .inl = poly_deriv_ne_zero_lem a v := rfl

def IsAbsEqPred14 (ρ : Type) (a : ι → TensorLiouvilleTellNs A) : ι ⊕ ρ → TensorLiouvilleTellNs A := Sum.elim a (matrixDef_912 ρ A 0)

open Classical in
def absDef_398 (o : ι ⊕ ρ × A) (x : ∀ l, (coreArithmeticDef_408 a).X l) : ∀ l, (coreArithmeticDef_408 (IsAbsEqPred14 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem core_arithmetic_prop_lem_1678 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun i => (a i).X) i T x =
      CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun j => (IsAbsEqPred14 ρ a j).X) (.inl i) T (absDef_398 a (.inl i) x) := by
  unfold CoreArithmeticNs3752.coreArithmeticDef_350
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem core_arithmetic_prop_lem_1480 (k : ρ × A) (ω : A) (x) :
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun j => (IsAbsEqPred14 ρ a j).X) (.inr k.1) ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω)
        (absDef_398 a (.inr k) x) =
      if k.2 = ω ∧ x = (coreArithmeticDef_408 a).blank then 1 else 0 := by
  by_cases hx : x = (coreArithmeticDef_408 a).blank
  · subst hx
    refine (core_arithmetic_eq_lem_21938 (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [TensorLiouvilleTellNs.polynomialRingsDef_20]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (tensor_liouville_exists_lem_68 h).1 (.inl i) l Sum.inl_ne_inr)

theorem sum_eq_lem_1766 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (coreArithmeticDef_408 (IsAbsEqPred14 ρ a)).wt l (absDef_398 a o x l) = ∑ l, (coreArithmeticDef_408 a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [absDef_398, IsAbsEqPred14, matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20, core_arithmetic_eq_zero_lem_98]
  rfl

theorem matrix_prop_lem_70 [DecidableEq ρ] (h : ℝ) :
    ((coreArithmeticDef_4 a v).coreArithmeticDef_2640 h s).TensorLiouvilleNs146 ((poly_deriv_ne_zero_lem (IsAbsEqPred14 ρ a) (Matrix.fromCols v 1)).coreArithmeticDef_2640 h s) := by
  refine tensor_liouville_prop_lem_224 (fun x => CoreArithmeticNs2748.IsCoreArithmeticEqPred18 (Sum.map id Prod.fst (x .o)) () (x .t)
    (absDef_398 a (x .o) fun l => x (.coreArithmeticDef_2274 l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.coreArithmeticDef_2274 ⟨j, l⟩) rfl
    · exact congrArg (fun o => absDef_398 a o (fun l => x₁ (.coreArithmeticDef_2274 l)) ⟨.inr r, l⟩)
        (hx .o (by simp [CoreArithmeticNs2198.norm_iff_lem, IsAbsEqPred14, matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = CoreArithmeticNs2748.IsCoreArithmeticEqPred18 o b k y := ⟨_, _, _, _, (core_arithmetic_eq_lem_1472 x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, core_arithmetic_prop_lem_1678 (ρ := ρ)]
      rfl
    · show (CoreArithmeticNs3798.coreArithmeticDef_8 (coreArithmeticDef_408 a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun j => (IsAbsEqPred14 ρ a j).X) (.inr k'.1) ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).T k.2)
            (absDef_398 a (.inr k') y)
      rw [Matrix.one_apply, core_arithmetic_prop_lem_1480]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = CoreArithmeticNs2748.IsCoreArithmeticEqPred18 o b k y := ⟨_, _, _, _, (core_arithmetic_eq_lem_1472 x).symm⟩
    apply le_of_eq
    erw [CoreArithmeticNs3798.sum_eq_lem_758, CoreArithmeticNs3798.sum_eq_lem_758, sum_eq_lem_1766]
    rcases o with i | k'
    · rfl
    · simp [IsAbsEqPred14, matrixDef_912, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20, CoreArithmeticNs2748.IsCoreArithmeticEqPred18]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
