module

public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772
public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs1044WittSubspaceEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace PolynomialRingsNs304

attribute [-instance] AddCommGroup.toIntModule

variable {T : Closed2}

def IsCoreArithmeticEqPred10 (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def IsMatrixLtPred30 (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem matrix_linear_eq_lem_11588 (j : Fin k) (y : ι → T.toCoreArithmeticNs170.W) (p : ι × Fin k) :
    arithmeticAction T.toCoreArithmeticNs170.W (IsCoreArithmeticEqPred10 ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [matrix_sum_iff_lem_12]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [IsCoreArithmeticEqPred10, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.toCoreArithmeticNs170.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [IsCoreArithmeticEqPred10, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.toCoreArithmeticNs170.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [IsCoreArithmeticEqPred10, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.toCoreArithmeticNs170.mod.zero_smul _

theorem matrix_linear_lt_lem_112 (n : ℕ) (x : ι × Fin k → T.toCoreArithmeticNs170.W)
    (p : ι × Fin k) : arithmeticAction T.toCoreArithmeticNs170.W (IsMatrixLtPred30 ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single p (fun q _ hq => by
      rw [IsMatrixLtPred30, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.toCoreArithmeticNs170.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), IsMatrixLtPred30,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.toCoreArithmeticNs170.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.toCoreArithmeticNs170.mod.zero_smul _

theorem sum_eq_lem_1180 (x : ι × Fin k → T.toCoreArithmeticNs170.W) :
    ∑ j, arithmeticAction T.toCoreArithmeticNs170.W (IsCoreArithmeticEqPred10 ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [matrix_linear_eq_lem_11588]

omit [Fintype ι] in
theorem matrix_linear_iff_lem_246 (m : Fin k) : low ι m = IsMatrixLtPred30 ι k m := by
  unfold low IsMatrixLtPred30
  congr 1

theorem matrix_linear_iff_lem_6 (J : Fin k → T.Sub ι) (x : ι × Fin k → T.toCoreArithmeticNs170.W) :
    x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6

theorem matrix_linear_eq_lem_1304 (J : Fin k → T.Sub ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 J = Finset.univ.sup fun j => (J j).map (IsCoreArithmeticEqPred10 ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J).1 ≤ (Finset.univ.sup fun j => (J j).map (IsCoreArithmeticEqPred10 ι j)).1
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370]
    intro x hx
    rw [← sum_eq_lem_1180 x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (IsCoreArithmeticEqPred10 ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((matrix_linear_iff_lem_6 J x).1 hx j))
  · show ((J j).map (IsCoreArithmeticEqPred10 ι j)).1 ≤ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (matrix_linear_iff_lem_6 J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (arithmeticAction T.toCoreArithmeticNs170.W (IsCoreArithmeticEqPred10 ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [matrix_linear_eq_lem_11588]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (arithmeticAction T.toCoreArithmeticNs170.W (IsCoreArithmeticEqPred10 ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [matrix_linear_eq_lem_11588, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem matrix_linear_eq_zero_lem_1480 (n : ℕ) (x : ι × Fin k → T.toCoreArithmeticNs170.W) :
    x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show arithmeticAction T.toCoreArithmeticNs170.W (IsMatrixLtPred30 ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toCoreArithmeticNs170.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [matrix_linear_lt_lem_112]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem matrix_linear_iff_lem_892 (m : Fin k) (x : ι × Fin k → T.toCoreArithmeticNs170.W) :
    x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_168 ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show arithmeticAction T.toCoreArithmeticNs170.W (matrixDef_168 ι m) x ∈ (⊥ : Submodule ℤ (ι → T.toCoreArithmeticNs170.W)) ↔ _
  rw [Submodule.mem_bot, matrixDef_168, matrix_linear_eq_lem_7196, funext_iff]
  exact Iff.rfl

theorem matrix_linear_le_lem_978 (S : T.Sub (ι × Fin k)) :
    S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [matrix_linear_eq_zero_lem_1480]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem submodule_iff_lem_92 : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [matrix_linear_eq_zero_lem_1480]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toCoreArithmeticNs170.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem matrix_linear_eq_lem_4492 (m : Fin k) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_168 ι m) (⊥ : T.Sub ι) =
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_168 ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, matrix_linear_eq_zero_lem_1480, matrix_linear_iff_lem_892, matrix_linear_eq_zero_lem_1480]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem matrix_linear_le_lem_2442 (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 J) : S.map (matrixDef_168 ι m) ≤ J m := by
  have hS' : S.1 ≤ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J).1 := hS
  show (S.map (matrixDef_168 ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (matrix_linear_iff_lem_6 J x).1 (hS' hx) m
  rwa [matrixDef_168, matrix_linear_eq_lem_7196]

end PolynomialRingsNs304

open PolynomialRingsNs304

theorem matrix_linear_mem_lem_1050 (T : Closed2) (J : Fin k → T.Sub ι) (matrix_eq_zero_lem_168 : ∀ v, J v ∈ T.C ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 J ∈ T.C (ι × Fin k) := by
  rw [matrix_linear_eq_lem_1304]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.matrix_mem_fld_2 _ _ (matrix_eq_zero_lem_168 j)

theorem sum_le_lem_748 (T : Closed2) (J : Fin k → T.Sub ι) (matrix_eq_zero_lem_168 : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (h_le_hyp_8136 : B ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (low ι m) ⊥).map (matrixDef_168 ι m)) :
    T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 J ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k n) ⊥)
        (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (matrix_linear_le_lem_978 _),
        inf_eq_left.2 (matrix_linear_le_lem_978 _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : CoreArithmeticNs170.Sub.coreArithmeticDef_34 J ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.convex_measure_prop_of_matrix_lem_4 _ _ (matrix_linear_mem_lem_1050 T J matrix_eq_zero_lem_168) _ (T.bot_mem' _)
      have hB' : B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.convex_measure_prop_of_matrix_lem_4 _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥ ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 J ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥ :=
        inf_le_inf_right _ h_le_hyp_8136
      have split := core_arithmetic_eq_of_matrix_lem_782 T hA hB' hle (matrixDef_168 ι m)
      rw [inf_assoc, inf_assoc, matrix_linear_eq_lem_4492] at split
      have h_step_hyp_59764 := hW m
      rw [matrix_linear_iff_lem_246] at h_step_hyp_59764
      have mvpoly_poly_coeff_eq_lem_106 : T.rel ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 J ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥).map (matrixDef_168 ι m))
          ((B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred30 ι k m) ⊥).map (matrixDef_168 ι m)) ≤ T.rel (J m) (W m) :=
        (WittSubspaceNs1044.convex_measure_le_lem_2076 T (matrix_linear_le_lem_2442 J m inf_le_left)).trans
          (WittSubspaceNs1044.convex_measure_le_lem_3936 T h_step_hyp_59764)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add mvpoly_poly_coeff_eq_lem_106 le_rfl)
  have hk := key k le_rfl
  rw [submodule_iff_lem_92, inf_bot_eq, inf_bot_eq, T.convex_measure_eq_zero_lem_766 (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
