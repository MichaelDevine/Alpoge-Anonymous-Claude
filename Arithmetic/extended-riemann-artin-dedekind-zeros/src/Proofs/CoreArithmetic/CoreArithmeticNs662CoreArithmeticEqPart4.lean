module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs662CombinatoricsGraphIffPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset matrixDef_658} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_eq_of_inj_lem_46 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties I j => absDef_214 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [absDef_214] at h1 h2
  rw [h1.1, h2.1, CMFieldProperties.inj_le_lem_50 h1.2]

def coreArithmeticDef_950 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) : CoreArithmeticCatNs (CombinatoricsGraphStruct42 E) where
  U := ρ × κ × CMFieldProperties I j
  X := AbsStruct24 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := absDef_214 s I E j u.1 u.2.1 u.2.2
  inj := core_arithmetic_eq_of_inj_lem_46 s I E j

theorem core_arithmetic_eq_lem_25142 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) :
    (coreArithmeticDef_950 s I E j).val φ (.inl false) (absDef_148 s I E j (.inl false)) =
      φ.IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j) := by
  unfold CoreArithmeticCatNs.val
  congr 1
  · funext z
    simp only [CoreArithmeticCatNs.sum_iff_lem_44, coreArithmeticDef_950, absDef_114]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [absDef_148]

def matrixDef_456 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (v : Matrix ρ κ ℤ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (I : Finset matrixDef_658) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0) : CoreArithmeticNs104 ρ κ E :=
  ⟨φ, v, coreArithmeticDef_950 s' I E j, absDef_148 s' I E j (.inl false), h⟩

theorem core_arithmetic_eq_lem_21440 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0) :
    φ.IsAbsExistsPred88 (absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j) (absDef_148 (s.core_arithmetic_prop_lem_8 s') I E j) =
      (matrixDef_456 φ s.v s' I j h).coreArithmeticDef_44 (absDef_378 s.x I E j) fun i => s.β i - integralDef_22 (s.x i) I j := by
  obtain ⟨h_step_hyp_41136⟩ := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  rw [← core_arithmetic_eq_lem_25142, CoreArithmeticNs104.coreArithmeticDef_44]
  refine (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 φ (.inl false) (N := coreArithmeticDef_950 (s.core_arithmetic_prop_lem_8 s') I E j)
    (N' := (matrixDef_456 φ s.v s' I j h).core_arithmetic_eq_lem_23790 (absDef_378 s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [coreArithmeticDef_950, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [coreArithmeticDef_950, CoreArithmeticNs104.core_arithmetic_eq_lem_23790, matrixDef_456, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [CoreArithmeticNs104.core_arithmetic_eq_lem_23790]
      rw [CoreArithmeticNs104.core_arithmetic_iff_lem_358]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [coreArithmeticDef_950, absDef_214, IsArtinGaloisLtPred2, CMFieldProperties.inj_le_lem_50.eq_iff]
      · simp only [coreArithmeticDef_950, absDef_214, IsArtinGaloisLtPred2, polynomialRingsDef_34, absDef_378, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [coreArithmeticDef_950, CoreArithmeticNs104.core_arithmetic_eq_lem_23790, CoreArithmeticNs104.IsCardAbsSumLePred2, matrixDef_456, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, h_step_hyp_41136), by simpa [CoreArithmeticNs104.core_arithmetic_eq_lem_23790, matrixDef_456] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [CoreArithmeticNs104.core_arithmetic_eq_lem_23790, CoreArithmeticNs104.wt, CoreArithmeticNs104.IsCardAbsSumLePred2, IsArtinGaloisLtPred2, coreArithmeticDef_950, absDef_214, absDef_148, matrixDef_456, WittSubspaceNs1120.core_arithmetic_prop_lem_8,
        WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]

theorem tendsto_eq_lem_114 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (absDef_16 p.2 * (p.2 + 1)) + K' / p.1)
      core_arithmetic_prop_lem_2590 (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => absDef_16 j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, absDef_16, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (absDef_16 j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem core_arithmetic_eventually_lem_32 (j₀ : ℕ) : ∀ᶠ p in core_arithmetic_prop_lem_2590, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold core_arithmetic_prop_lem_2590
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
