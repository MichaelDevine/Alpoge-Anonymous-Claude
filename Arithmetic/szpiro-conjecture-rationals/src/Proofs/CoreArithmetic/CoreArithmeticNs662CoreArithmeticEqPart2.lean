module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs662CombinatoricsGraphIff
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset matrixDef_658} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_eq_of_inj_lem_46 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × CMFieldProperties I j => absDef_214 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from CMFieldProperties.inj_le_lem_50 h2, show r = r' from Sum.inr.inj h3]

def coreArithmeticDef_950 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) : CoreArithmeticCatNs (CombinatoricsGraphStruct42 E) where
  U := ρ × κ × CMFieldProperties I j
  X := AbsStruct24 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := absDef_214 s I E j u.1 u.2.1 u.2.2
  inj := core_arithmetic_eq_of_inj_lem_46 s I E j

theorem core_arithmetic_eq_lem_25142 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) :
    (coreArithmeticDef_950 s I E j).val φ (.inl false) (absDef_148 s I E j (.inl false)) = φ.IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j) := by
  have h1 : (coreArithmeticDef_950 s I E j).sum_iff_lem_44 = absDef_114 s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => core_arithmetic_eq_lem_6280 Iff.rfl
  refine congrArg₂ φ.IsAbsExistsPred88 h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [absDef_148]

def matrixDef_456 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (v : Matrix ρ κ ℤ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (I : Finset matrixDef_658) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0) : CoreArithmeticNs104 ρ κ E :=
  ⟨φ, v, coreArithmeticDef_950 s' I E j, absDef_148 s' I E j (.inl false), h⟩

theorem core_arithmetic_eq_lem_21440 (φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)) (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (coreArithmeticDef_950 s' I E j).c u ≠ 0) :
    φ.IsAbsExistsPred88 (absDef_114 (s.core_arithmetic_prop_lem_8 s') I E j) (absDef_148 (s.core_arithmetic_prop_lem_8 s') I E j) =
      (matrixDef_456 φ s.v s' I j h).coreArithmeticDef_44 (absDef_378 s.x I E j) fun i => s.β i - integralDef_22 (s.x i) I j := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  rw [← core_arithmetic_eq_lem_25142]
  refine (CoreArithmeticCatNs.core_arithmetic_eq_lem_8024 (N := coreArithmeticDef_950 (s.core_arithmetic_prop_lem_8 s') I E j) (N' := (matrixDef_456 φ s.v s' I j h).core_arithmetic_eq_lem_23790 (absDef_378 s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (CoreArithmeticNs104.abs_exists_lem_436 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (CoreArithmeticNs104.core_arithmetic_iff_lem_358 ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [coreArithmeticDef_950, absDef_214, IsArtinGaloisLtPred2]) CMFieldProperties.inj_le_lem_50.eq_iff
      · exact and_congr (by simp [coreArithmeticDef_950, absDef_214, IsArtinGaloisLtPred2]) CMFieldProperties.inj_le_lem_50.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [coreArithmeticDef_950, absDef_214, IsArtinGaloisLtPred2]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [matrixDef_456, coreArithmeticDef_950, absDef_214, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem]
  · rintro (_ | _) <;> rfl

theorem tendsto_eq_lem_114 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (absDef_16 p.2 * (p.2 + 1)) + K' / p.1) core_arithmetic_prop_lem_2590 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => absDef_16 j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [absDef_16, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem core_arithmetic_eventually_lem_32 (j₀ : ℕ) : ∀ᶠ p in core_arithmetic_prop_lem_2590, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
