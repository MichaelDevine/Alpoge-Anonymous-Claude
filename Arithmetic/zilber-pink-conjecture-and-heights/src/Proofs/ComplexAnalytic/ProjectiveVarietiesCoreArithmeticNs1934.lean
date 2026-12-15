import Proofs.PolynomialRings.ProjectiveVarietiesMatrixLinearNs100
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem
import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.ProjectiveVarieties
open Matrix Complex MvPolynomial Filter Topology
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.MatrixLinearNs1854.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def CoreArithmeticNs1934 (M : ℕ) (P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) : Set (W g r) := {w | ∃ T, MatrixLinearNs100 w T ∧ eval (OptimalSubvarieties.co M T) P = 0}

theorem MatrixLinearNs100.eq (h1 : coefficientNorm) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138) {w : W g r} {ε : ℝ} (c : ArtinGaloisNs2926 ε w.1) {T T'} (h : MatrixLinearNs100 w T) (h' : MatrixLinearNs100 w T') : T' = T := by
  rw [← ((core_arithmetic_le_lem_1308 g r).1 T h.1).1, ← ((core_arithmetic_le_lem_1308 g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    matrix_linear_eq_lem_4754 h1 h.2.1.1 h'.2.1.1 (matrix_linear_eq_lem_11396 h1 c h.2.1 h'.2.1.2)]

theorem sum_ne_zero_of_abs_lem {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ absDef_574 g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (cont_eventually_lem_22 h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem matrix_linear_eq_lem_4970 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → ArtinGaloisNs1088 (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ absDef_574 g r) :
    AnalyticAt ℂ (fun y => eval (OptimalSubvarieties.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => OptimalSubvarieties.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((mvpoly_poly_eq_lem_1986 g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem mvpoly_poly_iff_lem_116 {𝒯} (b : DetStruct g r M 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ absDef_574 g r,
      arithmeticAction γ.1 T ∈ absDef_574 g r → (eval (OptimalSubvarieties.co M (arithmeticAction γ.1 T)) P' = 0 ↔ eval (OptimalSubvarieties.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← submodule_eq_lem_242 hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem complex_analytic_prop_lem_112 {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : MatrixLinearNs100 (w + a • u) T) (h' : MatrixLinearNs100 (w + b • u) T) (s : ℝ) :
    MatrixLinearNs100 (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have linear_recurrence_eq_lem_486 := k (h.2.2.1.symm.trans h'.2.2.1)
  have linear_recurrence_eq_lem_500 := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, artinGaloisDef_132 (tau_2 T) * (w + c • u).1 = (w + c • u).1 * artinGaloisDef_132 (tau_2 T) ↔
      artinGaloisDef_132 (tau_2 T) * w.1 - w.1 * artinGaloisDef_132 (tau_2 T) + c • (artinGaloisDef_132 (tau_2 T) * u.1 - u.1 * artinGaloisDef_132 (tau_2 T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have linear_recurrence_eq_lem_320 := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [linear_recurrence_eq_lem_320] using (e a).1 h.2.1.2)⟩, by simpa [linear_recurrence_eq_lem_486] using h.2.2.1, by
    simpa [linear_recurrence_eq_lem_500] using h.2.2.2⟩

variable (f : MatrixLinearNs1854.Frame) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (h_step_hyp_13284 : CoreArithmeticNs1418.AbelianHeightsStruct110)
include f core_arithmetic_le_lem_1308 mvpoly_poly_eq_lem_1986 h_step_hyp_13284

theorem complex_analytic_mem_of_mvpoly_poly_lem_4 {P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, ArtinGaloisNs2926 ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ CoreArithmeticNs1934 M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ CoreArithmeticNs1934 M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (artinGaloisDef_1040 g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × ArtinGaloisNs1088 g → ArtinGaloisNs1088 (g + r) := fun p => IsConvexMeasureExistsPred2 p.2 (w + p.1 • u).2.1 (matrixMatrixDef_14 (w + p.1 • u).2.2)
  have h_step_hyp_57142 : Continuous Φ := (core_arithmetic_le_lem_1308 g r).2.2.2.2.2.1.comp (f := fun p : ℝ × ArtinGaloisNs1088 g => (p.2, (w + p.1 • u).2.1,
    matrixMatrixDef_14 (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (matrixDef (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (matrix_linear_exists_lem_198 f.val_fld_5668 b)).inter_right
    (isClosed_eq h_step_hyp_57142.matrix_transpose h_step_hyp_57142)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (matrix_linear_eq_lem_166 (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, h_step_hyp_57142.matrix_elem _ _]))
  refine artin_galois_exists_lem_240 (Z := {s | w + s • u ∈ CoreArithmeticNs1934 M P}) (fun s _ H => ?_) hs h
  refine (absDef_8 h_step_hyp_13284 (.inl ()) (U := {x | matrixDef x ∈ absDef_574 g r}) (f := fun x => eval (OptimalSubvarieties.co M (matrixDef x)) P) (abs_eq_lem_976 w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ => ⟨_, (polynomial_rings_iff_lem_136 f.val_fld_5668 core_arithmetic_le_lem_1308 w u s' x1).1 (core_arithmetic_le_lem_5742 ▸ core_arithmetic_le_lem_5916), core_arithmetic_le_lem_306⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ absDef_574 g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, IsConvexMeasureExistsPred2]⟩
    exact ⟨matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MatrixLinearNs1282 (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (sum_ne_zero_of_abs_lem m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', tau_2 T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((core_arithmetic_le_lem_1308 g r).1 T h1.1).1
    refine ⟨_, ⟨(s', tau_2 T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).IsMvpolyPolyCardExistsPred10 f.val_fld_5668 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', tau_2 T))ᵀ = Φ (s', tau_2 T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(polynomial_rings_iff_lem_136 f.val_fld_5668 core_arithmetic_le_lem_1308 w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

omit core_arithmetic_le_lem_1308 in
theorem sumDef_198 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (cn : IsMvpolyPolyTotDegEqZeroPred) {R : ℕ} (lv : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) (A : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) {𝒯}
    (b : DetStruct g r M 𝒯) {P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, ArtinGaloisNs2926 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : CoreArithmeticNs1418.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ CoreArithmeticNs1934 M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ CoreArithmeticNs1934 M P := by
  classical
  have core_arithmetic_le_lem_1308 := l.val_fld_1226
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 A
  obtain ⟨Γ, g1, g2⟩ := SchemesCurvesNs32 f l.val_fld_346 core_arithmetic_le_lem_1308 (A.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 ((Nat.le_add_left r g).trans scheme_eq_lem_284.2))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = CoreArithmeticNs1418.absDef_436 (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + CoreArithmeticNs1418.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hR ((CoreArithmeticNs1418.Le.coreArithmeticDef_56 g1).mul fun h =>
    (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by simp) _).trans (CoreArithmeticNs1418.abs_le_lem_1406 98 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 12) hR (by
      rw [Fintype.card_unit]; have := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 12 R; have := CoreArithmeticNs1418.up (k := 12) (le_refl (CoreArithmeticNs1418.E 9 R)); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))))) hQ⟩
  have CoreArithmeticNs1878 : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have CoreArithmeticNs3418 : 0 < Q * Q := Nat.mul_pos CoreArithmeticNs1878 CoreArithmeticNs1878
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h CoreArithmeticNs3418
  have MatrixLinearNs996 : (0 : ℝ) < N := Nat.cast_pos.2 CoreArithmeticNs3418
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg MatrixLinearNs996.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) MatrixLinearNs996.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have linear_recurrence_eq_lem_486 := (c _ (I k hk)).1.IsMvpolyPolyCardExistsPred10 f.val_fld_5668 (t1 k hk).2.1
    have linear_recurrence_eq_lem_500 := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => abs_le_of_matrix_lem_44 (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have linear_recurrence_eq_lem_320 := ((f.val_fld_5668 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at linear_recurrence_eq_lem_500
    refine le_trans ?_ ((add_le_add_right linear_recurrence_eq_lem_500 (Fintype.card (artinGaloisDef_1040 g))).trans (CoreArithmeticNs1418.core_arithmetic_eq_zero_lem_878 hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
    exact le_trans (by linarith! [linear_recurrence_eq_lem_320]) (linear_recurrence_eq_lem_486.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ CoreArithmeticNs1418.core_arithmetic_le_lem_154 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ CoreArithmeticNs1418.core_arithmetic_le_lem_154 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ MatrixLinearNs1276 δ ∧ IsAbsLePred72 (arithmeticAction δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, linear_recurrence_eq_lem_476⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ linear_recurrence_eq_lem_476).2.1
  by_cases inj : Set.InjOn (fun k => arithmeticAction δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (arithmeticAction δ⁻¹.1) e
    rw [matrix_linear_eq_lem_4446 G l i (t1 k (hS k hk).1).1, matrix_linear_eq_lem_4446 G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, complex_analytic_prop_lem_112 (by simpa [div_left_inj' MatrixLinearNs996.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.val_fld_346 core_arithmetic_le_lem_1308 i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := mvpoly_poly_iff_lem_116 b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ absDef_574 g r, ComplexAnalyticNs60 w' u' s T' → ∃ T₀, T' = arithmeticAction δ.1 T₀ ∧ MatrixLinearNs100 (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l i) m
      have e := matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (polynomial_rings_iff_lem_136 f.val_fld_5668 core_arithmetic_le_lem_1308 _ _ s m).1 q)⟩
  choose! κ h_mem_hyp_2270 h_le_hyp_9606 using fun p (hp : p ∈ S.image fun k => arithmeticAction δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, -, ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, val_fld_864⟩ := cn g M lv r R scheme_eq_lem_284 R 2 Unit
    {F : MvPolynomial (MatrixLinearNs1282 (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, ComplexAnalyticNs60 w' u' (y (.inl ())) (matrixDef y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 CoreArithmeticNs3418) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (h_mem_hyp_2270 p hp)
      have q := (polynomial_rings_iff_lem_136 f.val_fld_5668 core_arithmetic_le_lem_1308 _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [h_le_hyp_9606 p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, ComplexAnalyticNs60 w' u' (d t ()) (T' t) := fun t ht =>
    abs_eq_lem_976 w' u' (Sum.elim (d t) (matrix_linear_eq_lem_166 (T' t))) fun F a b => (val_fld_864 t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun matrix_linear_le_lem_1950 ()
  have x := I _ (hS _ (h_mem_hyp_2270 p' hp)).1
  have := abs_ne_zero_of_mvpoly_poly_lem_22 (p := fun y => ∃ T₁ ∈ absDef_574 g r, ComplexAnalyticNs60 w' u' y T₁ ∧ eval (OptimalSubvarieties.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (val_fld_864 t ht).1 ()⟩) fun H => matrix_linear_ne_zero_lem_38 (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H matrix_linear_mem_lem_1776
      obtain ⟨T₀, e0, sumDef_200⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, core_arithmetic_le_lem_1694⟩ := back _ _ (r1.2 z matrix_linear_mem_lem_1776) ((show d z () = _ from e.trans d0) ▸ q z matrix_linear_mem_lem_1776)
      rw [← matrix_linear_le_lem_238, e0, e1, MatrixLinearNs100.eq f.val_fld_5668 core_arithmetic_le_lem_1308 (c _ x).1 sumDef_200 core_arithmetic_le_lem_1694])
  refine complex_analytic_mem_of_mvpoly_poly_lem_4 f core_arithmetic_le_lem_1308 mvpoly_poly_eq_lem_1986 h_step_hyp_13284 (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ MatrixLinearNs996.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, sumDef_200⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ MatrixLinearNs996.ne'] at sumDef_200
  exact ⟨_, sumDef_200, (p2 _ sumDef_200.1 m).1 y⟩

end ArtinGaloisNs298.ProjectiveVarieties
