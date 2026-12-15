import Proofs.CoreArithmetic.CombinatoricsGraphNs334CombinatoricsGraphNs832
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsExists526
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLt158
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardLt10

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem core_arithmetic_lt_lem_454 (hM : M ≠ 0) : Finite (CoreArithmeticNs160 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M) ×
    (MatrixLinearNs1568 (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.combinatorics_graph_eq_lem_258 b)⟩)) fun s t e => ?_
  exact CoreArithmeticNs160.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

private theorem norm_eq_lem_56 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b c : MatrixLinearNs1568 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖coreArithmeticDef_2526 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 b) (by positivity), norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 c) (by positivity)⟩

private theorem norm_eq_of_matrix_lem_30 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖s.null Ω b‖ = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 (s.map b))‖ := by
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h.1, norm_mul, norm_mul, (norm_eq_lem_56 hM s b b).1,
    (norm_eq_lem_56 hM s b _).2, one_mul, one_mul]

private theorem norm_eq_lem_128 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (h : MatrixLinearNs1282 Ω) (f : Frame g M) :
    ‖s.sum_eq_lem_32 Ω f‖ = ‖detMatrixDef_2 Ω fun i => IsConvexMeasureExistsPred2 (s.map (f i))‖ ^ 4 := by
  rw [CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_56 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_56 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem matrix_linear_ne_zero_of_matrix_lem {s t : CoreArithmeticNs160 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.CoreArithmeticNs3616 Ω W)
    (ht : t.CoreArithmeticNs3616 Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.sum_eq_lem_32 W = c ^ (4 * abelianHeightsDef_282 g) • n • t.sum_eq_lem_32 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem core_arithmetic_exists_lem_104 (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : AbelianHeightsNs104 (Sym2 (Fin g)) (MatrixLinearNs1568 (Fin g) M) (Frame g M) S (4 * abelianHeightsDef_282 g)),
      (∀ χ, PolynomialRingsNs452 χ → X.IsExpNormExistsPred4 χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.ConvexMeasureConeNs24 (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, MatrixLinearNs1282 Ω → ∃ ξ ∈ X.domain, X.null s ξ = matrixDef_668 M Ω ∧
        X.form s ξ = fun f => n * matrixDetMatrixDef_8 M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := exp_norm_le_of_matrix_lem_40 g (r := r / 4) (by positivity)
  refine ⟨N + coreArithmeticDef_1530 g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : coreArithmeticDef_1530 g ≤ M := by omega
  have := core_arithmetic_lt_lem_454 (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (matrixDef_580 g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have MatrixLinearNs1918 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs10 Ω → MatrixLinearNs242 (2 / R) Ω := hR ▸ (matrix_abs_prop_lem g).val_fld_1818
  let X : AbelianHeightsNs104 (Sym2 (Fin g)) (MatrixLinearNs1568 (Fin g) M) (Frame g M) {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
      (4 * abelianHeightsDef_282 g) :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef M ξ)}
      null := fun s ξ => s.1.null (matrixSumDef M ξ)
      form := fun s ξ => (n : ℂ) • s.1.sum_eq_lem_32 (matrixSumDef M ξ)
      size := fun ξ => matrixSumMatrixDef_2 (matrixSumDef M ξ)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      abs_exists_lem_484 := fun s b => s.1.abs_exists_lem_484 hM b
      card_abs_exists_lem_10 := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.card_abs_exists_lem_10 hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.1
        exact ⟨val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨t, k₃, k₄⟩ := combinatorics_graph_prop_lem_666 hM h₂ h₁ k₂
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.symm
        exact ⟨⟨t, k₃⟩, val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (matrixDef_580 g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (matrixDef_580 g))) ^ 4), {ξ | MatrixLinearNs242 (1 / R) (matrixSumDef M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => MatrixLinearNs242.sumDef_8 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift MatrixLinearNs1918 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : MatrixLinearNs1282 (matrixSumDef M ξ) := MatrixLinearNs242.sumDef_8 (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [norm_eq_of_matrix_lem_30 hM _ k, ← core_arithmetic_eq_lem_7624 k.1]
          exact norm_le_lem_460 MatrixLinearNs1918 hξ _ _
        · rw [Pi.smul_apply, norm_smul, norm_eq_lem_128 hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => norm_le_lem_460 MatrixLinearNs1918 hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := CombinatoricsGraphNs10.norm_exists_lem_194 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) a).symm⟩
      compact := fun t => ⟨_, compact_abs_mem_of_matrix_lem hM (compact_abs_le_lem_2 g t), fun ξ hξ => hξ.1.absDef_314,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      prop_fld_526 := fun s ξ hξ u v hd => by
        refine matrix_linear_ne_zero_lem_468 hM (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_eq_lem_56 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * coreArithmeticDef_2526 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * coreArithmeticDef_2526 (s.1.map a))⁻¹
        simp only [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 (matrix_linear_eq_lem_8514 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [matrix_lt_lem_158] using k }
  obtain ⟨s, s₁, s₂⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω h_step_hyp_61992 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) _).trans_le (CombinatoricsGraphNs10.exp_norm_le_lem_34 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.sum_eq_lem_32 (matrixSumDef M ξ) f‖
    rw [norm_smul, norm_eq_lem_128 hM _ (CombinatoricsGraphNs10.absDef_314 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h_step_hyp_61992.1
    exact ⟨ξ, h_step_hyp_61992, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end CoreArithmeticNs2522
