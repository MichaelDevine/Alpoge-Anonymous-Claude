import Proofs.PolynomialRings.QArtinGaloisNe
import Proofs.CombinatoricsGraph.QIdeal46
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Asymptotics PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (CoreArithmeticNs28 CoreArithmeticNs3878 matrixMatrixDef_106 val_iff_lem_8)
open W (Le CoreArithmeticNs86 coreArithmeticDef_224)
open E (AlgClosureLoc10)
open PureShimura.MatrixLinearNs806 (core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518 matrix_dvd_lem_12 matrix_eq_lem_2002)
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {σ : ℂ ≃+* ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem core_arithmetic_eq_lem_14220 {k : AlgClosureLoc10} (h : C.ArtinGaloisNs846 k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.SchemesCurvesNs244 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((polynomial_rings_eq_lem_3516 C).sep x q.2.1 y h.1).1 (matrix_linear_prop_lem_1048 ((artin_galois_eq_zero_lem_948 q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (artin_galois_exists_lem_230 q a b))
  have := ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem matrix_linear_mem_lem_1994 {N u u₀ x'} (p : 0 < N) (h : C.IsMatrixLinearExistsPred124 σ u N x' x) (m : C.SchemesCurvesNs244 σ x x u₀) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, x' = arithmeticAction γ x ∧ MatrixLinearNs774 N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := matrix_dvd_lem_12 (matrix_eq_lem_2002 (i N p)) (artin_galois_eq_lem_6518 (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_dvd_lem_12 c (q N p))) this⟩
theorem abelian_heights_le_lem_14 {ρ m E n w B d s Y : ℝ} {a b : ℕ} (IsCoreArithmeticExistsPred468 : 0 < ρ) (PolynomialRingsNs1206 : 0 < E) (n0 : 0 ≤ n) (polynomial_rings_lt_lem_158 : 0 ≤ w) (constantZero : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (WittSubspaceNs1126 : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have MatrixLinearNs1718 : 1 ≤ Y := one_le_two.trans WittSubspaceNs1126
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ PolynomialRingsNs1206] at h
    exact h.trans_eq (by ring)) IsCoreArithmeticExistsPred468
  have a1 := one_le_pow₀ (n := a + b) MatrixLinearNs1718
  have a2 := one_le_pow₀ (n := b) MatrixLinearNs1718
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right constantZero, le_mul_of_one_le_right constantZero a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem core_arithmetic_eq_lem_9954 (S : WittSubspaceNs1120) : IsCoreArithmeticEqPred1884 S := by
  intro pf core_arithmetic_prop_lem_698 det_eq_of_cont_lem det_exists_lem_50 cls polynomial_rings_eq_lem_5700 h_ne_hyp_194 D cr
  obtain ⟨c, hc⟩ := h_ne_hyp_194 D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv primeDef_258 h_step_hyp_48574 ho hX constantZero st h o matrix_linear_mem_of_mvpoly_poly_lem_134 => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc primeDef_258 h_step_hyp_48574 ho st h o
  obtain ⟨MatrixLinearNs996, MatrixLinearNs1366, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (polynomial_rings_eq_lem_3516 C).full
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ i, D.ArtinGaloisNs1316 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(polynomial_rings_eq_lem_3516 C).artin_galois_prop_lem_1672 i, fun γ g => (ArtinGaloisNs2080.P.mvpoly_poly_eq_lem_2286 wt i).2 γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 MatrixLinearNs1366 g)⟩
  obtain ⟨r, abelianHeightsDef_526, val_lt_lem_128⟩ := det_eq_of_cont_lem D C N k₀ MatrixLinearNs996 MatrixLinearNs1366 wt
  obtain ⟨e, f, e0, polynomial_rings_iff_lem_218, hf⟩ := det_exists_lem_50 D _ (C.θ 3) N k₀ w n B ψ matrix_linear_eq_zero_of_norm_lem_2 h r abelianHeightsDef_526
  obtain ⟨cl, s, s1, s2, witt_subspace_eq_lem_2272⟩ := cls D p E N v.hp.1 cp
  have nz := (polynomial_rings_eq_lem_3516 C).model.ne
  have mvpolyPolyProdDef_8 : ∀ g ∈ ConvexMeasureGenNs D p E N, coreArithmeticDef_224 g y ∈ D.X := fun g q => q.1.2 y h_step_hyp_48574.1
  have ac : ∀ (γ : matrixLinearDef_768 D.n) g, coreArithmeticDef_224 (matrixMatrixDef_106 γ.1 * g) y = arithmeticAction γ (coreArithmeticDef_224 g y) := fun γ g => (submodule_eq_lem_418 (submoduleDef_162 γ) g y).trans (core_arithmetic_mem_lem_614 γ _)
  obtain ⟨-, j, -, CoreArithmeticNs3744, -⟩ := st 0 0 0 ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have PolynomialRingsNs1206 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le CoreArithmeticNs3744)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have MatrixLinearNs766 := ho.1
  have := pf p v k _ _ s (fun g => f (coreArithmeticDef_224 g y)) (fun g => C.θ 3 (coreArithmeticDef_224 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) h_step_hyp_48574.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (mvpolyPolyProdDef_8 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (abelian_heights_le_lem_14 (ρ := r * e) (by positivity) PolynomialRingsNs1206 n.cast_nonneg w.cast_nonneg constantZero d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ PolynomialRingsNs1206.le (by linarith) _))) ?_).not_gt matrix_linear_mem_of_mvpoly_poly_lem_134
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (mvpolyPolyProdDef_8 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 MatrixLinearNs1366 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y h_step_hyp_48574.1 X g _ MatrixLinearNs766 ⟨nz y h_step_hyp_48574.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.MatrixLinearNs852.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := core_arithmetic_eq_lem_14220 C h_step_hyp_48574 hσ
  obtain ⟨u₀, h_step_hyp_54620⟩ := core_arithmetic_eq_lem_14220 C primeDef_258 hσ
  have matrix_linear_mem_lem_616 := hσ _ h_step_hyp_48574.2.2.1
  obtain ⟨f', h_step_hyp_38630, hf'⟩ := val_lt_lem_128 σ y y u _ _ f matrix_linear_mem_lem_616 mu polynomial_rings_iff_lem_218 fun x q => (hf x q).1
  generalize r * (e * n * w) = K at polynomial_rings_iff_lem_218 h_step_hyp_38630 hf hf' ⊢
  obtain ⟨x', artin_galois_iff_lem_86⟩ := combinatorics_graph_eq_lem_462 C MatrixLinearNs996 MatrixLinearNs1366 mu x primeDef_258.1
  obtain ⟨γ, g, rfl, cg⟩ := matrix_linear_mem_lem_1994 C MatrixLinearNs996 artin_galois_iff_lem_86 h_step_hyp_54620
  obtain ⟨v', h_step_hyp_63414, IsNormLePred22⟩ := artin_galois_iff_lem_86
  obtain ⟨α, j, a1, a2, a3, polynomial_rings_le_lem_1128, l⟩ := st K _ f' ⟨h_step_hyp_38630.1, fun x q => by
      obtain ⟨x₁, artin_galois_iff_lem_86⟩ := combinatorics_graph_eq_lem_462 C MatrixLinearNs996 MatrixLinearNs1366 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ artin_galois_iff_lem_86
      exact matrix_linear_le_of_matrix_lem_72 v ((congrArg₂ (Le _ K) t2 t1).mpr (convex_measure_eq_lem_1682 (artin_galois_eq_lem_3018 (hf _ (C.wf _ _ _ _ artin_galois_iff_lem_86.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_step_hyp_38630.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.CoreArithmeticNs3500.core_arithmetic_ne_zero_lem_298 matrix_linear_eq_zero_of_norm_lem_2 a q))]; rfl⟩
    (core_arithmetic_prop_lem_698 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      MatrixLinearNs996 MatrixLinearNs1366 matrix_linear_mem_lem_616 h_step_hyp_63414 (fun i => by cases i; exacts [⟨polynomial_rings_iff_lem_218, h_step_hyp_38630⟩, ⟨mvpoly_poly_weighted_homog_eq_lem_16 (matrix_linear_eq_zero_of_norm_lem_2 _) K, mvpoly_poly_weighted_homog_eq_lem_16 (matrix_linear_eq_zero_of_norm_lem_2 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, core_arithmetic_dvd_lem_168 b IsNormLePred22⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (polynomial_rings_mem_lem_224 g primeDef_258.1)).2.2 m fun δ a => by
        rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]
        refine o _ (mul_mem (MatrixLinearNs806.core_arithmetic_le_lem_6248 MatrixLinearNs1366 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_step_hyp_54620⟩ (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 ?_) cg)
        simpa using matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 a) (artin_galois_eq_lem_6518 (A := γ.1))))
  obtain ⟨g', q, artin_galois_iff_lem_86⟩ := polynomial_rings_eq_lem_5700 D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, polynomial_rings_le_lem_1128⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := witt_subspace_eq_lem_2272 g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ artin_galois_iff_lem_86
  have n1 := nz _ (mvpolyPolyProdDef_8 _ q)
  rw [ac, Z.CoreArithmeticNs3500.core_arithmetic_ne_zero_lem_298 matrix_linear_eq_zero_of_norm_lem_2 a (mvpolyPolyProdDef_8 _ (s2 q₀))] at t1 n1
  rw [ac, polynomial_rings_iff_lem_218.2 δ a _ (mvpolyPolyProdDef_8 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end PureShimura.MatrixLinearNs1772.Q
