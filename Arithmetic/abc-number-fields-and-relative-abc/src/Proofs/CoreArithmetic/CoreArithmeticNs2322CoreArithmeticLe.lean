import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_lem_610 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem core_arithmetic_eq_lem_7828 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem core_arithmetic_eq_lem_8570 : IsCoreArithmeticEqPred2746 := by
  intro hPl h_eq_hyp_5894 h_step_hyp_57186 h_step_hyp_61964 hWs hUp hML h_step_hyp_12112 val_fld_3716 h_step_hyp_57450
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, h_le_hyp_4358, -, -, hlen, -⟩ := val_fld_3716 T hH.wf T.k le_rfl r hr
  have hN := s.convex_measure_le_lem_744
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.core_arithmetic_mem_lem_184
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_le_hyp_4530 : 1 ≤ m := by exact_mod_cast hm1
  have artin_galois_eq_lem_8704 := hH.k
  have h_eq_hyp_4028 : (up T s true r.S).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T (some r.z) a) :=
    h_step_hyp_61964 T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have h_eq_hyp_7420 : (up T s false (r.K T.o)).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T none a) :=
    h_step_hyp_57186 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have h_step_hyp_46938 : absDef_456 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic2.WittSubspaceNs74.S, absDef_456] using hWs T s m hH true r.S
  have h_step_hyp_15320 : absDef_456 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : absDef_456 (r.K T.o) ≤ m := h_le_hyp_4358.trans artin_galois_eq_lem_8704
    calc absDef_456 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * absDef_456 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_le_hyp_10670 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_le_hyp_4530 (by norm_num)
  have log_height_finrank_log_le_lem_8 : absDef_456 (up T s true r.S) + absDef_456 (up T s false (r.K T.o)) ≤ w := by omega
  have h_eq_hyp_4572 : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval L.val ⊓ L.val (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ)) ⊔
        (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (h_step_hyp_57450 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.primeDef_258 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.convex_measure_eq_lem_632 r hr _ _ (h_eq_hyp_4028.mono fun _ h => h.1) (h_eq_hyp_7420.mono fun _ h => h.1) (h_eq_hyp_4028.mono fun _ h => h.2)
      (h_eq_hyp_7420.mono fun _ h => h.2) log_height_finrank_log_le_lem_8
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) h_eq_hyp_4572
  have hTS : -((3 * (absDef_456 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    h_eq_hyp_5894 T s m dp w ε L (some r.z) _ h_eq_hyp_4028 (by omega)
  have hTK : -((3 * (absDef_456 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    h_eq_hyp_5894 T s m dp w ε L none _ h_eq_hyp_7420 (by omega)
  have h_le_hyp_3360 : (absDef_456 (up T s true r.S) : ℝ) + absDef_456 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast log_height_finrank_log_le_lem_8
  have h_step_hyp_49996 : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_3360 hε
    nlinarith
  have h_eq_hyp_3012 : (r.pl.map fun f => L.primeDef_258 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) +
        ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := core_arithmetic_le_lem_610 r.pl (fun f => L.primeDef_258 r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) +
        ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [core_arithmetic_eq_lem_7828] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact core_arithmetic_eq_lem_7828 _ _ _
  rw [hC] at hl
  have h_le_hyp_10328 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans artin_galois_eq_lem_8704
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_le_hyp_946 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_10328 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have log_height_le_lem_26 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, log_height_le_lem_26]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end Arithmetic2.E.CoreArithmeticNs2322
