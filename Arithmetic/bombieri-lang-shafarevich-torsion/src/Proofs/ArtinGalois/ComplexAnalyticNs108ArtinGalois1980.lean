import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394
import Proofs.PolynomialRings.CurveReductionPolynomialRingsExists
import Proofs.CoreArithmetic.ComplexAnalyticNs108PrimeExistsPred194
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyExists
import Proofs.AbelianHeights.ComplexAnalyticNs108MvpolyPolyTot
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyIdeal
import Proofs.PolynomialRings.ComplexAnalyticNs108CoreArithmeticNs226
import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGalois1580
import Proofs.AbelianHeights.ArtinGaloisNs1548ArtinGaloisLt
import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGaloisNs1956
import Proofs.AbelianHeights.ArtinGaloisNs1548ArtinGaloisNs1226
import Proofs.ArtinGalois.ComplexAnalyticNs108AbelianHeightsEq
set_option autoImplicit false
noncomputable section
attribute [local irreducible] CoreArithmeticNs1418.E
section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1980 : IsMvpolyPolyIdealExistsPred54 → IsPolynomialRingsExistsPred26 → IsMvpolyPolyExistsPred232 → IsPolynomialRingsExistsPred418 → IsPolynomialRingsExistsPred454 → MatrixLinearStruct122 → IsMvpolyPolyFinrankIffPred2 → PolynomialRingsStruct390 → IsMvpolyPolyValIffPred4 → IsArtinGaloisExistsPred578 → IsMvpolyPolyPrimeEqPred2 → IsPolynomialRingsLtPred112 → CombinatoricsGraphNs804 → NcardStruct14 → DisjointNcardStruct →
    IsPolynomialRingsExistsPred286 → IsValIffPred16 → IsPrimeNeZeroPred16 → MatrixLinearNs1428.CoreArithmeticNs820 → MatrixLinearNs1428.IsComplexAnalyticEqPred162 → MatrixLinearNs1428.MatrixZmodStruct → IsMvpolyPolyTotDegExistsPred44 := by
  intro h_step_hyp_54846 h_step_hyp_38036 h_step_hyp_20708 h_step_hyp_39622 h_step_hyp_1770 val_fld_3884 h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 val_fld_5514 h_step_hyp_63408 h_step_hyp_12614 val_fld_2644 h_eq_hyp_1224 h_le_hyp_10746 h_step_hyp_27288 h_step_hyp_42366 h_step_hyp_36030 hJ2 h_le_hyp_9586 val_fld_6038 g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, h_step_hyp_38036⟩ := h_step_hyp_38036 g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀
  obtain ⟨c2, b₂, h_step_hyp_20708⟩ := h_step_hyp_20708 g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀
  obtain ⟨matrix_linear_eq_lem_12938, b₃, h_step_hyp_54846⟩ := h_step_hyp_54846 g c2 (Fin n) _ (hR.E 5) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 h_lt_hyp_1648.1.core_arithmetic_le_lem_1050) b₂ (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₃
  obtain ⟨_, h_step_hyp_39622⟩ := h_step_hyp_39622 g M m n lv.1 M0
  obtain ⟨_, val_fld_5514⟩ := val_fld_5514 g M m n lv
  refine ⟨(c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + M + matrix_linear_eq_lem_12938, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 17) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 17) b₃)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 17 h_lt_hyp_1648.1.le.1)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 17) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD IsConvexMeasureExistsPred82 matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 hN
  have PolynomialRingsNs1210 := hD.two
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨MatrixLinearNs904, 𝒮, Γ, ρ, hC, s, hs, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := h_step_hyp_38036 L I c₀ t τ τ' S X Z T ξ ev N hD ((tensorPower (by omega)).trans IsConvexMeasureExistsPred82)
  replace hC := hC.mono (tensorPower (Nat.le_add_right c1 1))
  have h_le_hyp_7826 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, convex_measure_exists_lem_240, R, hP, hG⟩ := h_step_hyp_54846 (Fin m) (X ^ (c1 + 1) : ℕ) (mvpolyPolyMvpolyDef_4 MatrixLinearNs904) 𝒮 Γ ρ (by exact_mod_cast PolynomialRingsNs1210.trans h_le_hyp_7826)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) MatrixLinearNs904, by simp [mvpolyPolyMvpolyDef_4]⟩ hC.polynomial_rings_iff_lem_290 hC.hs hC.conn hC.core_arithmetic_eq_lem_17920 hC.four hC.val_fld_2222
    (h_step_hyp_20708 L I c₀ S X Z T ξ ev N _ MatrixLinearNs904 𝒮 Γ ρ hD.mod PolynomialRingsNs1210 h_le_hyp_7826 hC)
  have hL := val_fld_2644 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ MatrixLinearNs904 𝒮 Γ ρ r y k β convex_measure_exists_lem_240 R hD hC hP
  have hκ : ∀ i, ∃ κ : IsMultiplicativeSpectrumPoint g, (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ artin_galois_exists_of_submodule_lem g M ∧ TensorLiouvilleNs68 32 κ.1 1 ∧
      ∃ b, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ ≠ 0 ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧
        MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have tot_deg_exists_of_mvpoly_poly_lem_8 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => witt_subspace_mem_lem_138 hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := mvpoly_poly_le_lem_312 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, CurveReduction.artin_galois_mem_lem_24 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ tot_deg_exists_of_mvpoly_poly_lem_8 Q), hD.mod.mvpoly_poly_eq_lem_994, e, zero_mul]
    exact (hC.polynomial_rings_iff_lem_290.mem s hs).1 (by simp [mvpolyPolyMvpolyDef_446, mvpolyPolyMvpolyDef_4, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.mvpoly_poly_eq_lem_994, e, CurveReduction.artin_galois_eq_zero_lem_6])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_hyp_7826)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (complexAnalyticDef_116 false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ matrix_det_le_of_cont_lem) core_arithmetic_eq_lem_15176 hN' with polynomial_rings_eq_of_mvpoly_poly_lem_560 | ⟨CoreArithmeticNs1070, h_step_hyp_13798, h_step_hyp_52570, hl⟩
  · left
    rw [s2'] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixLinearNs904, CoreArithmeticNs1070, hC.nd, hC.deg.trans (tensorPower (by omega)), h_step_hyp_13798, (artin_galois_le_of_exp_lem PolynomialRingsNs1210 h_step_hyp_52570).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp idealNormIdealDiscrDef_2 val_fld_4726 => ?_⟩
  have MvpolyPolyIdealStruct146 : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (tensorPower (by omega))) val_fld_4726
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) →
      ArtinGaloisClosureNs K matrix_linear_eq_lem_12938 fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨MatrixLinearNs2180, c₁⟩ | t
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, b, -, linear_recurrence_eq_lem_320⟩ := hκ i h rfl
      refine (hl l lp idealNormIdealDiscrDef_2 i).1 ⟨b, linear_recurrence_eq_lem_320⟩ (fun e => S0 ?_) v'
      have h_mem_hyp_4162 : complexAnalyticDef_116 false s.2.1 ∈ MatrixLinearNs1428.ArtinGaloisNs2080 g := (hC.matrix_linear_nonempty_lem_12 s hs).1.1
      have e2 : τ' = arithmeticAction (κ i).1 τ := by
        rw [← witt_subspace_eq_lem_2272, ← s2', matrix_linear_iff_of_mvpoly_poly_lem_2, e]
        exact ((h_le_hyp_9586 g _).2 _ ((hJ2 g).2.2.2 _ _ h_mem_hyp_4162).1).2.1
      obtain ⟨-, _, hk⟩ := h_step_hyp_27288 g M lv c₀ (κ i) linear_recurrence_eq_lem_486 fun a b => dvd_trans (by norm_num) (linear_recurrence_eq_lem_500 a b)
      rw [← hD.mod.mvpoly_poly_eq_lem_994, hD.ty.2.2.2.1, CurveReduction.artin_galois_mem_lem_14 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (tot_deg_exists_of_mvpoly_poly_lem_8 _), hD.mod.mvpoly_poly_eq_lem_994, hD.mod.mvpoly_poly_eq_lem_994,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp idealNormIdealDiscrDef_2 i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, tensor_liouville_eq_lem_620, IsMatrixLinearEqPred1310, hO, h_eq_hyp_2228⟩ := h_step_hyp_13296 n r y hP.pos hP.ind
  have uH := h_eq_hyp_2228.1
  obtain ⟨q₀, hq₀⟩ := val_fld_6038 _ _ _ _ 𝒮 Γ hC.polynomial_rings_iff_lem_290 hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, ideal_prime_val_lt_lem, hφ, hσ⟩ := h_step_hyp_1770 g M m n lv L I c₀ T ξ _ MatrixLinearNs904 𝒮 Γ ρ l hb tot_deg_exists_of_mvpoly_poly_lem_8 hC lo _ hq₀ tensor_liouville_eq_lem_620
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, e1, -⟩ := hφ s hs
  have eT : (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) = fun j => val ev (T j) := funext fun j =>
    (mvpoly_poly_le_lem_312 (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) j).symm.trans (by rw [← e1.1, s1, mvpoly_poly_le_lem_312])
  haveI := (val_fld_5514 L I c₀ S X Z T ξ ev N l G hD.mod PolynomialRingsNs1210 lp.pos ok).1
  have IsPolynomialRingsNeZeroPred18 : ∀ a, G.U a ∈ mvpolyPolyDef_588 T ∧ G.U' a ∈ mvpolyPolyDef_588 T := fun a => by
    have := (h_step_hyp_39622 L I c₀ S X Z T ξ ev N l G hD.mod PolynomialRingsNs1210 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨witt_subspace_mem_lem_138 p0 (by push_cast; exact this.1), witt_subspace_mem_lem_138 p0 (by push_cast; exact this.2)⟩
  have matrix_linear_eventually_lem_124 : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) (IsMatrixLinearEqPred1310.comap G.j) := fun x => by
    have e : G.j (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 (fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvpolyPolyDef_146 T) = mvpolyPolyDef_146 fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun ideal_prime_val_lt_lem.1 (finSuccEquiv n i)
        rw [mvpoly_poly_le_lem_312] at this
        simpa [mvpolyPolyDef_146] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(h_step_hyp_42366 g M L ℂ G.j IsMatrixLinearEqPred1310 l v v 0 (mvpolyPolyDef_146 T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (convex_measure_eq_lem_4730 r y u₀, IsAbsEqPred26 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ γ.2 _ ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH)
  choose σ σa h_step_hyp_22800 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), IsAbsEqPred26 (x * a).1 (β i u₀) = IsAbsEqPred26 x.1 (IsAbsEqPred26 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' b) →
      tensor_liouville_le_lem_2 (G.K T ξ) (σ i (x * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)] at e ⊢
    have pa := (hC.matrix_linear_nonempty_lem_12 _ (mem i a)).1
    have pb := (hC.matrix_linear_nonempty_lem_12 _ (mem i' b)).1
    simp only [sum_eq_lem_20, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.zmod_eq_lem_226 x _ (mem i a)).1, (hC.zmod_eq_lem_226 x _ (mem i a)).2, (hC.zmod_eq_lem_226 x _ (mem i' b)).1,
      (hC.zmod_eq_lem_226 x _ (mem i' b)).2]
    exact ⟨e.1, artin_galois_eq_lem_7948 h_step_hyp_27288 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      artin_galois_eq_lem_7948 h_step_hyp_27288 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, MatrixLinearNs1458⟩ := convex_measure_eq_lem_6736 ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have h_step_hyp_61650 : ∀ i (a : Γ), ∀ h ∈ H, tensor_liouville_le_lem_2 (G.K T ξ) (σ i (h * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)]
    have pa := (hC.matrix_linear_nonempty_lem_12 _ (mem i a)).1
    simp only [sum_eq_lem_20, Prod.mk.injEq]
    rw [mul, (hC.zmod_eq_lem_226 h _ (mem i a)).1, (hC.zmod_eq_lem_226 h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := h_step_hyp_27288 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := h_step_hyp_27288 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (MatrixLinearNs1458 h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (MatrixLinearNs1458 h hh _)⟩
  obtain ⟨I₀, hI⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
    ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 _ σ
  have hI' : (⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := val_fld_3884 g M m n lv L I c₀ T ξ _ MatrixLinearNs904 𝒮 Γ ρ l G hb tot_deg_exists_of_mvpoly_poly_lem_8 IsPolynomialRingsNeZeroPred18 hC lp.pos ok hφ s' h1
      obtain rfl : convex_measure_eq_lem_4730 r y u₀ = w := ideal_prime_val_lt_lem.1.trans (by simpa only [CurveReduction.artin_galois_eq_lem_5568] using up.1.symm)
      obtain ⟨β', mvpoly_poly_eq_lem_1986, rfl⟩ := hP.monoAbsDef u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' mvpoly_poly_eq_lem_1986
      exact ⟨i, ⟨γ, hγ⟩, (artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124⟩ := h_step_hyp_21178 n L T hb (G.K T ξ) _ I₀ matrix_linear_eventually_lem_124 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_step_hyp_22800 i 1).2.1 I.z
    rw [this]; simpa using x0
  have measurable_tendsto_eq_fld : ∀ i, IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s := fun i h => by
    have polynomial_rings_eq_lem_3548 := (h_step_hyp_12614 g M m n lv L I c₀ T ξ _ MatrixLinearNs904 𝒮 Γ ρ r y (β i) hb tot_deg_exists_of_mvpoly_poly_lem_8 hC (hP.matrix_linear_le_of_matrix_lem_2 i)).1 I.z
    obtain ⟨s, -, h2⟩ := h_step_hyp_45604 _ r y _ polynomial_rings_eq_lem_3548 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_eq_hyp_2228.2.2 _ _ _ _ (poly_exp_le_lem r y).1 polynomial_rings_eq_lem_3548 (poly_exp_le_lem r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have core_arithmetic_eq_lem_12530 := fun i (γ : Γ) v' (h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_hyp_36030 g M m n lv L I c₀ t X T ξ _ MatrixLinearNs904 𝒮 Γ ρ r y (β i) (convex_measure_exists_lem_240 i) l (R i) γ (κ i) u₀ IsMatrixLinearEqPred1310 v v' hb tot_deg_exists_of_mvpoly_poly_lem_8 hD.ty x0 hC (hP.matrix_linear_le_of_matrix_lem_2 i)
      h_eq_hyp_2228 (z0 i) lp MvpolyPolyIdealStruct146 (hP.convex_measure_exists_lem_240 i).1 (hP.convex_measure_exists_lem_240 i).2.2 (hP.threeSiteGhzOrWittVar i false).1 (hP.threeSiteGhzOrWittVar i false).2 (hκ i (measurable_tendsto_eq_fld i h))
  refine ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, IsMatrixLinearEqPred1310.comap G.j, { hD with mod := { hD.mod with
      mvpoly_poly_eq_lem_994 := fun i => by rw [← e1.2.1 i, witt_subspace_eq_lem_3180]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← witt_subspace_eq_lem_2272]; exact e1.2.2,
    h_step_hyp_63408 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ MatrixLinearNs904 𝒮 Γ ρ l G hD hC lp lo ok, matrix_linear_eventually_lem_124, fun IsMatrixLinearExistsPred212 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := PolynomialRingsNs1186 (tensor_liouville_le_lem_2 _ s')
    have e : CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) (tensor_liouville_le_lem_2 _ s') = CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := val_iff_lem_148 G T ξ h_step_hyp_42366 I (IsMatrixLinearEqPred1310.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := val_iff_lem_468 G T ξ h_step_hyp_42366 I IsMatrixLinearEqPred1310 (h_step_hyp_22800 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((core_arithmetic_eq_lem_12530 i γ v (b.1.1 (a.1.2 h))).1 IsMatrixLinearExistsPred212))
  · obtain ⟨B, hB⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
      (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        CoreArithmeticNs170 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι) t
    have sat : IsSaturated (IsMatrixLinearEqPred1310.comap G.j) B := fun ι h ι' h2 => by
      have e : CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι = CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_le_hyp_10746 _ k K matrix_linear_eq_lem_12938 (fun i => Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := MatrixLinearNs1124 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : matrix_linear_eq_lem_12938 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ matrix_linear_eq_lem_12938 * I₀.card * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1
        · exact h_eq_hyp_1224 Γ _ (fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K matrix_linear_eq_lem_12938 H (eqv i i) (h_step_hyp_61650 i) (fun a ha => (core_arithmetic_eq_lem_12530 i a v' h).2
            ((val_iff_lem_468 G T ξ h_step_hyp_42366 I IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (measurable_tendsto_eq_fld i h))
        · have : ((B : Set _) ∩ Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((val_iff_lem_468 G T ξ h_step_hyp_42366 I IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := val_iff_lem_148 G T ξ h_step_hyp_42366 I (IsMatrixLinearEqPred1310.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
set_option maxHeartbeats 1600000 in
theorem artin_galois_le_lem_2284 (n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (norm_iff_lem_82 : n ≤ R₀) (abelian_heights_eq_lem_1142 : c2 ≤ R₀) (abelian_heights_eq_lem_2592 : matrix_linear_eq_lem_12938 ≤ R₀) (abelian_heights_eq_lem_2868 : combinatoricsGraphDef_634 ≤ R₀) (h_le_hyp_3162 : combinatoricsGraphDef_290 ≤ R₀) (abelian_heights_eq_zero_lem_82 : polynomial_rings_prop_lem_1164 ≤ R₀) :
    ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164 → N ≤ (X + l) ^ combinatoricsGraphDef_634 →
    IsArtinGaloisExistsPred252 n c2 combinatoricsGraphDef_290 X l ((X + l) ^ matrix_linear_eq_lem_12938) N ≤ X ^ c := by
  have hR₁ : CoreArithmeticNs1418.ArtinGaloisNs394 _ (artinGaloisDef_1580 n) := ((CoreArithmeticNs1418.ArtinGaloisNs394.const _).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have hK : CoreArithmeticNs1418.ArtinGaloisNs394 _ (artinGaloisDef_710 n c2) := ((CoreArithmeticNs1418.ArtinGaloisNs394.const _).mul (hR₁.mul (((CoreArithmeticNs1418.ArtinGaloisNs394.const (n + 4)).add
    (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul hR₁)).pow n))).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)
  have hY : CoreArithmeticNs1418.ArtinGaloisNs394 _ (artinGaloisDef_670 n c2) := (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add hK).pow c2).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2)).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have hl : CoreArithmeticNs1418.ArtinGaloisNs394 _ (fun X => artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164) := hY.pow polynomial_rings_prop_lem_1164
  have hW := (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add hl).pow matrix_linear_eq_lem_12938
  have hN := (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add hl).pow combinatoricsGraphDef_634
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).pow combinatoricsGraphDef_290
  have hD := (CoreArithmeticNs1418.ArtinGaloisNs394.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((hN.mul hD).add (hN.mul (hE.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)))).add
    (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul (hE.add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul hD))).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add hl)).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2)
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 norm_iff_lem_82)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 abelian_heights_eq_lem_1142)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 abelian_heights_eq_lem_2592)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 abelian_heights_eq_lem_2868)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 h_le_hyp_3162)
    have core_arithmetic_le_lem_4402 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 abelian_heights_eq_zero_lem_82)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible exact core_arithmetic_le_lem_4402 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164) ^ combinatoricsGraphDef_634 := h2.trans (by gcongr)
  have h4 : (X + l) ^ matrix_linear_eq_lem_12938 ≤ (X + artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164) ^ matrix_linear_eq_lem_12938 := by gcongr
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at h4
  unfold IsArtinGaloisExistsPred252 artinGaloisDef_1418
  beta_reduce
  gcongr
theorem artin_galois_le_lem_46 (h_log_hyp_334 : CurveReduction.IsMvpolyPolyFinrankExistsPred52) (hST : CurveReduction.PolynomialRingsStruct424) (h_step_hyp_53104 : IsMvpolyPolyTotDegExistsPred44) (hH : IsPolynomialRingsExistsPred498) (hD : IsArtinGaloisExistsPred248) (h_step_hyp_34814 : IsMvpolyPolyPrimeNeZeroPred16) (h_step_hyp_12670 : IsValExistsPred78) (h_step_hyp_4426 : IsFinrankLogAbsExistsPred)
    (h_step_hyp_13920 : IsPrimeValNormExistsPred) (hP : IsPrimeExistsPred194) (g M m n : ℕ) (lv : ConvexMeasureSitesNs g M) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (h_lt_hyp_1648 : CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M) (τ τ' : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : PlacedSiteTensor g ℤ)
    (v' : ℕ → PlacedSiteTensor g ℤ) (𝒬 : Finset ℕ), ArtinGaloisNs2300 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → CoreArithmeticNs3660 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O t) →
    ConvexMeasurePermNs τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, h_step_hyp_53104⟩ := h_step_hyp_53104 g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀
  obtain ⟨matrix_linear_eq_lem_12938, b₃, hH⟩ := hH g M m n lv.1 (polynomial_rings_lt_lem_236 lv) R₀ hR h_lt_hyp_1648.1.core_arithmetic_le_lem_1050 h_lt_hyp_1648.1.le.1 hm₀ hn₀
  obtain ⟨combinatoricsGraphDef_634, b₄, hD⟩ := hD g M m n lv R₀ hR h_lt_hyp_1648 hm₀ hn₀
  obtain ⟨combinatoricsGraphDef_290, h_le_hyp_11920, h_log_hyp_334⟩ := h_log_hyp_334 n R₀ hR hn₀
  obtain ⟨polynomial_rings_prop_lem_1164, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, h_le_hyp_15390, hc⟩ := artin_galois_le_lem_2284 n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 _ (hR.E 20) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 20 hn₀) b₂ (CoreArithmeticNs1418.up b₃) (CoreArithmeticNs1418.up b₄) (CoreArithmeticNs1418.up h_le_hyp_11920) (CoreArithmeticNs1418.up b₆)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_15390
  refine ⟨c, h_le_hyp_15390, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd IsConvexMeasureExistsPred82 hz matrix_det_le_of_cont_lem hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ h_le_hyp_11920 b₆ h_le_hyp_15390
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (artinGaloisDef_710 n c2 X) hd (norm_le_lem_26.trans IsConvexMeasureExistsPred82) matrix_det_le_of_cont_lem hpr hN₀ with
    h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (core_arithmetic_le_lem_6308 h (by exact_mod_cast norm_le_lem_26))
  right
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2⟩ := hP (artinGaloisDef_670 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans (Nat.le_add_left _ _)) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have prop_fld_274 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) abelianHeightsDef_498
  obtain ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, hd', ok, hto, sep, matrix_linear_eventually_lem_124, hex, hB⟩ := hl l lp idealNormIdealDiscrDef_2
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) abelianHeightsDef_498)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G hd'.mod PolynomialRingsNs1210 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G hd'.mod PolynomialRingsNs1210 lp.pos ok
  have hF := hc X PolynomialRingsNs1210 l _ val_fld_2586 hN
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + l) ^ matrix_linear_eq_lem_12938 := pow_pos (by omega) _
  have TensorLiouvilleNs132 : X ^ matrix_linear_eq_lem_12938 ≤ (X + l) ^ matrix_linear_eq_lem_12938 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis κ x ((X + l) ^ matrix_linear_eq_lem_12938) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono TensorLiouvilleNs132 (pow_le_pow_right₀ one_le_two TensorLiouvilleNs132)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat
    (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  have IsPolyCoeffNatDegLePred6 : CurveReduction.deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold IsArtinGaloisExistsPred252 at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_step_hyp_13920 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, matrix_linear_eq_lem_1198⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (val_iff_lem_312 _ O' _).1 wp
      have h_dvd_hyp_218 : ¬ p ∣ N := fun h => matrix_linear_eq_lem_1198 (h.mul_right _)
      have finrank_log_ne_zero_of_inf_place_lem := val_eq_of_prime_lem_42 O' vp pp h_dvd_hyp_218
      have h_val_hyp_332 : O'.valuation (2 * N : ℂ) = 1 := by
        have := val_eq_of_prime_lem_42 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_dvd_hyp_218
        simpa using this
      have hM' := hM O' rfl l lp prop_fld_274 (by rintro rfl; exact matrix_linear_eq_lem_1198 (Dvd.intro_left _ rfl))
      refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 matrix_linear_eventually_lem_124 finrank_log_ne_zero_of_inf_place_lem wittSubspaceDef_1018 fun σ h1 h2 => ?_
      exact h_step_hyp_15252 _ (hB σ h1 (h_step_hyp_34814 g M m n lv L I c₀ t τ τ' _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N l G v (v' l) O' (mvpoly_poly_coeff_ne_zero_lem O σ) hd' lp odd ok hto
        hz' h_val_hyp_332 wittSubspaceDef_1018 hM' (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ) ((val_iff_lem_312 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := artin_galois_le_lem_3794 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) CoreArithmeticNs646)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_of_prime_lem_58 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have witt_subspace_eq_lem_3180 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem artin_galois_eq_lem_6644 : CurveReduction.IsMvpolyPolyAbsExistsPred50 → CurveReduction.IsMvpolyPolyFinrankExistsPred52 → CurveReduction.PolynomialRingsStruct424 → IsPolynomialRingsExistsPred376 → IsMvpolyPolyTotDegExistsPred44 → IsPolynomialRingsExistsPred498 → IsArtinGaloisExistsPred248 → IsMvpolyPolyPrimeNeZeroPred16 → IsValExistsPred78 → IsFinrankLogAbsExistsPred → IsPrimeValNormExistsPred → IsPrimeExistsPred194 → IsFinrankPrimeValExistsPred6 := by
  intro h2 h_log_hyp_334 hST h_step_hyp_28308 h_step_hyp_53104 hH hD h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 hP g M m lv R₀ hR₀ h_lt_hyp_1648 hm₀
  choose cn norm_iff_lem_82 core_arithmetic_mem_lem_832 using fun n => artin_galois_le_lem_46 h_log_hyp_334 hST h_step_hyp_53104 hH hD h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (h_lt_hyp_1648.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := h_step_hyp_28308 g M m R₀ hR₀ h_lt_hyp_1648.1.core_arithmetic_le_lem_1050 h_lt_hyp_1648.1.le.2 hm₀
  obtain ⟨C, b₂, val_fld_5610, hC⟩ : ∃ C, C ≤ CoreArithmeticNs1418.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, CoreArithmeticNs1418.up b₁,
    fun n hn => by have := norm_iff_lem_82 n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 21 hm₀) b₂
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₃
  refine ⟨C' * (C + 1), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) b₂)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) b₃)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ norm_iff_lem_82
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    have s1 := log_sum_le_of_prime_lem_58 𝒬 CoreArithmeticNs3954 fun p hp => by
      obtain ⟨pp, -, w, wp, wittSubspaceDef_1018, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := val_eq_of_prime_lem_42 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 w wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_lem_1356 (a := P ^ C') CoreArithmeticNs3954 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have witt_subspace_eq_lem_2272 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have PolynomialRingsNs1210 : 2 ≤ X := BinaryPolynomial.trans complexAnalyticDef_64
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixLinearNs2232 _)
    exact_mod_cast this
  rcases core_arithmetic_mem_lem_832 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hat, hR _ L _ X _ T ξ ev N' I t mod PolynomialRingsNs1210 (up _ val_fld_5610) (polynomial_rings_eq_lem_4416 (algebraMap k ℂ) his complexAnalyticDef_64)⟩
    (up _ (hC n nm)) hz matrix_det_le_of_cont_lem hpr (hk.trans complexAnalyticDef_64) (hN.trans (Nat.pow_le_pow_right two_pos complexAnalyticDef_64)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt complexAnalyticDef_64 hl)⟩) with h | h
  · exact .inl (core_arithmetic_le_lem_6308 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 complexAnalyticDef_64)) top))
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex NumberField IsDedekindDomain
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem artin_galois_prop_lem_2410 (g M : ℕ) : ∃ (m : ℕ) (I : CoreArithmeticNs30 g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : MatrixLinearNs1568 g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (MatrixLinearNs1568 g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem artin_galois_ne_zero_lem_152 (hC : IsFinrankPrimeValExistsPred6) (hH : FinrankCardStruct) (g M m : ℕ) (lv : ConvexMeasureSitesNs g M) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (h_lt_hyp_1648 : CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 31 R₀ ∧ ∀ (I : CoreArithmeticNs30 g M m) (c₀ : MatrixLinearNs1568 g M) (t : SchemesCurvesNs588 g M)
    (τ τ' : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (v' : ℕ → PlacedSiteTensor g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → ArtinGaloisNs1958 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → CoreArithmeticNs3660 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O t) →
    ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR h_lt_hyp_1648 hm₀
  obtain ⟨c', e₁, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| ((((((CoreArithmeticNs1418.ArtinGaloisNs394.const (m * (4 ^ g + 4))).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow 2)).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add
    (CoreArithmeticNs1418.ArtinGaloisNs394.const (M + 2 * g))).pow c).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const (m * 2)).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow 2))
  refine ⟨c', (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 30) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 30 hm₀)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 30 h_lt_hyp_1648.1.core_arithmetic_le_lem_1050)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 30 h_lt_hyp_1648.1.le.1)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN hy hQ => ?_⟩
  have hc := hc P BinaryPolynomial
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (polynomial_rings_eq_lem_4416 (RingHom.id k) his PQ) hz matrix_det_le_of_cont_lem hpr (BinaryPolynomial.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wittSubspaceDef_1018, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (core_arithmetic_le_lem_6308 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left CoreArithmeticNs1878 n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex NumberField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
variable {g M : ℕ}
theorem artin_galois_ne_zero_lem_648 (hC : IsFinrankPrimeValExistsPred6) (hH : FinrankCardStruct) (h1 : IsPrimeValExistsPred6) (matrix_eq_zero_lem_168 : IsArtinGaloisExistsPred68) (val_fld_2864 : MatrixLinearNs2180) (lv : ConvexMeasureSitesNs g M) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (h_lt_hyp_1648 : CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 32 R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10)
    [NumberField k] (c₀ : MatrixLinearNs1568 g M) (u : MatrixLinearNs1568 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (T : Finset (MatrixLinearNs1568 g M))
    (φ : k →+* ℂ) (c₁ : MatrixLinearNs1568 g M) (𝒬 : Finset ℕ) (H : ℝ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, ArtinGaloisNs1956 k u T φ c₁ p) →
    ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := artin_galois_prop_lem_2410 g M
  obtain ⟨c, b₁, hw⟩ := artin_galois_ne_zero_lem_152 hC hH g M m lv _ (hR.E 1) (h_lt_hyp_1648.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R₀)) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 h_lt_hyp_1648.1.le.2)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H core_arithmetic_prop_lem_2620 n0 hu matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := polynomial_rings_lt_lem_236 lv
  obtain ⟨matrix_linear_mem_lem_1776, polynomialRingsDef_754⟩ := abelian_heights_ne_zero_lem_20 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, coeff_ne_zero_of_val_lem, h_step_hyp_8868, h_step_hyp_7326, O₁, σ₁, h_step_hyp_57090, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_prime_eq_hyp_10 := abelian_heights_eq_of_val_lem_14 in₁ (val_eq_of_prime_lem_42 O₁ h_step_hyp_57090 h_step_hyp_8868 fun h => ((Nat.Prime.dvd_mul h_step_hyp_8868).1 h).elim
    (fun h => h_step_hyp_7326 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_step_hyp_7326 (h_step_hyp_8868.dvd_of_dvd_pow h)) matrix_linear_mem_lem_1776
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (val_fld_2864 g M M0 lv.2.2.1).1 σ₁ (by rw [← polynomialRingsDef_754, map_pow, h_prime_eq_hyp_10]) τ core_arithmetic_prop_lem_2620.1
  have hs' : ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c = s * σ₁ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = artin_galois_eq_lem_56 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, artin_galois_eq_lem_56, artin_galois_eq_lem_56, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := finrank_exists_lem_52 k φ
  obtain ⟨y, yz, h_step_hyp_56290, h_step_hyp_52004, h_step_hyp_28316, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, -, core_arithmetic_eq_lem_7230⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => coeff_ne_zero_of_val_lem (by rw [← hι, ← hι', e])
  have hat : ArtinGaloisNs1958 I c₀ τ τ' fun i => y i :=
    ⟨core_arithmetic_prop_lem_2620.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_step_hyp_56290, hι],
      fun c => ⟨by simp only [log_eventually_fld, hι, hu], by simp only [h_step_hyp_5724, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_step_hyp_52004, log_eventually_fld]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_step_hyp_28316, h_step_hyp_5724]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, log_eventually_fld, h_step_hyp_5724]
    · rw [yz, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (polynomial_rings_eq_lem_4416 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) matrix_det_le_of_cont_lem hpr
  have coeffDef_30 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul coeffDef_30 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) sqrtNormIntegralDef
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_step_hyp_41554 : ι ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext matrix_linear_mem_lem_1776
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) matrix_det_le_of_cont_lem hpr BinaryPolynomial
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (core_arithmetic_eq_lem_7230 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 h_step_hyp_41554]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_le_lem_154 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, polynomial_rings_eq_lem_5384, hφ, un, mem, IsMatrixLinearLePred76⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact polynomial_rings_eq_lem_5384 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have matrixLinearDef_510 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have matrix_linear_exists_of_matrix_lem_28 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have wittSubspaceDef_1018 : ∀ i, (y i : ℂ) ∈ O := by
    refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using matrixLinearDef_510 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one matrix_linear_exists_of_matrix_lem_28]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (matrixLinearDef_510 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (IsMatrixLinearLePred76 c) zero_le
  refine ⟨pp, prime_val_ne_lem lv pM, O.comap (algebraMap k' ℂ), (val_iff_lem_312 _ O _).2 (by simpa using vp), wittSubspaceDef_1018,
    (val_iff_lem_312 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k' O O' σ e.symm polynomial_rings_eq_lem_5384
  have h_val_hyp_188 : O'.valuation (p : ℂ) < 1 := by
    have := (val_iff_lem_312 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, val_iff_lem_312] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (val_eq_of_prime_lem_24 pp lp pM hl h_val_hyp_188) (fun i => ?_) h_step_hyp_43948 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := wittSubspaceDef_1018 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [log_eventually_fld, h_step_hyp_5724, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem finrank_ne_zero_lem_26 (hC : IsFinrankPrimeValExistsPred6) (hH : FinrankCardStruct) (h2 : IsPrimeValExistsPred18) (lv : ConvexMeasureSitesNs g M) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (h_lt_hyp_1648 : CoreArithmeticNs1418.PolynomialRingsNs1342 g M R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 32 R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10)
    [NumberField k] (c₀ : MatrixLinearNs1568 g M) (u : MatrixLinearNs1568 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (a : MatrixLinearNs1568 g M → ℕ)
    (c₁ : MatrixLinearNs1568 g M) (𝒬 : Finset ℕ) (H : ℝ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, IsCardExistsPred94 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, ArtinGaloisNs2232 k u a c₁ p) → ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := artin_galois_prop_lem_2410 g M
  obtain ⟨c, b₁, hw⟩ := artin_galois_ne_zero_lem_152 hC hH g M m lv _ (hR.E 1) (h_lt_hyp_1648.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R₀)) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 h_lt_hyp_1648.1.le.2)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H core_arithmetic_prop_lem_2620 n0 hu matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN H0 hh ⟨T, hT, MatrixLinearNs2180⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := polynomial_rings_lt_lem_236 lv
  obtain ⟨matrix_linear_mem_lem_1776, -⟩ := abelian_heights_ne_zero_lem_20 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_step_hyp_56290, -, -, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, h_step_hyp_10850, core_arithmetic_eq_lem_7230⟩ := hI k (u c₁) ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : ArtinGaloisNs1958 I c₀ τ τ fun i => y i :=
    ⟨core_arithmetic_prop_lem_2620.1, core_arithmetic_prop_lem_2620.1, n0, n0, by simp only [h_step_hyp_56290], fun c => ⟨by simp only [log_eventually_fld, hu], by simp only [h_step_hyp_5724, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, log_eventually_fld], fun c => by rw [log_eventually_fld, h_step_hyp_5724], fun c hc => by simpa [log_eventually_fld] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using MatrixLinearNs2180 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [log_eventually_fld, yz, h_step_hyp_42266, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_step_hyp_42266, h_step_hyp_10850]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have PolynomialRingsNs244 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have witt_subspace_eq_lem_336 : H ≤ P * H := le_mul_of_one_le_left H0 PolynomialRingsNs244
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_hyp_41554 : (⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext matrix_linear_mem_lem_1776
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) matrix_det_le_of_cont_lem hpr BinaryPolynomial
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (core_arithmetic_eq_lem_7230 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 h_step_hyp_41554]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_le_lem_154 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_le_lem_154 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_step_hyp_35446.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_eq_hyp_8246))
  refine ⟨pp, prime_val_ne_lem lv pM, w, vp, core_arithmetic_eq_lem_7230 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_eq_lem_260 w h_ne_zero_hyp_1104 h_step_hyp_41554).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_step_hyp_35446 a0.ne', fun O e l lp Pl MvpolyPolyIdealStruct146 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π core_arithmetic_prop_lem_2620 n0 matrix_det_le_of_cont_lem hpr lp MvpolyPolyIdealStruct146
    (val_eq_of_prime_lem_24 pp lp pM hl (by simpa using (val_iff_lem_312 _ O _).1 vp)) π.2 (fun e => h_eq_hyp_8246 (Subtype.ext e))
    ((val_iff_lem_312 _ O _).1 h_step_hyp_35446) (fun x hx h => (val_iff_lem_42 _ O ⟨x, hx⟩ π).1 (IsMatrixLinearLePred76 _ ((val_iff_lem_312 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((val_iff_lem_42 _ O _ _).1 e1.le) ((val_iff_lem_42 _ O _ _).1 e1.ge)
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex NumberField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
variable {g M : ℕ}
theorem artin_galois_eq_lem_8760 : IsFinrankPrimeValExistsPred6 → IsPrimeValExistsPred6 → IsPrimeValExistsPred18 → IsArtinGaloisExistsPred68 → IsFinrankExistsPred134 → FinrankCardStruct → MatrixLinearNs2180 → MatrixLinearNs992 → IsCoreArithmeticLtPred76 → IsWittSubspaceExistsPred94 := by
  intro hC h1 h2 matrix_eq_zero_lem_168 hB hH hT h5 _ g M lv R₀ hR h_lt_hyp_1648
  classical
  obtain ⟨c1, b₁, log_height_finrank_ne_zero_lem_6⟩ := artin_galois_ne_zero_lem_648 hC hH h1 matrix_eq_zero_lem_168 hT lv R₀ hR h_lt_hyp_1648
  obtain ⟨c2, b₂, log_height_finrank_exists_lem_10⟩ := finrank_ne_zero_lem_26 hC hH h2 lv R₀ hR h_lt_hyp_1648
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (MatrixLinearNs1568 g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using h_lt_hyp_1648.1.le.2
  have polynomial_rings_eq_lem_1446 : CoreArithmeticNs1418.ArtinGaloisNs394 _ (cont_mem_lem_4 q) := (((CoreArithmeticNs1418.ArtinGaloisNs394.const 3).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const _)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)
  have matrix_linear_eq_lem_1198 : CoreArithmeticNs1418.ArtinGaloisNs394 _ (abelianHeightsDef_598 q) := ((CoreArithmeticNs1418.ArtinGaloisNs394.const q).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const _).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul (CoreArithmeticNs1418.ArtinGaloisNs394.const q)))).add
    ((CoreArithmeticNs1418.ArtinGaloisNs394.const q).mul ((polynomial_rings_eq_lem_1446.pow q).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const q)))
  have polynomial_rings_eq_lem_3520 : CoreArithmeticNs1418.ArtinGaloisNs394 _ (IsAbelianHeightsLePred110 q) := ((((CoreArithmeticNs1418.ArtinGaloisNs394.const 3).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul matrix_linear_eq_lem_1198).add polynomial_rings_eq_lem_1446).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (matrix_linear_eq_lem_1198.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul (polynomial_rings_eq_lem_3520.pow (c1 + c2))
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 32) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 32) b₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 32 b₃)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 core_arithmetic_prop_lem_2620 n0 hy matrix_det_le_of_cont_lem hden BinaryPolynomial PolynomialRingsNs498 AP hk hN hQ => or_iff_not_imp_left.2 fun deriv_norm_integral_le_lem => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (abelian_heights_eq_lem_404 matrix_det_le_of_cont_lem.1)).2.2.2.1 N).1 hden
  have hc' : ((abelianHeightsDef_598 q P : ℝ) + 1) * (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomial
  have PQ : P ≤ IsAbelianHeightsLePred110 q P := Nat.le_add_left _ _
  have mvpolyPolyDef_588 : cont_mem_lem_4 q P ≤ IsAbelianHeightsLePred110 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ IsAbelianHeightsLePred110 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < cont_mem_lem_4 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have CoreArithmeticNs2152 : (0 : ℝ) ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ abelianHeightsDef_598 q P * (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (IsAbelianHeightsLePred110 q P : ℝ) ^ c1 ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ CoreArithmeticNs1878 (Nat.le_add_right _ _)
  have t2 : (IsAbelianHeightsLePred110 q P : ℝ) ^ c2 ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ CoreArithmeticNs1878 (Nat.le_add_left _ _)
  have matrix_linear_eq_lem_762 : ∀ c, y c ≠ 0 ↔ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, artin_galois_eq_lem_56, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = artin_galois_eq_lem_56 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, artin_galois_eq_lem_56, artin_galois_eq_lem_56, artin_galois_eq_lem_56, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, MatrixLinearNs2180⟩ : ∃ T₀, IsCardExistsPred94 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_step_hyp_14498⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ core_arithmetic_prop_lem_2620.1
    exact ⟨T, (h_step_hyp_14498 T).1 hT, fun c hc => (matrix_linear_eq_lem_762 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := SchemesCurvesNs32 (ι := (MatrixLinearNs1568 g M × Finset (MatrixLinearNs1568 g M) × (k →+* ℂ) × MatrixLinearNs1568 g M) ⊕
      (MatrixLinearNs1568 g M × (MatrixLinearNs1568 g M → Fin (cont_mem_lem_4 q P)) × MatrixLinearNs1568 g M) ⊕ MatrixLinearNs1568 g M × MatrixLinearNs1568 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ ArtinGaloisNs1956 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ ArtinGaloisNs2232 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => ArtinGaloisNs1226 k (y i.2 / y i.1) (cont_mem_lem_4 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / IsAbelianHeightsLePred110 q P + (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / IsAbelianHeightsLePred110 q P + (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / cont_mem_lem_4 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, polynomial_rings_eq_lem_5384, c₂, mv⟩ := hQ p hp
      obtain ⟨c', sumDef_200, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := abelian_heights_exists_of_prime_val_lem (polynomial_rings_lt_lem_236 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ MatrixLinearNs2180 _ p A1 pp pM O σ vp polynomial_rings_eq_lem_5384 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), sumDef_200, h⟩, ⟨.inr (.inl (c', a, c₁)), sumDef_200, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((log_height_finrank_ne_zero_lem_6 τ k c' _ 𝔥 N (IsAbelianHeightsLePred110 q P) v T φ c₁ s _ core_arithmetic_prop_lem_2620 ((matrix_linear_eq_lem_762 c').1 (hs p hp).1) (yr c') matrix_det_le_of_cont_lem hpr (BinaryPolynomial.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => deriv_norm_integral_le_lem (core_arithmetic_le_lem_6308 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((log_height_finrank_exists_lem_10 τ k c' _ 𝔥 N (IsAbelianHeightsLePred110 q P) v (fun c => a c) c₁ s _ core_arithmetic_prop_lem_2620 ((matrix_linear_eq_lem_762 c').1 (hs p hp).1) (yr c') matrix_det_le_of_cont_lem hpr
          (BinaryPolynomial.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (MatrixLinearNs2180 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans mvpolyPolyDef_588) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => deriv_norm_integral_le_lem (core_arithmetic_le_lem_6308 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (cont_mem_lem_4 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have mvpoly_poly_eq_lem_1986 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (cont_mem_lem_4 q P ^ q * q) : ℕ) : ℝ) ≤ abelianHeightsDef_598 q P :=
    Nat.cast_le.2 (by unfold abelianHeightsDef_598; gcongr)
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (add_nonneg (div_nonneg h0 (zero_le_one.trans CoreArithmeticNs1878)) CoreArithmeticNs2152)
  have polynomial_rings_eq_lem_3516 := matrix_det_eq_lem_112 (n := abelianHeightsDef_598 q P) h0 P0 (zero_lt_one.trans_le CoreArithmeticNs1878)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have polynomial_rings_exists_lem_690 := matrix_det_eq_lem_112 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have core_arithmetic_le_lem_4402 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 PolynomialRingsNs498) (Nat.cast_le.2 AP)
  have val_fld_2500 := div_nonneg h0 P0.le
  linarith
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
theorem artin_galois_eq_lem_3180 : IsDiscrFinrankLogExistsPred32 → IsDiscrPrimeValExistsPred → IsWittSubspaceExistsPred94 → MatrixLinearNs790.PolynomialRingsNs2176 → PolynomialRingsNs1912 → CoreArithmeticNs1418.IsAbelianHeightsEqPred770 := by
  intro hD h_step_hyp_41266 h_step_hyp_31214 hF hL g M R₀ lv h_lt_hyp_1648
  have hR := h_lt_hyp_1648.1.matrix_linear_mem_of_mvpoly_poly_lem_134
  have M0 := h_lt_hyp_1648.1.nat_deg_exists_lem_2
  have h_eq_hyp_1166 := lv.1
  have hQ := lv.2.1
  obtain ⟨PolynomialRingsNs498, B, mvpoly_poly_card_le_lem_30, core_arithmetic_le_lem_3520, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M)
      (y : MatrixLinearNs1568 g M → k), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, h_lt_hyp_1648.1.sz⟩
  obtain ⟨cont_deriv_norm_eq_lem_4, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, h_step_hyp_31214⟩ := h_step_hyp_31214 g M lv R₀ hR h_lt_hyp_1648
  obtain ⟨C, e₁, hC⟩ := CoreArithmeticNs1418.log_sum_le_lem_188 M
  refine CoreArithmeticNs1418.PolynomialRingsNs1464.mono (c := 2 * ((PolynomialRingsNs498 + 2 + (B + cont_deriv_norm_eq_lem_4)) * (c + C + 2))) (fun τ k N core_arithmetic_prop_lem_2620 ⟨𝔥, matrix_det_le_of_cont_lem, hden⟩ => ?_) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 34 mvpoly_poly_card_le_lem_30)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 34 core_arithmetic_le_lem_3520)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 34) b₁)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 34) b₂)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 34 h_lt_hyp_1648.1.le.1)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ core_arithmetic_prop_lem_2620.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : AlgClosureLoc10 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (artin_galois_eq_lem_56 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [core_arithmetic_prop_lem_2620.2.2.1, core_arithmetic_prop_lem_2620.2.2.2 _ _])
  haveI := core_arithmetic_prop_lem_2620.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have det_norm_le_of_matrix_card_lem : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have prodDef_40 : ∀ i, artin_galois_eq_lem_56 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have h_eq_zero_hyp_18 : ArtinGaloisNs846 M k₀ τ := ⟨core_arithmetic_prop_lem_2620.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : artin_galois_eq_lem_56 M c' τ i = artin_galois_eq_lem_56 M c₀ τ i / artin_galois_eq_lem_56 M c₀ τ c' := by
      simp only [artin_galois_eq_lem_56]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (prodDef_40 _) (prodDef_40 _)⟩
  set y : MatrixLinearNs1568 g M → k₀ := fun i => ⟨_, prodDef_40 i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have IsHasSumEqPred : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans det_norm_le_of_matrix_card_lem
  have CoreArithmeticNs1616 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have CoreArithmeticNs3740 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have h_norm_hyp_138 : W ≤ n := Nat.le_ceil W
  have h_le_hyp_3556 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have polynomial_rings_not_lem_24 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have deriv_norm_integral_le_lem_2 : d ≤ n := det_norm_le_of_matrix_card_lem.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (PolynomialRingsNs498 + 2 + (B + cont_deriv_norm_eq_lem_4)) with hP
  have IsPrimeCardLePred : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have BinaryPolynomial : 2 * n ≤ P := by nlinarith
  have AP : 2 * (PolynomialRingsNs498 + 1) * (d ^ B * d ^ cont_deriv_norm_eq_lem_4) ≤ P := by
    rw [hP, pow_add n (PolynomialRingsNs498 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left deriv_norm_integral_le_lem_2 _)
    have := Nat.lt_two_pow_self (n := PolynomialRingsNs498 + 1)
    calc 2 * (PolynomialRingsNs498 + 1) ≤ 2 ^ (PolynomialRingsNs498 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left polynomial_rings_not_lem_24 _
  have PolynomialRingsNs856 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) BinaryPolynomial)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have MatrixLinearNs816 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((PolynomialRingsNs498 + 2 + (B + cont_deriv_norm_eq_lem_4)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) h_le_hyp_3556 _
  classical
  rcases h_step_hyp_31214 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) h_eq_zero_hyp_18 n0
    (fun _ => rfl) matrix_det_le_of_cont_lem hden (by omega) (by positivity) AP (by omega) PolynomialRingsNs856 (fun p hp => by
      obtain ⟨hp, h_not_hyp_164⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, coeff_ne_zero_of_val_lem⟩ := h_step_hyp_41266 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, h_not_hyp_164, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have matrixDef_390 : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 h_not_hyp_164
      have matrix_linear_prop_lem_1058 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (matrixDef_390.coprime_dvd_right (Dvd.dvd.trans (by norm_num) h_eq_hyp_1166)) (matrixDef_390.pow_right 2)
      have hz := hI.polynomial_rings_exists_lem (val_eq_of_coprime_lem O hO matrix_linear_prop_lem_1058) (core_arithmetic_lt_lem_510 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine coeff_ne_zero_of_val_lem (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, coeff_ne_zero_of_val_lem, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, coeff_ne_zero_of_val_lem, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have derivDef_48 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y h_eq_zero_hyp_18 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := artin_galois_le_lem_1448 (Height.logHeight_nonneg y) (Nat.cast_nonneg PolynomialRingsNs498) (one_le_pow₀ derivDef_48) (one_le_pow₀ derivDef_48)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (PolynomialRingsNs498 + 1) * (d ^ B * d ^ cont_deriv_norm_eq_lem_4) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have mvpoly_poly_eq_lem_1986 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have polynomial_rings_eq_lem_4406 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have sumDef_200 : y ≠ 0 := fun e => by
      have := congrArg (fun f : MatrixLinearNs1568 g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, artin_galois_eq_lem_56, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y sumDef_200
    refine ⟨by positivity, s / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, artin_galois_eq_lem_56, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end MatrixLinearNs2372.ComplexAnalyticNs108
end
