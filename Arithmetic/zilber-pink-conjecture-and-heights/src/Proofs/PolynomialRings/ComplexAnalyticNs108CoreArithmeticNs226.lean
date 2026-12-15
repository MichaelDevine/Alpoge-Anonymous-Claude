import Proofs.ArtinGalois.ComplexAnalyticNs108WittSubspaceMem
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def CoreArithmeticNs226 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem val_iff_lem_148 (hP : IsValIffPred16) (I : CoreArithmeticNs30 g M m) (O : ValuationSubring L) (σ : L ≃ₐ[CoreArithmeticNs98 T] L) (l : ℕ) (v v' : PlacedSiteTensor g ℤ)
    (t : SchemesCurvesNs588 g M) : ((CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (IsArtinGaloisExistsPred496 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)) ↔ IsArtinGaloisExistsPred496 (ξ I.ζ) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ)) ∧
    (CoreArithmeticNs170 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)) t ↔
      CoreArithmeticNs170 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (mvpoly_poly_coeff_ne_zero_lem O σ) t) :=
  ⟨(hP g M _ _ (tensor_liouville_le_lem_2 (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (mvpoly_poly_coeff_ne_zero_lem O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem val_iff_lem_468 (hP : IsValIffPred16) (I : CoreArithmeticNs30 g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[CoreArithmeticNs98 T] L} {l : ℕ} {c₀ : MatrixLinearNs1568 g M}
    {p : MatrixLinearNs1090 g n m} (h : IsPolynomialRingsPropPred40 G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : PlacedSiteTensor g ℤ) (t : SchemesCurvesNs588 g M) :
    ((CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (IsArtinGaloisExistsPred496 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)) ↔
      IsArtinGaloisExistsPred496 (p.2.2 I.ζ) (subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem p.2)) (subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2)) O) ∧
    (CoreArithmeticNs170 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)) t ↔
      CoreArithmeticNs170 l v v' (p.2.2 I.ζ) (p.2.2 I.z) (subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem p.2)) (subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2)) O t) := by
  have e1 : subsetEqualIndicator l c₀ (lin_indep_iff_of_mvpoly_poly_lem p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : subsetEqualIndicator l c₀ (matrix_linear_iff_of_mvpoly_poly_lem_2 p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (tensor_liouville_le_lem_2 (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem polynomial_rings_exists_lem_2 {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem polynomial_rings_lt_lem_186 : IsArtinGaloisEqPred1822 := by
  intro h_step_hyp_54846 h_step_hyp_38036 h_step_hyp_20708 h_step_hyp_39622 h_step_hyp_1770 val_fld_3884 h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 val_fld_5514 h_step_hyp_63408 h_step_hyp_12614 val_fld_2644 h_eq_hyp_1224 h_le_hyp_10746 h_step_hyp_27288 h_step_hyp_42366 h_step_hyp_36030 hJ2 h_le_hyp_9586 val_fld_6038 g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, h_step_hyp_38036⟩ := h_step_hyp_38036 g M m n lv
  obtain ⟨c2, h_step_hyp_20708⟩ := h_step_hyp_20708 g M m n lv
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_54846⟩ := h_step_hyp_54846 g c2 (Fin n)
  obtain ⟨_, h_step_hyp_39622⟩ := h_step_hyp_39622 g M m n lv.1 M0
  obtain ⟨_, val_fld_5514⟩ := val_fld_5514 g M m n lv
  refine ⟨(c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + M + matrix_linear_eq_lem_12938, ?_⟩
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
