import Proofs.PolynomialRings.SMatrixEq2784

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.S
open Matrix Complex Filter Topology MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064.P (E CoreArithmeticNs3660 core_arithmetic_mem_lem_278 artin_galois_eq_lem_7100 core_arithmetic_mem_lem_812 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {k m r : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {s : ℂ}

theorem det_eq_of_matrix_lem_168 (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.matrix_norm_sum_eq_lem q).det) q :=
  (det_mem_of_matrix_lem_28 (𝓡 := linearRecurrenceDef_62 q) (F := fun q => M * K.matrix_norm_sum_eq_lem q) fun _ _ => matrixLinearDef_806 (fun _ => analyticAt_const) fun l => matrixLinearDef_806
    (N.CoreArithmeticNs322.MatrixLinearNs2564.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => matrixLinearDef_806 (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem surj_eq_lem (val_le_lem_110 : IsLogHeightSeparableExistsPred) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((val_le_lem_110 D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((val_le_lem_110 D K).2.1 (s, v)).2]
  simp [CoreArithmeticNs812.V, L.sum_eq_zero_lem_176, mul_div_cancel₀ _ s0]

variable {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {G G' : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ}
theorem MatrixLinearNs2798 (h_step_hyp_16924 : IsSurjIffPred6) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (core_arithmetic_eq_lem_9840 : IsBijIffPred) (h_step_hyp_48766 : IsFinrankExistsPred178) (c : CoreArithmeticNs3204 D) (mvpolyPolyDef_950 : K.CombinatoricsGraphNs80 c k θ θ')
    (prop_fld_68 : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : CoreArithmeticNs112 D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, IsMatrixLinearEventuallyPred26 D (θ' · i) x) ∧ ∀ a b, IsMatrixLinearEventuallyPred26 D (G' · a b) x) : ∀ q ∈ ArtinGaloisNs2926 K S,
    (∀ P, (∀ q ∈ ArtinGaloisNs2926 K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ ArtinGaloisNs2926 K D.X, matrix_linear_exists_lem_1118 K Q k m (.id ℂ) 1 θ G (artinGaloisDef_26 K · q) q) →
      matrix_linear_exists_lem_1118 K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.matrix_norm_sum_eq_lem q).det) q := fun q hq => by
  obtain ⟨⟨h_step_hyp_26876, s0⟩, a1, a2, -⟩ := h_step_hyp_16924 _ _ K.V (val_le_lem_110 D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (ArtinGaloisNs2926 K S) := ⟨h_step_hyp_26876 ⊓ ⨅ q : ArtinGaloisNs2926 K S, (linearRecurrenceDef_62 q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ ArtinGaloisNs2926 K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.matrix_linear_eq_lem_6810.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((surj_eq_lem K val_le_lem_110 c.ok.2.2.2.1 _).comp (core_arithmetic_eq_lem_9840 D K c).2.1.2)
        (Eventually.mono (matrix_mem_lem_222 K polynomial_rings_ne_zero_lem_456 c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have matrix_linear_eq_lem_6810 : ∀ k f, (∀ x ∈ S, IsMatrixLinearEventuallyPred26 D f x) → AnalyticOnNhd ℂ (K.hat k f) (ArtinGaloisNs2926 K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact polynomial_rings_eq_lem_1150 K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨mvpolyPolyDef_950 i, matrix_linear_eq_lem_6810 _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨prop_fld_68 i j, matrix_linear_eq_lem_6810 _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (val_iff_lem_160 K.V (0, 1 *ᵥ Pi.single l 1) F, val_iff_lem_160 K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => deriv_eq_lem_520 (((hS _ _).1 u).2 q h) ((val_le_lem_110 D K).1 _ _)⟩
  refine ⟨fun P => T _ (computable_mem_lem (σ := c.σ) cs h1 P), fun Q => mvpoly_poly_eq_lem_4 (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := artinGaloisDef_26 K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.matrix_norm_sum_eq_lem q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (det_eq_of_matrix_lem_168 K _ q)⟩⟩
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := h_step_hyp_48766 D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ linear_recurrence_eq_lem_228).2.1 one_ne_zero)) (matrix_det_prod_mem_lem (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((det_eq_of_matrix_lem_168 K _ _).continuousAt.eventually_ne f1).mono fun q h => zeta_lseries_eq_lem_74 h _ _ _ _ _)

theorem mvpoly_poly_ideal_mem_lem_2 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (h_step_hyp_16924 : IsSurjIffPred6) (val_le_lem_110 : IsLogHeightSeparableExistsPred) (core_arithmetic_eq_lem_9840 : IsBijIffPred) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (it : IsDiffAnalyticSubmoduleNeZeroPred) (h_step_hyp_48766 : IsFinrankExistsPred178) : IsMatrixLinearEventuallyPred32 := by
  intro D K k r θ bs c θ' m G G' S hG mvpolyPolyDef_950 prop_fld_68 op pc m0 ho x hx
  have sp := MatrixLinearNs2798 K h_step_hyp_16924 val_le_lem_110 core_arithmetic_eq_lem_9840 h_step_hyp_48766 c mvpolyPolyDef_950 prop_fld_68 op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [polynomial_rings_eq_lem_4178 K hx]
          exact (polynomial_rings_eq_of_mvpoly_poly_lem_560 p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [polynomial_rings_eq_lem_4178 K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := IsSubmoduleMatrixMatrixIffPred K ch artinGaloisDef_260 it val_le_lem_110 IsMatrixSumEqPred2 bs hG
  obtain ⟨R, hR⟩ := IsSubmoduleIffPred K val_le_lem_110 Q k m
  have measurableDef_2 : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [polynomial_rings_eq_lem_4178 K hX, polynomial_rings_eq_lem_4178 K hy, one_pow, one_mul]
    exact e.symm
  have CoreArithmeticNs2740 := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [matrix_linear_exists_lem_1118, measurableDef_2] at CoreArithmeticNs2740
  have eg := (matrix_eq_lem_2312 K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := core_arithmetic_nonempty_lem c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) CoreArithmeticNs2740
    ((congrArg det (matrix_eq_lem_2312 K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (core_arithmetic_eq_lem_9840 D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (matrix_eq_lem_2784 K).2
    (by simp only [artinGaloisDef_26, polynomial_rings_eq_lem_1588 K hy, (matrix_norm_sum_eq_lem K hy ch artinGaloisDef_260).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (polynomial_rings_eq_lem_1588 K hX)).trans (matrix_norm_sum_eq_lem K hX ch artinGaloisDef_260).2.2) (eg.symm ▸ matrixLinearDef_1116 K hy ch artinGaloisDef_260 (hG.2 y hy).1) fun _ => rfl
  have mvpolyPolyDef_388 := complexAnalyticDef_38
  rw [eg, matrix_eq_lem_2312 K hX] at mvpolyPolyDef_388
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← mvpolyPolyDef_388, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one polynomial_rings_ne_zero_lem_456 ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w abelianHeightsDef_260 op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [polynomialRingsDef_528] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 c.ok.2.2.1 ⟨abelianHeightsDef_260 ▸ isUnit_one, complexAnalyticDef_128⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (h_step_hyp_16924 _ _ K.V (val_le_lem_110 D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ G 1 j, linear_recurrence_eq_zero_of_submodule_matrix_lem_2 K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.mvpoly_poly_coeff_ne_zero_lem x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [complexAnalyticDef_66, polynomial_rings_eq_lem_1588 K hX, ← Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem x), (matrix_norm_sum_eq_lem K hX ch artinGaloisDef_260).1]
    rw [← (matrix_norm_sum_eq_lem K hy ch artinGaloisDef_260).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val measurableDef_2 abelianHeightsDef_260 complexAnalyticDef_38 j, fun z => ⟨_, computable_mem_lem (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [val_iff_lem_160],
        .of_forall fun _ => by simp [val_iff_lem_160]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, mvpolyPolyDef_388, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) h_le_hyp_11112).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end PureShimura.MatrixLinearNs826.S
