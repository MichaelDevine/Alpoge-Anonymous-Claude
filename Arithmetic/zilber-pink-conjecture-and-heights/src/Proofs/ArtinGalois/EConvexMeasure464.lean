import Proofs.PolynomialRings.EIdealAbsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312 polynomial_rings_exists_lem_2 poly_exp_le_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)

section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m n m₀ l Y : ℕ} {ζ : ℂ} {I : CoreArithmeticNs30 C m} {g : CoreArithmeticNs1034} {Λ : CoreArithmeticNs428 C ζ m₀ l Y} {R : CoreArithmeticInjNs2 D g}
  {L : Type} [Field L] [CharZero L] (G : CoreArithmeticNs3620 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def convexMeasureDef_464 (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨i, rfl⟩))⟩
def absDef_14 (j : Bool) (a : Λ.A) : G.K T ξ :=
  ⟨G.U j a, IntermediateField.subset_adjoin _ _ (j.rec (.inl (.inr ⟨a, rfl⟩)) (.inr ⟨a, rfl⟩))⟩
def CoreArithmeticNs226 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem artin_galois_iff_lem_296 {σ σ' : L ≃ₐ[CoreArithmeticNs98 T] L} {p p' : MatrixLinearNs1090 g n m} (h : IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (σ a)) p)
    (h' : IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (σ' a)) p') : tensor_liouville_le_lem_2 (G.K T ξ) σ = tensor_liouville_le_lem_2 (G.K T ξ) σ' ↔
      p.2.2 = p'.2.2 ∧ ∀ j, Λ.U I.c₀ (R.pt j p.2.1) = Λ.U I.c₀ (R.pt j p'.2.1) := by
  refine ⟨fun e => ?_, fun e => IntermediateField.adjoin_algHom_ext (CoreArithmeticNs98 T) fun x hx => G.j.injective ?_⟩
  · have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    exact ⟨funext fun i => (h.2.1 i).trans ((e' (convexMeasureDef_464 G T ξ i)).trans (h'.2.1 i).symm),
      fun j => funext fun a => (h.2.2 j a).symm.trans ((e' (absDef_14 G T ξ j a)).trans (h'.2.2 j a))⟩
  have := fun j a => (h.2.2 j a).trans ((congrFun (e.2 j) a).trans (h'.2.2 j a).symm)
  rcases hx with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [(h.2.1 i).symm.trans ((congrFun e.1 i).trans (h'.2.1 i)), this _ a, this _ a]

variable (I) in
theorem val_iff_lem_148 (O : ValuationSubring L) (σ : L ≃ₐ[CoreArithmeticNs98 T] L) (v v' : CoreArithmeticNs1920 D.n (ZMod l)) :
    ((CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)).valuation (convexMeasureDef_464 G T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (∀ g, MatrixLinearNs100 Λ (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)) g ↔ MatrixLinearNs100 Λ G.U (mvpoly_poly_coeff_ne_zero_lem O σ) g) ∧
    (CoreArithmeticNs170 Λ v v' (convexMeasureDef_464 G T ξ) (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ O (tensor_liouville_le_lem_2 _ σ)) I.t ↔ CoreArithmeticNs170 Λ v v' ξ G.U (mvpoly_poly_coeff_ne_zero_lem O σ) I.t) :=
  ⟨(norm_lt_of_prime_lem (Λ := Λ) (m := m) (tensor_liouville_le_lem_2 (G.K T ξ) σ : G.K T ξ →+* L) O).1 _,
    ((norm_lt_of_prime_lem (algebraMap (G.K T ξ) L) (mvpoly_poly_coeff_ne_zero_lem O σ)).2 (absDef_14 G T ξ)).imp_right fun h => h v v' (convexMeasureDef_464 G T ξ) I.t⟩

theorem val_iff_lem_468 (O : ValuationSubring ℂ) {σ : L ≃ₐ[CoreArithmeticNs98 T] L} {p : MatrixLinearNs1090 g n m} (h : IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (σ a)) p)
    (v v' : CoreArithmeticNs1920 D.n (ZMod l)) :
    ((CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)).valuation (convexMeasureDef_464 G T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (∀ g, MatrixLinearNs100 Λ (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)) g ↔ MatrixLinearNs100 Λ (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O g) ∧
    (CoreArithmeticNs170 Λ v v' (convexMeasureDef_464 G T ξ) (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ (O.comap G.j) (tensor_liouville_le_lem_2 _ σ)) I.t ↔
      CoreArithmeticNs170 Λ v v' p.2.2 (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O I.t) := by
  rw [show (fun j => Λ.U I.c₀ (R.pt j p.2.1)) = _ from (funext₂ h.2.2).symm, show p.2.2 = _ from funext h.2.1]
  exact (norm_lt_of_prime_lem (G.j.comp (tensor_liouville_le_lem_2 (G.K T ξ) σ : G.K T ξ →+* L)) O).imp (· _) fun k =>
    (k (absDef_14 G T ξ)).imp_right fun k => k v v' (convexMeasureDef_464 G T ξ) I.t
end

set_option maxHeartbeats 800000 in
theorem polynomial_rings_lt_lem_186 : IsArtinGaloisEqPred1822 := by
  intro h_step_hyp_54846 h_step_hyp_38036 h_step_hyp_20708 h_step_hyp_53324 h_step_hyp_1770 h_step_hyp_63408 val_fld_2644 h_step_hyp_36030 h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 h_eq_hyp_1224 h_le_hyp_10746 val_fld_6038 D C ζ hasDerivDef_8 m n norm_le_lem_740
  classical
  obtain ⟨c1, h_step_hyp_38036⟩ := h_step_hyp_38036 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨c2, h_step_hyp_20708⟩ := h_step_hyp_20708 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_54846⟩ := h_step_hyp_54846 D c2 (Fin n)
  obtain ⟨_, h_step_hyp_53324⟩ := h_step_hyp_53324 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_1770⟩ := h_step_hyp_1770 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_63408⟩ := h_step_hyp_63408 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, val_fld_2644⟩ := val_fld_2644 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_36030⟩ := h_step_hyp_36030 D C ζ hasDerivDef_8 m n norm_le_lem_740
  refine ⟨(c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + matrix_linear_eq_lem_12938, ?_⟩
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD IsConvexMeasureExistsPred82 matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 hN
  have PolynomialRingsNs1210 := hD.two
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, MatrixLinearNs904, 𝒮, Γ, hC, s, hs, s1, rfl, witt_subspace_eq_lem_3180⟩ := h_step_hyp_38036 L I T ξ x S X Z ev N hD ((tensorPower (by omega)).trans IsConvexMeasureExistsPred82)
  replace hC := polynomial_rings_le_lem_140 hC (tensorPower (Nat.le_add_right c1 1))
  have h_le_hyp_7826 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, convex_measure_exists_lem_240, M, hP, hG⟩ := h_step_hyp_54846 g R (Fin m) (X ^ (c1 + 1) : ℕ) (mvpolyPolyMvpolyDef_4 MatrixLinearNs904) 𝒮 Γ (by exact_mod_cast PolynomialRingsNs1210.trans h_le_hyp_7826)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) MatrixLinearNs904, by simp [mvpolyPolyMvpolyDef_4]⟩ hC.polynomial_rings_iff_lem_290.1 hC.polynomial_rings_iff_lem_290.2.1 hC.polynomial_rings_iff_lem_290.2.2.2 hC.polynomial_rings_iff_lem_290.2.2.1
    (h_step_hyp_20708 L I T ξ S X Z ev N _ MatrixLinearNs904 g R 𝒮 Γ hD.mod PolynomialRingsNs1210 h_le_hyp_7826 hC)
  have hL := val_fld_2644 L I T ξ X _ MatrixLinearNs904 g R 𝒮 Γ r y k β convex_measure_exists_lem_240 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) → I.t → IsPolynomialRingsExistsPred118 I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, tot_deg_exists_of_mvpoly_poly_lem_8⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := mvpoly_poly_le_lem_312 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_24 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (MatrixLinearNs2372.CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ tot_deg_exists_of_mvpoly_poly_lem_8 Q), hD.mod.mvpoly_poly_eq_lem_994, e, zero_mul]
    exact (hC.polynomial_rings_iff_lem_290.1.mem s hs).1 (by simp [mvpolyPolyMvpolyDef_446, mvpolyPolyMvpolyDef_4, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.mvpoly_poly_eq_lem_994, e, MatrixLinearNs2372.CurveReduction.artin_galois_eq_zero_lem_6])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_hyp_7826)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 hN' with polynomial_rings_eq_of_mvpoly_poly_lem_560 | ⟨CoreArithmeticNs1070, h_step_hyp_13798, h_step_hyp_52570, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixLinearNs904, CoreArithmeticNs1070, hC.nd.1, hC.nd.2.2.trans (tensorPower (by omega)), h_step_hyp_13798, (MatrixLinearNs2372.ComplexAnalyticNs108.artin_galois_le_of_exp_lem PolynomialRingsNs1210 h_step_hyp_52570).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp idealNormIdealDiscrDef_2 WittSubspaceNs1126 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) →
      ArtinGaloisClosureNs K matrix_linear_eq_lem_12938 fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp idealNormIdealDiscrDef_2 i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp idealNormIdealDiscrDef_2 i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.mvpoly_poly_eq_lem_994, a, MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_14 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (tot_deg_exists_of_mvpoly_poly_lem_8 _), hD.mod.mvpoly_poly_eq_lem_994, hD.mod.mvpoly_poly_eq_lem_994, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (core_arithmetic_eq_lem_21138 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, tensor_liouville_eq_lem_620, IsMatrixLinearEqPred1310, hO, h_eq_hyp_2228⟩ := h_step_hyp_13296 n r y hP.pos hP.ind
  have uH := h_eq_hyp_2228.1
  obtain ⟨q₀, hq₀⟩ := val_fld_6038 _ _ _ _ 𝒮 Γ hC.polynomial_rings_iff_lem_290.1 hC.polynomial_rings_iff_lem_290.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, ideal_prime_val_lt_lem, hφ, hσ, val_fld_3884⟩ := h_step_hyp_1770 L I T ξ _ MatrixLinearNs904 g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ tensor_liouville_eq_lem_620
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, e1⟩ := hφ s hs
  have eT : (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) = fun j => val ev (T j) := funext fun j =>
    (mvpoly_poly_le_lem_312 (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) j).symm.trans (by rw [← e1.1, s1, mvpoly_poly_le_lem_312])
  haveI := (h_step_hyp_53324 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod PolynomialRingsNs1210 ok).2.1
  have matrix_linear_eventually_lem_124 : MatrixLinearNs2372.CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) (IsMatrixLinearEqPred1310.comap G.j) := fun x => by
    have e : G.j (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 (fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvpolyPolyDef_146 T) = mvpolyPolyDef_146 fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun ideal_prime_val_lt_lem.1 (finSuccEquiv n i)
        rw [mvpoly_poly_le_lem_312] at this
        simpa [mvpolyPolyDef_146] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(norm_lt_of_prime_lem (Λ := Λ) (m := m) G.j IsMatrixLinearEqPred1310).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (convex_measure_eq_lem_4730 r y u₀, IsAbsEqPred26 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.polynomial_rings_iff_lem_290.1.schemes_curves_eq_lem_248 _ γ.2 _ ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH)
  choose σ σa h_step_hyp_22800 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), IsAbsEqPred26 (x * a).1 (β i u₀) = IsAbsEqPred26 x.1 (IsAbsEqPred26 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g _).2 a.1 (polynomial_rings_mem_lem_94 hC ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' b) →
      tensor_liouville_le_lem_2 (G.K T ξ) (σ i (x * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (polynomial_rings_eq_lem_7112 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (polynomial_rings_eq_lem_7112 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_step_hyp_61650 : ∀ i (a : Γ), ∀ h ∈ H, tensor_liouville_le_lem_2 (G.K T ξ) (σ i (h * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (polynomial_rings_eq_lem_7112 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
    ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 _ σ
  have hI' : (⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := val_fld_3884 s' h1
      obtain rfl : convex_measure_eq_lem_4730 r y u₀ = w := ideal_prime_val_lt_lem.1.trans (by simpa only [MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_5568] using up.1.symm)
      obtain ⟨β', mvpoly_poly_eq_lem_1986, rfl⟩ := hP.monoAbsDef u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' mvpoly_poly_eq_lem_1986
      exact ⟨i, ⟨γ, hγ⟩, (artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124⟩ := h_step_hyp_21178 n L T hb (G.K T ξ) _ I₀ matrix_linear_eventually_lem_124 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_step_hyp_22800 i 1).2.1 I.z
    rw [this]; simpa using x0
  have measurable_tendsto_eq_fld : ∀ i, IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s := fun i h => by
    have polynomial_rings_eq_lem_3548 := (hL i).1
    obtain ⟨s, -, h2⟩ := h_step_hyp_45604 _ r y _ polynomial_rings_eq_lem_3548 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_eq_hyp_2228.2.2 _ _ _ _ (poly_exp_le_lem r y).1 polynomial_rings_eq_lem_3548 (poly_exp_le_lem r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have core_arithmetic_eq_lem_12530 := fun i (γ : Γ) v' (h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_hyp_36030 L I T ξ _ MatrixLinearNs904 g R 𝒮 Γ r y (β i) (convex_measure_exists_lem_240 i) (M i) γ (κ i) u₀ IsMatrixLinearEqPred1310 m₀ l Y Λ (matrix_linear_exists_lem_470 l v) v' hC (hP.matrix_linear_le_of_matrix_lem_2 i) h_eq_hyp_2228 lp
      (hP.convex_measure_exists_lem_240 i).2.2 (hP.threeSiteGhzOrWittVar i false) (hκ i (measurable_tendsto_eq_fld i h))
  refine ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, IsMatrixLinearEqPred1310.comap G.j, { hD with mod := { hD.mod with
      mvpoly_poly_eq_lem_994 := fun i => by rw [← e1.2.1 i, witt_subspace_eq_lem_3180]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_step_hyp_63408 L I T ξ _ S X Z ev N _ MatrixLinearNs904 g R 𝒮 Γ m₀ l Y Λ G hD hC WittSubspaceNs1126 ok, matrix_linear_eventually_lem_124, fun IsMatrixLinearExistsPred212 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := PolynomialRingsNs1186 (tensor_liouville_le_lem_2 _ s')
    have e : CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) (tensor_liouville_le_lem_2 _ s') = CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := val_iff_lem_148 I G T ξ (IsMatrixLinearEqPred1310.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i γ) 1 1
    rw [e] at a
    exact ((core_arithmetic_eq_lem_12530 i γ 1 (b.1.1 (a.1.2 h))).1 IsMatrixLinearExistsPred212).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
      (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι).valuation (convexMeasureDef_464 G T ξ I.z) < 1 ∧
        CoreArithmeticNs170 Λ (matrix_linear_exists_lem_470 l v) v' (convexMeasureDef_464 G T ξ) (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι) I.t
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
        · exact h_eq_hyp_1224 Γ _ (fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) (fun γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (M i) γ I.t) B K matrix_linear_eq_lem_12938 H (eqv i i)
            (h_step_hyp_61650 i) (fun a ha => (core_arithmetic_eq_lem_12530 i a v' h).2
            ((val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) (matrix_linear_exists_lem_470 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (measurable_tendsto_eq_fld i h))
        · have : ((B : Set _) ∩ Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) (matrix_linear_exists_lem_470 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := val_iff_lem_148 I G T ξ (IsMatrixLinearEqPred1310.comap G.j) s' (matrix_linear_exists_lem_470 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩

end PureShimura.H.E
