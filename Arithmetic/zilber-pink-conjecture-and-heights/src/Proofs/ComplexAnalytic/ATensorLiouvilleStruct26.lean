import Proofs.PolynomialRings.AAnalyticDetDeriv
import Proofs.ComplexAnalytic.AAnalyticAbsExists
import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmetic100

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622 Function
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym mvpolyPolySuppDef_10 IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 ComplexAnalyticNs22 zmodDef_250)

theorem TensorLiouvilleStruct26 (j : IsAnalyticDetDerivLePred) {G : ℕ} {m : Type} [Fintype m] {U : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1134 G m} {v1} {C : MatrixLinearNs2372.MatrixLinearNs1428.ComplexAnalyticNs122 U v1} (h : OptimalSubvarieties.MatrixLinearNs1428.Full U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1 v) = ((ε γ : ℤ) : ℂ) • (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ γ.1 * C.IsPrimeAbsMemPred v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred v = 0
  · exact ⟨1, fun γ v core_arithmetic_eq_lem_15176 => by rw [z _ (U.schemes_curves_eq_lem_248 γ γ.2 v core_arithmetic_eq_lem_15176).1, z v core_arithmetic_eq_lem_15176, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, core_arithmetic_eq_lem_15176, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1 v) = ((ε : ℤ) : ℂ) • (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ γ.1 * C.IsPrimeAbsMemPred v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G, MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ (γ * δ) = MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ γ * MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v core_arithmetic_eq_lem_15176
  rw [Subgroup.coe_mul, (((j.complex_analytic_mem_lem_50 _ _).2 _ (U.schemes_curves_eq_lem_3268 δ δ.2 v core_arithmetic_eq_lem_15176)).2.2.2 _).2, e γ _ (U.schemes_curves_eq_lem_248 δ δ.2 v core_arithmetic_eq_lem_15176).1, e δ v core_arithmetic_eq_lem_15176, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.IsPrimeAbsMemPred v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem deriv_inj_eq_lem {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (polynomial_rings_eq_lem_1434 (matrix_mem_lem_30 _ h) (matrix_mem_lem_30 _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (deriv_eq_lem_422 _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (deriv_eq_lem_422 _ (h _) w'))), i' (_root_.funext fun p => (deriv_eq_lem_422 _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (deriv_eq_lem_422 _ (h' _) w')))]
end
theorem complex_analytic_eq_of_inj_lem_2 {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {val_fld_48 : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : ComplexAnalyticNs22 W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ val_fld_48 v ∘ ι = ξ (v ∘ ι)) : ComplexAnalyticNs22 W' val_fld_48 fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v core_arithmetic_eq_lem_15176 => by
    rw [← p.2 _ (e v core_arithmetic_eq_lem_15176).1, zmodDef_250, zmodDef_250, Polynomial.map_map, ← (e v core_arithmetic_eq_lem_15176).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem poly_eq_lem_260 {E d : Type} {W : Set E} {ξ : E → d → ℂ} : ComplexAnalyticNs22 W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [zmodDef_250]⟩

section
variable {g r L M M' : ℕ} {B : CoreArithmeticNs3622 g} {G : PolynomialRingsNs1390 B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1134 (g + r) m₁} (mu : OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs2462 U₁) (artinGaloisDef_1432 : U₁.Γ = OptimalSubvarieties.artin_galois_eq_lem_4852 g r L)
  {a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂} (polynomial_rings_eq_lem_4404 : ComplexAnalyticNs6.ComplexAnalyticNs74 G.c M a ρ MatrixLinearNs1262 WittSubspaceNs282) {U : ComplexAnalyticNs6.MatrixLinearNs1134 ⟨Fin G.c.N, Fin B.D.n, B.D.core_arithmetic_eq_of_matrix_lem_476 M, G.c.Ω, a, ρ, MatrixLinearNs1262, WittSubspaceNs282, B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem combinatoricsGraphDef_12 {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem polynomial_rings_le_of_nat_deg_lem {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (contDef_18 Sum.inl).continuous).inter (h'.preimage (contDef_18 Sum.inr).continuous)
include mu polynomial_rings_eq_lem_4404 in
theorem ac (γ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166) {v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    ComplexAnalyticNs6.complexAnalyticDef_36 γ v = Sum.elim (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1.1 (v ∘ .inl)) (ComplexAnalyticNs6.complexAnalyticDef_36 (g := ⟨_, _, _, _, a, ρ, MatrixLinearNs1262, WittSubspaceNs282, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.schemes_curves_eq_lem_3268 1 (one_mem _) _ h.2
  (matrix_linear_eq_lem_6006 G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((ComplexAnalyticNs6.complex_analytic_eq_lem_334 _ m).trans (polynomial_rings_eq_lem_4404.1 _ _).1).symm)
def matrix_det_eq_lem : ComplexAnalyticNs6.MatrixLinearNs1134 G.polynomial_rings_eq_lem_2166 (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := polynomial_rings_le_of_nat_deg_lem U₁.isOpen U.isOpen
  schemes_curves_eq_lem_3268 _ _ v h := ⟨mu.mem _ h.1, U.schemes_curves_eq_lem_3268 1 (one_mem _) _ h.2⟩
  schemes_curves_eq_lem_248 γ _ v h := by
    rw [ac mu polynomial_rings_eq_lem_4404 γ h]
    have mvpoly_poly_eq_lem_1986 := U₁.schemes_curves_eq_lem_248 _ (artinGaloisDef_1432.ge γ.1.2) _ h.1
    have polynomial_rings_eq_lem_4406 := U.schemes_curves_eq_lem_248 γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨mvpoly_poly_eq_lem_1986.1, polynomial_rings_eq_lem_4406.1⟩, congrArg₂ Sum.elim mvpoly_poly_eq_lem_1986.2 polynomial_rings_eq_lem_4406.2⟩
  matrix_linear_eq_lem_6810 v h := polynomial_rings_eq_lem_1434 (matrix_mem_lem_30 _ (U₁.matrix_linear_eq_lem_6810 _ h.1)) (matrix_mem_lem_30 _ (U.matrix_linear_eq_lem_6810 _ h.2))
  core_arithmetic_eq_lem_19028 v h := (U₁.core_arithmetic_eq_lem_19028 _ h.1).elim fun _ i₁ => (U.core_arithmetic_eq_lem_19028 _ h.2).elim fun _ i₂ => ⟨_, deriv_inj_eq_lem (U₁.matrix_linear_eq_lem_6810 _ h.1) (U.matrix_linear_eq_lem_6810 _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := U₁.proper _ (hK.image (contDef_18 Sum.inl).continuous)
    obtain ⟨K₂, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := U.proper _ (hK.image (contDef_18 Sum.inr).continuous)
    refine ⟨_, ?_, (polynomial_rings_eq_lem_4406.prod core_arithmetic_le_lem_4402).image combinatoricsGraphDef_12, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mvpoly_poly_eq_lem_1986 hp.1, polynomial_rings_exists_lem_690 hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := polynomial_rings_eq_lem_3516 _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, matrix_linear_eq_lem_12938⟩ := val_fld_2500 _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, artinGaloisDef_1432.le c1⟩, δ), trivial, (_, _), ⟨c2, matrix_linear_eq_lem_12938⟩, (ac mu polynomial_rings_eq_lem_4404 (⟨γ, artinGaloisDef_1432.le c1⟩, δ) h).symm⟩
theorem complex_analytic_eq_lem_892 (sep : ComplexAnalyticNs6.CoreArithmeticNs82 U) : ComplexAnalyticNs6.CoreArithmeticNs82 (matrix_det_eq_lem mu artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, matrix_linear_eq_lem_12938⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, artinGaloisDef_1432.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 matrix_linear_eq_lem_12938).trans
    (ac mu polynomial_rings_eq_lem_4404 (⟨γ, artinGaloisDef_1432.le c1⟩, δ) h).symm)⟩
theorem complex_analytic_exists_lem_16 {P₁ P} (hP₁ : OptimalSubvarieties.MatrixLinearNs1428.IsMvpolyPolyPrimeEqPred U₁ P₁) (hP : ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P) (cn : IsPreconnected U.Ω) (ne : (matrix_det_eq_lem mu artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ).Ω.Nonempty) : ∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred (matrix_det_eq_lem mu artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ) P := by
  set V := matrix_det_eq_lem mu artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v core_arithmetic_eq_lem_15176 =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ combinatoricsGraphDef_12.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have matrix_linear_eq_lem_6810 : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v core_arithmetic_eq_lem_15176 =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, core_arithmetic_eq_lem_15176, n⟩ := n
    exact (matrix_linear_eq_lem_6810 q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc core_arithmetic_eq_lem_15176 ((((matrix_linear_eq_lem_6810 p v core_arithmetic_eq_lem_15176).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds core_arithmetic_eq_lem_15176)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, core_arithmetic_eq_lem_15176.1, rfl⟩ p hp))))
    obtain ⟨v₂, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, core_arithmetic_eq_lem_15176.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩, (congrArg₂ Sum.elim polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690).trans (Sum.elim_comp_inl_inr y)⟩
def poly_coeff_mem_of_mvpoly_lem {c₀} (X : OptimalSubvarieties.MatrixLinearNs1428.ComplexAnalyticNs30 g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : ComplexAnalyticNs6.ComplexAnalyticNs122 U v₂) (h_step_hyp_23602 : C.μ = 1) (h_le_hyp_10430 : ∀ γ, ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (ComplexAnalyticNs6.complexAnalyticDef_36 γ v) = ComplexAnalyticNs6.complexAnalyticDef_30 ℂ γ * C.IsPrimeAbsMemPred v)
    (hε : ∀ γ : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L, ∀ v ∈ X.U.Ω, X.C.IsPrimeAbsMemPred (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ γ.1 * X.C.IsPrimeAbsMemPred v)) :
    ComplexAnalyticNs6.ComplexAnalyticNs122 (matrix_det_eq_lem X.mu X.artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ) (Sum.elim v₁ v₂) where
  IsPrimeAbsMemPred v := fromBlocks (X.C.IsPrimeAbsMemPred (v ∘ .inl)) 0 0 (C.IsPrimeAbsMemPred (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  val_fld_4678 := matrix_abs_eq_lem_26 (fun i k _ h => matrix_mem_lem_30 _ (X.C.val_fld_4678 i k _ h.1)) fun i k _ h => matrix_mem_lem_30 _ (C.val_fld_4678 i k _ h.2)
  zmod_eq_lem_226 γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, polynomial_rings_eq_lem_5412, sum_mem_lem_1478, ac X.mu polynomial_rings_eq_lem_4404 γ h, smul_mul_assoc, ← hε _ _ h.1, ← (polynomial_rings_eq_lem_4404.1 γ.2 0).2]
    exact congrArg _ (h_le_hyp_10430 _ _ h.2)⟩
  flag v h := by
    have mvpoly_poly_eq_lem_1986 := X.C.flag _ h.1
    have polynomial_rings_eq_lem_4406 : _ * WittSubspaceNs282.map _ * _ * _ = _ := C.flag _ h.2
    rw [(polynomial_rings_eq_lem_4404.2 _).2] at polynomial_rings_eq_lem_4406
    change (1 - fromBlocks _ 0 0 _) * G.WittSubspaceNs282.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, complex_analytic_eq_lem_8, complex_analytic_eq_lem_8, sum_mem_lem_1478, sum_mem_lem_1478, sum_mem_lem_1478, polynomial_rings_eq_lem_4406, ← fromBlocks_toBlocks (X.C.IsPrimeAbsMemPred _), mvpoly_poly_eq_lem_1986]
    simp [fromBlocks_multiply]
  isOpen := polynomial_rings_le_of_nat_deg_lem X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  artin_galois_eq_lem_7100 _ h := deriv_inj_eq_lem (X.U.matrix_linear_eq_lem_6810 _ (X.C.sub h.1)) (U.matrix_linear_eq_lem_6810 _ (C.sub h.2)) (X.C.artin_galois_eq_lem_7100 _ h.1) (C.artin_galois_eq_lem_7100 _ h.2)
  analytic_fld_6 := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  prop_fld_1390 k := k.rec (fun k => matrix_abs_eq_lem_26 (fun i l _ h => matrix_mem_lem_30 _ (X.C.prop_fld_1390 k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => matrix_abs_eq_lem_26 (fun _ _ => analyticOnNhd_const) fun i l _ h => matrix_mem_lem_30 _ (C.prop_fld_1390 k i l _ h.2)
  conn v h w := by
    have mvpoly_poly_eq_lem_1986 := X.C.conn _ h.1 (w ∘ .inl)
    have polynomial_rings_eq_lem_4406 := C.conn _ h.2 (w ∘ .inr)
    simp only [h_step_hyp_23602, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 ⊢
    rw [abs_lt_lem_38, show convexMeasureDef_96 ℂ (fun y => X.C.IsPrimeAbsMemPred (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => deriv_eq_lem_422 _ (X.C.val_fld_4678 i k _ (X.C.sub h.1)) w).trans mvpoly_poly_eq_lem_1986, show convexMeasureDef_96 ℂ (fun y => C.IsPrimeAbsMemPred (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => deriv_eq_lem_422 _ (C.val_fld_4678 i k _ (C.sub h.2)) w).trans polynomial_rings_eq_lem_4406, ← sum_mem_lem_1478, Fintype.sum_sum_type]
    simp only [← deriv_eq_lem_422 _ (analyticAt_pi_iff.1 (X.U.matrix_linear_eq_lem_6810 _ (X.C.sub h.1)) _), ← deriv_eq_lem_422 _ (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, matrix_det_eq_lem]
  abs_eq_lem_1334 := by
    rintro (l | l)
    exacts [complex_analytic_eq_of_inj_lem_2 Sum.inl_injective (X.C.abs_eq_lem_1334 l) fun _ h => ⟨h.1, rfl⟩, complex_analytic_eq_of_inj_lem_2 Sum.inr_injective (C.abs_eq_lem_1334 l) fun _ h => ⟨h.2, rfl⟩]
  prop_fld_1152 := by
    rintro (k | k) (i | i) (l | l)
    exacts [complex_analytic_eq_of_inj_lem_2 Sum.inl_injective (X.C.prop_fld_1152 k i l) fun _ h => ⟨h.1, rfl⟩, poly_eq_lem_260, poly_eq_lem_260, poly_eq_lem_260, poly_eq_lem_260, poly_eq_lem_260, poly_eq_lem_260,
      complex_analytic_eq_of_inj_lem_2 Sum.inr_injective (C.prop_fld_1152 k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem complex_analytic_eq_lem_214 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) : IsWittSubspaceExistsPred196 := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := TensorLiouvilleStruct26 j X.full X.artinGaloisDef_1432
  obtain ⟨G, rfl⟩ := polynomial_rings_eq_lem_1010 a x j g r L M B ε
  obtain ⟨a₂, ρ₂, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := polynomial_rings_exists_lem_22 G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, witt_subspace_eq_lem_2272⟩ := ComplexAnalyticNs6.coreArithmeticDef_100 hB.model hz.2 n0
  obtain ⟨U, hΓ, h_step_hyp_61992, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have norm_exists_lem_166 := G.c.bij.2 _ hz.2
  have log_sum_prod_exists_lem : G.c.cd z.2 ∈ U.Ω := h_step_hyp_61992 ▸ ⟨norm_exists_lem_166.1, by rwa [Set.mem_preimage, norm_exists_lem_166.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, log_sum_prod_exists_lem⟩
  obtain ⟨f, hf⟩ := im _ log_sum_prod_exists_lem
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ k₀ (G.c.pt v) k := fun v core_arithmetic_eq_lem_15176 =>
    ⟨Finset.prod_ne_zero_iff.1 (h_step_hyp_61992.subset core_arithmetic_eq_lem_15176).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, polynomialRingsDef_244, h_step_hyp_23602, h_le_hyp_10430⟩ := complex_analytic_eq_of_deriv_inj_lem x.ch x.aut j.matrix_linear_mem_lem_394 x.mod x.polynomial_rings_eq_lem_2490 B.D G.c M a₂ ρ₂ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ log_sum_prod_exists_lem hf
  exact ⟨G, matrix_det_eq_lem X.mu X.artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ, _, poly_coeff_mem_of_mvpoly_lem polynomial_rings_eq_lem_4404 hΓ X m1 C h_step_hyp_23602 h_le_hyp_10430 hε, Prod.ext (MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 hz.1.1) norm_exists_lem_166.2.1, rfl, complex_analytic_eq_lem_892 X.mu X.artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ sep,
    complex_analytic_exists_lem_16 X.mu X.artinGaloisDef_1432 polynomial_rings_eq_lem_4404 hΓ X.complex_analytic_exists_of_deriv_inj_lem hP cn ⟨Sum.elim (mvpolyPolySuppDef_10 z.1) (G.c.cd z.2), m1, log_sum_prod_exists_lem⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun polynomialRingsDef_244 p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end MixedShimura.A
