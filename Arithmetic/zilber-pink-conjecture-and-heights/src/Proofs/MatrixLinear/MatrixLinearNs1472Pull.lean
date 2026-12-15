import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq
import Proofs.ConvexMeasure.QContNormEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78.MatrixLinearNs1472
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial Filter Topology Set OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open OptimalSubvarieties (co absDef_574 tensorLiouvilleDef_74)
open CoreArithmeticNs1418 (PolynomialRingsNs232 E PolynomialRingsNs2300 Le)
open PureShimuraBounds.B (TensorLiouvilleUltraNs)
open ArtinGaloisNs298.A (IsCoreArithmeticLePred110)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : PolynomialRingsNs232 univ δ P) : ∃ P', PolynomialRingsNs232 univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem polynomial_rings_eq_lem_3250 (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, PolynomialRingsNs232 univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : PolynomialRingsNs2300 Y θ univ δ W :=
  ⟨{P | PolynomialRingsNs232 univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem core_arithmetic_eq_zero_lem_70 {P : MvPolynomial κ ℂ} (h : PolynomialRingsNs232 univ δ P) {x y} (p : ConvexMeasureNs1122 x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; convex_measure_eq_zero_lem_1000 (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem card_prop_lem_84 {𝒯} (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 Y θ 𝒯) (hS : MatrixLinearNs2372.F.Subvariety Y (polynomial_rings_iff_lem_218 θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : ArtinGaloisNs298.ArtinGaloisNs3186 θ (MatrixLinearNs2372.F.dim Y (polynomial_rings_iff_lem_218 θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, ConvexMeasureNs1122 (θ z) (θ p)) :
    TensorLiouvilleUltraNs W θ ((ω ^ IsCoreArithmeticLePred110 (Fintype.card κ) + 1) ^ IsCoreArithmeticLePred110 (Fintype.card κ)) := fun U F P hF hP => by
  have sY := computable_eq_lem_108 hS.1
  have n0 := (fx.val_fld_2810 _ _ _ (fx.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1).1
  have cl : ∀ Z, MatrixLinearNs2372.F.Closed2 S (polynomial_rings_iff_lem_218 θ) Z ↔ MatrixLinearNs2372.F.Closed2 Y (polynomial_rings_iff_lem_218 θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨core_arithmetic_eq_lem_5108 ((computable_eq_lem_108 h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => polynomial_rings_exists_lem_650 h s n) fun s => (polynomial_rings_exists_lem_650 hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (computable_eq_lem_108 h u), z.2.2⟩,
      computable_eq_lem_108 h⟩, fun h => core_arithmetic_eq_lem_5108 h.2 fun p m n => polynomial_rings_exists_lem_650 h.1 (sY m) n⟩
  have schemesCurvesDef_666 : ∀ Z ⊆ S, MatrixLinearNs2372.F.Subvariety S (polynomial_rings_iff_lem_218 θ) Z ↔ MatrixLinearNs2372.F.Subvariety Y (polynomial_rings_iff_lem_218 θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have idealDef_180 : MatrixLinearNs2372.F.ArtinGaloisNs80 S θ 𝒯 := ⟨fun p m => mvpolyPolyDef_182.ne p (sY m), fun p m => mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := mvpolyPolyDef_182.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := polynomial_rings_exists_lem_650 hS.1 m n
    exact d ((core_arithmetic_eq_zero_lem_70 ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show MatrixLinearNs2372.F.dim S (polynomial_rings_iff_lem_218 θ) S = MatrixLinearNs2372.F.dim Y (polynomial_rings_iff_lem_218 θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (schemesCurvesDef_666 _))] at hd
  have n1 := fx.val_fld_2810 _ _ _ (fx.val_fld_4112 _ _ _ _ _ idealDef_180).1
  have linear_recurrence_eq_lem_476 : ω ≤ ω ^ IsCoreArithmeticLePred110 (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (ArtinGaloisNs298.A.artin_galois_le_lem_3174 _)).ne' ω
  have matrix_linear_eq_lem_2250 : PolynomialRingsNs2300 S θ univ (ω ^ IsCoreArithmeticLePred110 (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := polynomial_rings_eq_lem_3250 (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : MatrixLinearNs2372.F.Closed2 S (polynomial_rings_iff_lem_218 θ) {p ∈ S | θ p ∈ U} := core_arithmetic_eq_lem_5108 (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := matrix_linear_eq_lem_2250
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := fun {p} m => abs_le_lem_6 idealDef_180.ne (p := p) m
  have i : ∀ {x Z}, MatrixLinearNs2372.F.Closed2 S (polynomial_rings_iff_lem_218 θ) Z → x ∈ Z → {q ∈ S | ConvexMeasureNs1122 (θ x) (θ q)} ⊆ Z := fun c u q v => (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | ConvexMeasureNs1122 (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, combinatorics_graph_eq_lem_5790 _⟩).2) (n1.2.1 _ cc).1)).trans
      (ArtinGaloisNs298.A.computable_eq_lem_1272 fx idealDef_180 (ArtinGaloisNs298.A.card_prop_lem_70 fx idealDef_180 ((schemesCurvesDef_666 S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (linear_recurrence_eq_lem_476.trans (Nat.le_succ _))) matrix_linear_eq_lem_2250).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | ConvexMeasureNs1122 (θ x) (θ q)} := ⟨m, combinatorics_graph_eq_lem_5790 _⟩
  refine ⟨⟨⟨linear_recurrence_eq_zero_of_submodule_matrix_lem_4 m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | ConvexMeasureNs1122 (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hF q c ((witt_subspace_mem_lem_272 cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, rfl⟩, i (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (l y2)) ⟨l c, h_val_hyp_172⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 m) ((witt_subspace_mem_lem_272 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem matrix_linear_iff_lem_52 {x y} : ConvexMeasureNs1122 (L x) (L y) ↔ ConvexMeasureNs1122 x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem matrix_linear_eq_lem_10720 {u : A → ℂ} (h : CoreArithmeticNs2000 W θ k u) : CoreArithmeticNs2000 W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem polynomial_rings_exists_lem_264 (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : TensorLiouvilleUltraNs W θ δ) : TensorLiouvilleUltraNs W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, ConvexMeasureNs1122 (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, matrix_linear_iff_lem_52 i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ combinatorics_graph_eq_lem_5790 _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ core_arithmetic_le_lem_1694, (m y y2).1, by rwa [(m y y2).2, (m z w).2, matrix_linear_iff_lem_52 i] at h_val_hyp_172⟩
end

def IsConvexMeasureExistsPred2 : PolynomialRingsNs280 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem matrix_linear_mem_of_submodule_lem_154 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrix_linear_exists_of_lin_indep_matrix_lem : IsSubmoduleAbsExistsPred50) (l1 : IsFinrankIffPred4) (core_arithmetic_eq_lem_23888 : IsPolynomialRingsEqPred1482) (sep : IsPolyCoeffNatDegNeZeroPred8) {g r M Δ k : ℕ} (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M) {𝔥} {T : ArtinGaloisNs1088 (g + r)}
    (ad : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) {u : ArtinGaloisNs1088 (g + r) → ℂ} (fb : TensorLiouvilleUltraNs (OptimalSubvarieties.submoduleAbsDef 𝔥 T) (co M) Δ) (linear_recurrence_eq_lem_476 : 0 < k)
    (matrix_linear_eq_lem_6810 : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → ArtinGaloisNs1088 (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : CoreArithmeticNs2000 (OptimalSubvarieties.submoduleAbsDef 𝔥 T) (co M) k u) {p} (m : p ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, PolynomialRingsNs232 univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := matrix_linear_exists_of_lin_indep_matrix_lem g IsConvexMeasureExistsPred2
  have : Subsingleton (IsPolynomialRingsEqPred490 B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have abelian_heights_eq_lem_2914 := lv.core_arithmetic_le_lem_20 three_pos (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := poly_prop_of_coeff_lem_4 B.D M lv.1 abelian_heights_eq_lem_2914
  obtain ⟨⟨-, -, ⟨_, _, tac_step_4⟩, -⟩, ⟨_, mvpolyPolyDef_182⟩, -, al⟩ := core_arithmetic_eq_lem_23888 g M lv r B _ θ _ bs
  have sumDef_200 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, ideal_zmod_eventually_lem⟩ := Function.ne_iff.1 (bs.model.ne _ sumDef_200)
  have combinatorics_graph_mem_lem_228 : ∀ z : B.P r, z.1 ∈ absDef_574 g r → B.IsMatrixLinearLePred z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ sumDef_200⟩).1.2.1
  have norm_sum_eq_lem_28 := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, combinatorics_graph_mem_lem_228 _ ad.1, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩).1
  have w : ∀ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 T, (z, B.D.y₀) ∈ submoduleAbsDef (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, combinatorics_graph_mem_lem_228 _ h.1, L.matrix_linear_mem_lem_2534⟩
  let L : (tensorLiouvilleDef_74 g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : tensorLiouvilleDef_74 g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ ideal_zmod_eventually_lem (congrFun e (c, j))
  have e : ∀ z : B.P r, artin_galois_exists_lem_240 (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ submoduleAbsDef (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 abelian_heights_eq_lem_2914 tac_step_4 bs mvpolyPolyDef_182 norm_sum_eq_lem_28 (al _ _ norm_sum_eq_lem_28).1
    (polynomial_rings_exists_lem_264 i t (fun z h => ⟨_, w z h, rfl⟩) fb) linear_recurrence_eq_lem_476 (fun ι _ Φ v a b => matrix_linear_eq_lem_6810 ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (matrix_linear_eq_lem_10720 i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem matrix_linear_eq_lem_5350 {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (IsCoreArithmeticLePred110 n) :=
  (Le.pow .abelian_heights_le_lem_14 ((Le.add (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14).mul (Le.add (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14))).mul (Le.pow (Le.add (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)
theorem matrix_linear_prop_lem_844 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (matrix_linear_exists_of_lin_indep_matrix_lem : IsSubmoduleAbsExistsPred50) (l1 : IsFinrankIffPred4) (core_arithmetic_eq_lem_23888 : IsPolynomialRingsEqPred1482)
    (lm : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M → OptimalSubvarieties.MatrixLinearNs192.MatrixLinearNs2280 g M ∧ OptimalSubvarieties.MatrixLinearNs192.IsMatrixLinearExistsPred280 g M) (dg : ArtinGaloisNs298.IsNcardAbsLePred32) (matrixLinearDef_1116 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) : IsPolynomialRingsEqPred674 := by
  intro fst sec sr deriv_norm_integral_le_lem_2 sep hh F matrixLinearDef_1292 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have core_arithmetic_le_lem_1406 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M core_arithmetic_le_lem_1406).1
  have polynomialRingsDef_390 := lv.core_arithmetic_le_lem_1050
  have matrixDef_32 := polynomial_rings_eq_lem_2330.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : CoreArithmeticNs1418.ContainsSpecialLinear N := lv.absProdDef_2.mono (by omega)
  have linear_recurrence_eq_lem_96 : E 95 M ≤ E 95 N := CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨linear_recurrence_eq_lem_96, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 95 (by omega)⟩
  obtain ⟨a₂, a2, j, mvpolyPolyDef_950, 𝒥, sc, matrix_linear_eq_lem_7418⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R polynomial_rings_eq_lem_2330 cs mvpoly_poly_le_of_submodule_lem q0 matrixDef_730 bal lv
  obtain ⟨𝒟, ε, scheme_eq_lem_284, d⟩ := OptimalSubvarieties.MatrixLinearNs192.artin_galois_exists_lem_476 a.l a.b (r := r + 0) lm (bN.E 95) ⟨linear_recurrence_eq_lem_96, CoreArithmeticNs1418.core_arithmetic_le_lem_5026 95 (by omega)⟩
  have IsZmodEqPred32 : ArtinGaloisNs298.ArtinGaloisNs3186 _ (MatrixLinearNs2372.F.dim _ (MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred32 𝒟.θ univ) _) _ _ := (dg _ M core_arithmetic_le_lem_1406 _ _ 𝒟 _ scheme_eq_lem_284 _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have coreArithmeticDef_926 := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le scheme_eq_lem_284.2.1
  rw [OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 ε d, CoreArithmeticNs1418.abs_le_lem_1444, CoreArithmeticNs1418.abs_le_lem_1444] at IsZmodEqPred32
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at a1 fs coreArithmeticDef_926
  have mvpoly_poly_eq_lem_1986 : E 1 (R + M) ≤ E (1 + 95) N := CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 (by omega))
  have polynomial_rings_eq_lem_3516 : E 3 R ≤ E (1 + 95) N := CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_le_lem_1746 3 (by omega))
  have abelianHeightsDef_260 : Fintype.card (tensorLiouvilleDef_74 (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := CoreArithmeticNs1418.matrix_linear_eq_lem_192 bN (Le.add (.coreArithmeticDef_56 (CoreArithmeticNs1418.up coreArithmeticDef_926)) .abelian_heights_le_lem_14)
  replace IsZmodEqPred32 := ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (OptimalSubvarieties.MatrixLinearNs192.artin_galois_prop_lem_2794 ε d IsZmodEqPred32) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 126) bN (Le.pow (Le.add (.coreArithmeticDef_56
    (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_le_lem_1746 2 (show R ≤ N by omega)))) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 (CoreArithmeticNs1418.up le_rfl))))
  obtain ⟨⟨_, mvpolyPolyDef_182⟩, -⟩ := a.b.val_fld_2890 _ (r + 0) M _ _ lm.good
  have coreArithmeticDef_2492 := a.b.val_fld_5832 _ (r + 0) M _ _ lm.good
  have coreArithmeticDef_2286 := (lm.polynomial_rings_eq_lem_4332 _ _ _ ad).1
  have h_step_hyp_39778 : OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀) ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 _ _ M) (OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀)) := fun z h =>
    (coreArithmeticDef_2492.sep z h.1 z h.1 (combinatorics_graph_eq_lem_5790 _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 _ _ M) (OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀)), ∃ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀), ConvexMeasureNs1122 (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((coreArithmeticDef_2492.mem γ).1 u).2 z h.1⟩
  have fb := card_prop_lem_84 fx mvpolyPolyDef_182 coreArithmeticDef_2286 abelianHeightsDef_260 IsZmodEqPred32 h_step_hyp_39778 on
  obtain ⟨𝒢, g1, g2⟩ := ArtinGaloisNs298.A.card_prop_lem_8 fx mvpolyPolyDef_182 coreArithmeticDef_2286 abelianHeightsDef_260 IsZmodEqPred32
  have h_eq_hyp_4270 := fun j => matrix_linear_eq_lem_5350 (j := j) (Nat.le_of_add_right_le abelianHeightsDef_260)
  have contDef_4 := fun j => Le.pow (Le.coreArithmeticDef_56 (le_refl (E (126 + 1) N))) (h_eq_hyp_4270 j)
  have mvpolyPolyProdDef_8 : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, co M (sumDef_8 e τ μ) = L (artin_galois_exists_lem_240 (co M) (fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := matrix_linear_eq_lem_7418 _ (mvpolyPolyProdDef_8 μ u).2
    refine (p1 _ (mvpolyPolyProdDef_8 μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine ArtinGaloisNs298.A.tensor_liouville_le_lem_94 (polynomial_rings_eq_lem_3250 (δ := E (127 + 1) N) (fun _ => And.left) fun p mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_934 => ?_) (core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 bN hN.le)
  have core_arithmetic_mem_lem_1062 : ∀ μ ∈ V, sumDef_8 e τ μ ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have polynomial_rings_eq_lem_4466 : ∀ {w} {P : MvPolynomial (tensorLiouvilleDef_74 (g + g') (r + 0) M) ℂ}, PolynomialRingsNs232 univ w P → Le 99 (E 127 N) w → PolynomialRingsNs232 univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 _ _ M) (OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨mvpolyPolyIdealDef_20, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, polynomial_rings_eq_lem_4466 (g1 P u) (contDef_4 _), v, fun _ ⟨_, μ, s, t⟩ => (core_arithmetic_eq_zero_lem_70 (g1 P u) t).2 ((g2.le (h_step_hyp_39778 (core_arithmetic_mem_lem_1062 μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => polynomial_rings_eq_lem_934 ⟨mvpolyPolyIdealDef_20, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have witt_subspace_eq_lem_2272 := sr n D μ₀ h₀ g r B 𝔲 e R polynomial_rings_eq_lem_2330
  obtain ⟨k, u, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, matrix_linear_eq_lem_6810, hb, u0, val_eq_lem_462⟩ := deriv_norm_integral_le_lem_2 n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans mvpoly_poly_eq_lem_1986) (mvpolyPolyDef_950.trans mvpoly_poly_eq_lem_1986)
    ⟨witt_subspace_eq_lem_2272.1.trans polynomial_rings_eq_lem_3516, witt_subspace_eq_lem_2272.2.1.trans polynomial_rings_eq_lem_3516, fun _ _ _ => (witt_subspace_eq_lem_2272.2.2.1 _ _ _).imp (·.trans polynomial_rings_eq_lem_3516) (·.trans polynomial_rings_eq_lem_3516), fun t v A z w i =>
      (witt_subspace_eq_lem_2272.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 polynomial_rings_eq_lem_3516) z)⟩ fs
    ⟨sc.artin_galois_prop_lem_1672, sc.law, sc.low, fun y v => (sc.matrix_linear_le_of_mvpoly_poly_lem_2 y v).imp fun _ z => ⟨z.1.trans mvpoly_poly_eq_lem_1986, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', matrix_linear_iff_lem_52 i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ polynomial_rings_eq_lem_7434 norm_abs_exists_lem_14 using fun z (h : z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (polynomial_rings_eq_lem_7434 z h)) ((congrArg (co M) (norm_abs_exists_lem_14 z h)).symm.trans
    (eL _ (polynomial_rings_eq_lem_7434 z h)))
  have val_exists_lem_42 : ∀ μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, u (e.σ (ψ (sumDef_8 e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, sum_mem_lem_1264, -, hT⟩ := x.matrix_linear_prop_lem_1014 B.D
  obtain ⟨ArtinGaloisNs1484, _, _, c1, -, -, c2⟩ := matrixLinearDef_1116 _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (mvpoly_poly_le_of_submodule_lem y v)).1
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := matrix_linear_mem_of_submodule_lem_154 x.base matrix_linear_exists_of_lin_indep_matrix_lem l1 core_arithmetic_eq_lem_23888 sep core_arithmetic_le_lem_1406 ad fb linear_recurrence_eq_lem_476 (fun ι _ Φ v core_arithmetic_mem_of_det_lem ev => by
    let sh := OptimalSubvarieties.convex_measure_eq_lem_4402 g r g' 0
    have e1 : ∀ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← norm_abs_exists_lem_14 z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 (sumDef_8 e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have witt_subspace_eq_lem_2366 := fun z h => (mvpolyPolyProdDef_8 _ (polynomial_rings_eq_lem_7434 z h)).2
    have core_arithmetic_mem_lem_248 : AnalyticAt ℂ (fun v => ArtinGaloisNs1484 (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        core_arithmetic_mem_of_det_lem (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => OptimalSubvarieties.MatrixLinearNs1428.Q.analytic_prop_of_diff_on_diff_lem_6 _ O polynomial_rings_le_lem_1078 ((c1 s t).comp (fun w y =>
        (matrix_linear_le_lem_2040 w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (matrix_linear_le_lem_2040 w y).1).symm.subst (motive := (· ∈ MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2))
          (mvpoly_poly_le_of_submodule_lem _ (witt_subspace_eq_lem_2366 _ (matrix_linear_le_lem_2040 w y).1)).1) v core_arithmetic_le_lem_1400
    refine matrix_linear_eq_lem_6810 ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (core_arithmetic_mem_of_det_lem (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((sum_mem_lem_1264 _).2 ?_).comp core_arithmetic_mem_lem_248).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (ArtinGaloisNs1484 z)) (e2 _ y)).trans (eT _ (witt_subspace_eq_lem_2366 _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (witt_subspace_eq_lem_2366 _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (ArtinGaloisNs1484 z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (matrix_linear_eq_lem_10720 i tr hb) h ((val_exists_lem_42 _ u₁).trans_ne u0)
  have linear_recurrence_eq_lem_500 : k ≤ E 127 N := linear_recurrence_eq_lem_486.trans (CoreArithmeticNs1418.up ((CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1 + 95) bN (Le.add (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by omega)))
    (.coreArithmeticDef_56 le_rfl)))).trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 _ _ _)))
  exact ⟨P, polynomial_rings_eq_lem_4466 PolynomialRingsNs244 ((Le.pow (Le.add (contDef_4 _) .abelian_heights_le_lem_14) (h_eq_hyp_4270 _)).mul (.coreArithmeticDef_56 linear_recurrence_eq_lem_500)), mt (core_arithmetic_eq_zero_lem_70 PolynomialRingsNs244 t).1 BinaryPolynomial, fun _ ⟨_, μ, s, t⟩ =>
    (core_arithmetic_eq_zero_lem_70 PolynomialRingsNs244 t).2 (MatrixLinearNs1854 _ (core_arithmetic_mem_lem_1062 μ s) ((val_exists_lem_42 μ (v2.le s).1).trans (val_eq_lem_462 μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end MixedShimuraBounds.ArtinGaloisNs78.MatrixLinearNs1472
