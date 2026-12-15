import Proofs.ArtinGalois.ArtinGaloisNs2080Abs20
import Proofs.ArtinGalois.PDetNeZero
import Proofs.PolynomialRings.EMvpolyPolyLin

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex MvPolynomial MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H PureShimura.N.MatrixLinearNs1030 MatrixLinearNs2372.CurveReduction
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (matrix_linear_mem_of_coeff_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 det_sum_mem_of_matrix_lem_6)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open PureShimuraBounds.ArtinGaloisNs2270 (IsIdealAbsExistsPred up matrix_linear_mem_of_mvpoly_poly_lem_134 IsAbelianHeightsLePred24 core_arithmetic_le_lem_2860 core_arithmetic_le_lem_5182 core_arithmetic_eq_lem_17296)
open PureShimuraBounds.ArtinGaloisNs2080 (absDef_20 artinGaloisDef_260 matrix_det_eq_lem polynomial_rings_eq_lem_24 core_arithmetic_le_lem_4580 MatrixLinearNs98 coreArithmeticDef_72 polynomial_rings_exists_lem_12 core_arithmetic_eq_lem_4396 CoreArithmeticNs598 MvpolyPolyStruct378 CoreArithmeticNs1236 ArtinGaloisNs394)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {c : ComplexAnalyticNs30 D} {k : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : MatrixLinearNs1698 A c.N} {τ : CoreArithmeticNs3660 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : WittSubspaceNs304 c y R τ e B G ν)
  (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540)
  (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (sl : SL) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (g : IsNormExistsPred56 C c k ζ z) (h : D.CombinatoricsGraphNs366 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : mvpolyPolyDef_720 C i₀ y ≠ 0) (hI : deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he
theorem mvpoly_poly_exists_lem_86 (a : D.MatrixLinearNs62 D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.ArtinGaloisNs1316 M k (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i))) (w' : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : polynomial_rings_eq_lem_48 C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = linear_recurrence_le_lem (C.θ M) t₀ y q.1 * (complexAnalyticDef_2 C k α q.2 y / mvpolyPolyDef_720 C i₀ y)) ∧
    (∃ ω, ∀ q (f : CoreArithmeticNs3660 D), f.1 = absDef_232 C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : CoreArithmeticNs3660 D), f.1 = complexAnalyticDef_2 C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have matrix_linear_eq_lem_4104 := (C.base M p d).1
  have sum_exists_lem_330 : ∀ j, D.ArtinGaloisNs1316 M k (complexAnalyticDef_2 C k α j) := Sum.rec (fun i => polynomial_rings_eq_lem_7414 lv d (mvpoly_poly_eq_lem_2286 w i)) f₁
  have IsProdLePred14 := fun J => polynomial_rings_ne_zero_lem_96 c wo (F := absDef_232 C k M α ∘ J) fun _ => witt_subspace_eq_lem_688 (mvpoly_poly_eq_lem_2286 w' _) (sum_exists_lem_330 _)
  have CoreArithmeticNs2152 := (polynomial_rings_eq_lem_4994 c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => polynomial_rings_eq_lem_6582 c (x := x) a2 hc ce cn lv abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => combinatorics_graph_eq_of_abs_lem (C := C) (x := x) a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk p d m a t₀
  let m : _ → CoreArithmeticNs3660 D := fun t => ⟨polynomial_rings_eq_lem_48 C M t, matrix_linear_eq_lem_4104.artin_galois_prop_lem_1672 t⟩
  let η : _ → CoreArithmeticNs3660 D := fun j => ⟨complexAnalyticDef_2 C k α j, (sum_exists_lem_330 j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.matrix_linear_ne_zero_lem_760 (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (IsProdLePred14 J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at CoreArithmeticNs2152 al
  generalize (c.N + 1) * (k' + k) + 1 = j at IsProdLePred14 hD ⊢
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun J => (w'.2 j fun x => deriv_dvd_lem c (absDef_232 C k M α ∘ J) x * deriv_dvd_lem c (absDef_232 C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [polynomial_rings_le_lem_1506 w'.1]; exact witt_subspace_eq_lem_688 (IsProdLePred14 J) (polynomial_rings_eq_lem_1772 (IsProdLePred14 b) _))
  have hs : ∀ x, polynomial_rings_eq_lem_48 C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = polynomial_rings_eq_lem_48 C M t₀ x ^ j * eval (linear_recurrence_le_lem (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q _ _)
  obtain ⟨l, Λ, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (witt_subspace_eq_lem_336 b)).symm.trans_ne
    ((core_arithmetic_exists_lem_182 b y h.1).symm.trans_ne (mul_ne_zero CoreArithmeticNs2152 (pow_ne_zero _ CoreArithmeticNs2152)))))
  have matrix_linear_ne_zero_lem_334 := fun J => (core_arithmetic_le_lem_1308 _).1 _ (witt_subspace_eq_lem_336 J)
  have polynomial_rings_eq_lem_7108 : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => abelian_heights_eq_of_mvpoly_poly_lem_10 ((Pi.evalAlgHom ℂ _ x).comp (CoreArithmeticNs3660 D).val) m Q
  have rel : ∀ J, τ (aeval m (map AlgebraicNumbers.subtype (Λ (Q b))) * ⟨_, (IsProdLePred14 J).1⟩ - aeval m (map AlgebraicNumbers.subtype (Λ (Q J))) * ⟨_, (IsProdLePred14 b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c core_arithmetic_le_lem_6338 abs_subset_lem (Subtype.prop _) (mul_mem (m t₀).2 (IsProdLePred14 b).1) h.1 (mul_ne_zero n0 CoreArithmeticNs2152) fun x o n => by
      obtain ⟨n1, polynomial_rings_not_lem_24⟩ : polynomial_rings_eq_lem_48 C M t₀ x ≠ 0 ∧ deriv_dvd_lem c (absDef_232 C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (linear_recurrence_le_lem (C.θ M) t₀ x) (Q J) = eval (linear_recurrence_le_lem (C.θ M) t₀ x) (Q b) *
          (deriv_dvd_lem c (absDef_232 C k M α ∘ J) x / deriv_dvd_lem c (absDef_232 C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (witt_subspace_eq_lem_336 J), ← hs x n1 _ (witt_subspace_eq_lem_336 b), ← core_arithmetic_exists_lem_182 J x o.1, ← core_arithmetic_exists_lem_182 b x o.1]
        field_simp)
      change (aeval m _).1 x * deriv_dvd_lem c (absDef_232 C k M α ∘ J) x - (aeval m _).1 x * deriv_dvd_lem c (absDef_232 C k M α ∘ b) x = 0
      rw [polynomial_rings_eq_lem_7108, polynomial_rings_eq_lem_7108, hs x n1 _ (matrix_linear_ne_zero_lem_334 b), hs x n1 _ (matrix_linear_ne_zero_lem_334 J), (core_arithmetic_le_lem_1308 _).2 _ (ar x o), (core_arithmetic_le_lem_1308 _).2 _ (ar x o), e, sqrtNormIntegralDef _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨h_step_hyp_41136, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_step_hyp_25444⟩ : ∃ ω, ω = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • h_step_hyp_41136 := ⟨_, rfl⟩
  have h_step_hyp_39452 : ∀ q, R.ev (ω * H q) = linear_recurrence_le_lem (C.θ M) t₀ y q.1 * (complexAnalyticDef_2 C k α q.2 y / mvpolyPolyDef_720 C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_step_hyp_25444, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * polynomial_rings_eq_lem_48 C M t₀ y)⁻¹ * (_ * (polynomial_rings_eq_lem_48 C M q.1 y * complexAnalyticDef_2 C k α q.2 y)) = polynomial_rings_eq_lem_48 C M q.1 y / polynomial_rings_eq_lem_48 C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map AlgebraicNumbers.subtype (Λ (Q J)))
  have IsIntegralExistsPred : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map AlgebraicNumbers.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, abelian_heights_eq_of_mvpoly_poly_lem_10, ← CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.artin_galois_eq_of_mvpoly_poly_lem _ _ (matrix_linear_ne_zero_lem_334 J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have CoreArithmeticNs646 : (R.matrix_linear_ne_zero_lem_760 (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) CoreArithmeticNs2152) this
  have key : ∀ t (x : A) (y : _ → A), (R.matrix_linear_ne_zero_lem_760 (H ∘ b)).det * x = ∑ r, (R.matrix_linear_ne_zero_lem_760 (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ CoreArithmeticNs646 (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, IsIntegralExistsPred, IsIntegralExistsPred, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, PolynomialRingsNs410 ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact artin_galois_iff_lem_484.1 (Subtype.prop _)
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(matrix_linear_ne_zero_lem_334 _).rename_isHomogeneous, fun _ _ => (matrix_linear_ne_zero_lem_334 _).rename_isHomogeneous⟩, h_step_hyp_39452, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · rw [abelian_heights_eq_of_mvpoly_poly_lem_10, aeval_rename, ← l1, ← (core_arithmetic_le_lem_1308 _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_step_hyp_39452 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_step_hyp_25444, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := sum_eq_lem_1670 R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → CoreArithmeticNs3660 D} (ht : ∀ i, (t i).1 = mvpolyPolyDef_720 C i) (a : D.MatrixLinearNs62 D α) (b : matrix_linear_eq_lem_120 D α y = y) (ch : PureShimura.N.PolynomialRingsMapsNs) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8)
  (matrixLinearDef_510 : F.IsLinIndepCardExistsPred) (pd : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyDetIffPred) {submoduleAbsDef_18 : ℕ} (J₀ : CoreArithmeticNs598 C c k submoduleAbsDef_18 ζ z y α)
include ht a b ch h_step_hyp_5834 matrixLinearDef_510 pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem MvpolyPolyCardStruct8 : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 ∧ PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 70 submoduleAbsDef_18) P ∧ ∀ t r, PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 70 submoduleAbsDef_18) (Q t r)) ∧
    (∀ t, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : CoreArithmeticNs3660 D), f.1 = complexAnalyticDef_2 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, supp_coeff_eq_lem_16, ⟨n0, s, s0, schemesCurvesDef_666⟩, h_step_hyp_15494, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := J₀.polynomial_rings_eq_of_mvpoly_poly_lem_1356
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have abs_lt_lem_418 := sd.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ : k ≤ submoduleAbsDef_18 ∧ k' ≤ submoduleAbsDef_18 ∧ C.r 3 ≤ submoduleAbsDef_18 ∧ C.r M ≤ submoduleAbsDef_18 ∧ c.N ≤ submoduleAbsDef_18 := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, polynomial_rings_eq_lem_48 C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := mvpoly_poly_exists_lem_86 X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ : ∃ l, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 4 submoduleAbsDef_18) l ∧ ∀ i, cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) y = l * mvpolyPolyDef_720 C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * coeff_deg_sum_mem_lem α * B).det ^ k, MatrixLinearNs98 abs_lt_lem_418 ?_ (IsIdealAbsExistsPred matrix_linear_mem_lem_1776), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * coeff_deg_sum_mem_lem α * B = 1 + G * ((coeff_deg_sum_mem_lem α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact PureShimuraBounds.ArtinGaloisNs2080.det_eq_lem_308 sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 9 submoduleAbsDef_18) (P₀ j) ∧ ∀ x ∈ D.X, mvpolyPolyDef_720 C i₀ x ^ (k' - 1) * complexAnalyticDef_2 C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 i₀
    have witt_subspace_eq_lem_336 : ∀ j, PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 0 submoduleAbsDef_18) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans matrix_linear_mem_lem_1776, (h1 j).2.1⟩
    have core_arithmetic_exists_lem_182 : ∀ j, PureShimuraBounds.PolynomialRingsNs8 (PureShimuraBounds.A 0 submoduleAbsDef_18) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans matrix_linear_mem_lem_1776, (h2 j).2.1⟩
    have matrixDef_390 : Fintype.card (Fin (C.r M)) ≤ PureShimuraBounds.A 0 submoduleAbsDef_18 := (Fintype.card_fin _).trans_le polynomialRingsDef_754
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have matrix_linear_eq_lem_9940 : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (matrixLinearDef_888 cn a h.1)))))
    have : PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 6 submoduleAbsDef_18) (t₂ / t₁) := by
      convert core_arithmetic_le_lem_4580 abs_lt_lem_418 (polynomial_rings_eq_lem_24 abs_lt_lem_418 l1 (artinGaloisDef_260 (polynomial_rings_exists_lem_12 abs_lt_lem_418 matrixDef_390 (v := s • C.θ M y) (witt_subspace_eq_lem_336 i₀) schemesCurvesDef_666))) (artinGaloisDef_260 (polynomial_rings_exists_lem_12 abs_lt_lem_418 matrixDef_390 (v := s • C.θ M y) (core_arithmetic_exists_lem_182 i₀) schemesCurvesDef_666)) using 1
      simp only [sqrtNormIntegralDef] at e1 e2
      rw [MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h1 i₀).1, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) matrix_linear_eq_lem_9940)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, matrix_det_eq_lem (witt_subspace_eq_lem_336 j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, matrix_det_eq_lem (PureShimuraBounds.ArtinGaloisNs2080.poly_coeff_mem_of_mvpoly_lem abs_lt_lem_418 this (matrix_det_eq_lem (core_arithmetic_exists_lem_182 j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 9 submoduleAbsDef_18) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine polynomial_rings_eq_lem_24 abs_lt_lem_418 (artinGaloisDef_260 (coreArithmeticDef_72 abs_lt_lem_418 (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, schemesCurvesDef_666⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact artinGaloisDef_260 (coreArithmeticDef_72 abs_lt_lem_418 h_step_hyp_15494 i i₀)
    · change PureShimuraBounds.PolynomialRingsNs410 _ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) y / _)
      rw [sqrtNormIntegralDef, mul_div_assoc]
      exact artinGaloisDef_260 (polynomial_rings_eq_lem_24 abs_lt_lem_418 l1 (artinGaloisDef_260 (coreArithmeticDef_72 abs_lt_lem_418 h_step_hyp_15494 i i₀)))
  have sum_exists_lem_330 : ∀ q, D.ArtinGaloisNs1316 M (k' + k) (absDef_232 C k M α q) := fun q => witt_subspace_eq_lem_688 (mvpoly_poly_eq_lem_2286 w' _)
    (Sum.rec (motive := fun j => D.ArtinGaloisNs1316 M k (complexAnalyticDef_2 C k α j)) (fun i => polynomial_rings_eq_lem_7414 lv d (mvpoly_poly_eq_lem_2286 w i)) f₁ q.2)
  let φ : _ → CoreArithmeticNs3660 D := fun q => ⟨_, (sum_exists_lem_330 q).1⟩
  have polynomial_rings_eq_lem_7108 : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => absDef_232 C k M α (u o) x) f :=
    fun u f x => abelian_heights_eq_of_mvpoly_poly_lem_10 ((Pi.evalAlgHom ℂ _ x).comp (CoreArithmeticNs3660 D).val) _ f
  have prop_fld_754 : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have submoduleDef_176 : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => absDef_232 C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.artin_galois_eq_of_mvpoly_poly_lem _ _ o, ← abelian_heights_eq_of_mvpoly_poly_lem_10, mul_eq_zero, or_iff_left (pow_ne_zero _ prop_fld_754), (X.ev _).2]
    simp only [polynomial_rings_eq_lem_7108]
  have h_step_hyp_19102 : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, PureShimuraBounds.ArtinGaloisNs2080.IsArtinGaloisExistsPred436 D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (PureShimuraBounds.A 30 submoduleAbsDef_18) _ P Q (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (Nat.lt_of_add_one_le (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) (by
      have B := matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 9)
      have : PureShimuraBounds.K.CoreArithmeticNs1070 (PureShimuraBounds.K.witt_subspace_le_lem_560 B) (C.r M) 0 := ⟨IsIdealAbsExistsPred polynomialRingsDef_754⟩
      have : PureShimuraBounds.K.CoreArithmeticNs1070 (PureShimuraBounds.K.witt_subspace_le_lem_560 B) (C.r 3) 0 := ⟨IsIdealAbsExistsPred matrix_linear_mem_lem_616⟩
      have : PureShimuraBounds.K.CoreArithmeticNs1070 (PureShimuraBounds.K.witt_subspace_le_lem_560 B) submoduleAbsDef_18 0 := ⟨IsIdealAbsExistsPred le_rfl⟩
      have := (PureShimuraBounds.K.CoreArithmeticNs2824.convexMeasureDef_16 (s := PureShimuraBounds.K.witt_subspace_le_lem_560 B) supp_coeff_eq_lem_16).comp
      have := fun j => PureShimuraBounds.K.CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := PureShimuraBounds.K.witt_subspace_le_lem_560 B) (h1 j).2.1
      exact PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (PureShimuraBounds.K.polynomial_rings_prop_of_abs_lem_6 B) (core_arithmetic_le_lem_2860.trans_le (core_arithmetic_le_lem_5182 (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (submoduleDef_176 id e f o).trans ⟨?g1, fun H => ?g2⟩) ?coreArithmeticDef_2204 (fun q => ?artin_galois_eq_lem_10278) (fun q => artinGaloisDef_260 (v0 q)) p0 ⟨core_arithmetic_ne_zero_lem_70, core_arithmetic_iff_lem_736⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * mvpolyPolyDef_720 C i₀ x ^ (k' - 1) / t₁) • fun o => absDef_232 C k M α (id o) x from funext fun q => by
      rw [e, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * complexAnalyticDef_2 C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (polynomial_rings_eq_lem_7108 id f x).symm.trans ((complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 _ (polynomial_rings_eq_lem_1772 (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [polynomial_rings_eq_lem_7108, ← MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change mvpolyPolyDef_720 C i₀ x ^ (k' - 1) * (C.θ M x q.1 * complexAnalyticDef_2 C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case coreArithmeticDef_2204 =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => matrix_linear_le_lem_512 _ _ (ht _)]
    exact fun q => mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht (by rw [← det_eq_lem_354, q, map_zero])
  case artin_galois_eq_lem_10278 =>
    obtain ⟨f, linear_recurrence_eq_lem_96, v⟩ := MatrixLinearNs806.ComplexAnalyticNs158.rel h_step_hyp_5834 matrixLinearDef_510 p d (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.polynomial_rings_eq_lem_2998 ch core_arithmetic_le_lem_6338 c)
      (G := fun o => absDef_232 C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => sum_exists_lem_330 _
    obtain ⟨n, f', q0, o, u⟩ := E.top linear_recurrence_eq_lem_96
    exact ⟨n, f', q0, o, (submoduleDef_176 _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, matrix_linear_le_lem_238⟩ := key
  rw [core_arithmetic_le_lem_2860] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨h_step_hyp_19102, r1⟩, v0, r2, matrix_linear_le_lem_512, matrix_linear_le_lem_238⟩
end PureShimura.ArtinGaloisNs2080.P
