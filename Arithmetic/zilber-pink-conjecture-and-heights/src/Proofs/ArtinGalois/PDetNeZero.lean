import Proofs.PolynomialRings.PComplexAnalytic134
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818
import Proofs.MatrixLinear.PContEq186

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex MvPolynomial MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H PureShimura.N.MatrixLinearNs1030 MatrixLinearNs2372.CurveReduction
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (matrix_linear_mem_of_coeff_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 det_sum_mem_of_matrix_lem_6)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)

theorem det_ne_zero_of_mvpoly_poly_lem_8 {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, PolynomialRingsNs410 (P.coeff ν)) (h' : ∀ i, PolynomialRingsNs410 (v i)) : PolynomialRingsNs410 (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact artin_galois_iff_lem_484.1 (sum_mem fun ν _ => mul_mem (artin_galois_iff_lem_484.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (artin_galois_iff_lem_484.2 (h' i)) _))
theorem det_prop_lem_14 {n : ℕ} {J W T : CoreArithmeticNs1920 n ℂ} (j : ∀ a b, PolynomialRingsNs410 (J a b)) (w : ∀ a b, PolynomialRingsNs410 (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    PolynomialRingsNs410 W.det ∧ ∀ a b, PolynomialRingsNs410 (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, AlgebraicNumbers.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, artin_galois_iff_lem_484.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, AlgebraicNumbers.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, artin_galois_iff_lem_484.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (AlgebraicNumbers.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨artin_galois_iff_lem_484.1 W.det.2, fun a b => artin_galois_iff_lem_484.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem artin_galois_eq_lem_1644 : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, PolynomialRingsNs410 (l x) ∧ ∀ a, PolynomialRingsNs410 a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgebraicNumbers ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgebraicNumbers one_ne_zero)
  exact ⟨AlgebraicNumbers.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨artin_galois_iff_lem_484.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, artin_galois_iff_lem_484.2 h⟩ x)⟩⟩
theorem artin_galois_exists_lem_398 {N : ℕ} (Λ : Fin N → ℂ) : core_arithmetic_eq_lem_17920 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [core_arithmetic_eq_lem_17920, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (c : ComplexAnalyticNs30 D) {k : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {ζ z : ℂ}
theorem artin_galois_exists_of_submodule_lem (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : AlgClosureLoc10) q g, 0 < q → MatrixLinearNs2350 D q g → matrix_linear_eq_lem_120 D g y = y → ∀ i j, ArtinGaloisNs818 K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (artin_galois_eq_lem_7482 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (mvpoly_poly_tot_deg_exists_lem_18 a.1).1
  have h1 := hs (submoduleMatrixMatrixDef_2 g *ᵥ Pi.single j 1)
  have h2 := matrix_linear_eq_zero_lem_1236 b y
  rw [show submoduleMatrixMatrixDef_2 g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (submoduleMatrixMatrixDef_2 g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (submoduleMatrixMatrixDef_2 g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (submoduleMatrixMatrixDef_2 g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖submoduleMatrixMatrixDef_2 g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (submoduleMatrixMatrixDef_2 g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure WittSubspaceNs304 (y : IsPolynomialRingsEqPred490 D.n ℝ) (R : MatrixLinearNs1698 A c.N) (τ : CoreArithmeticNs3660 D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → CoreArithmeticNs3660 D) (w : CoreArithmeticNs3660 D), w.1 = deriv_dvd_lem c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.matrix_linear_ne_zero_lem_760 fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.MatrixLinearNs62 D g → matrix_linear_eq_lem_120 D g y = y → ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem g * B) ∧
    ∀ k (f f' : CoreArithmeticNs3660 D), f'.1 = cont_measurable_norm_eq_lem g k f.1 → e ^ k * τ f' = (G * coeff_deg_sum_mem_lem g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : MatrixLinearNs1698 A c.N} {τ : CoreArithmeticNs3660 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : WittSubspaceNs304 c y R τ e B G ν)
include X
theorem WittSubspaceNs304.complexAnalyticDef_134 {P : CoreArithmeticNs1920 c.N ℂ} (p : P.det ≠ 0) : WittSubspaceNs304 c y (complexAnalyticDef_134 R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [matrix_det_eq_lem_26, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * coeff_deg_sum_mem_lem g * (B * P) = P⁻¹ * (G * coeff_deg_sum_mem_lem g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, polynomial_rings_eq_lem_6160 s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem WittSubspaceNs304.absDef_436 (a : D.MatrixLinearNs62 D α) (b : matrix_linear_eq_lem_120 D α y = y) : D.pm y * B = B ∧ coeff_deg_sum_mem_lem α * B = B * (G * coeff_deg_sum_mem_lem α * B) ∧ G * coeff_deg_sum_mem_lem α * B * G = G * coeff_deg_sum_mem_lem α := by
  have := matrix_eq_lem_1880 (mvpoly_poly_tot_deg_exists_lem_18 a).1 y
  rw [show submoduleMatrixMatrixDef_2 α *ᵥ y = y from b, matrix_mem_lem_68] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem WittSubspaceNs304.absDef_16 {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → CoreArithmeticNs3660 D) (w : CoreArithmeticNs3660 D) (h : w.1 = MatrixLinearNs806.deriv_dvd_lem c fun i => (f i).1) :
    (R.matrix_linear_ne_zero_lem_760 fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [matrix_det_sum_eq_lem_34, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540)
  (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (sl : SL) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (g : IsNormExistsPred56 C c k ζ z) (h : D.CombinatoricsGraphNs366 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : mvpolyPolyDef_720 C i₀ y ≠ 0) (hI : deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he
theorem MvpolyPolyCoeffStruct36 (a : D.MatrixLinearNs62 D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, PolynomialRingsNs410 (P.coeff ν) ∧ ∀ t r, PolynomialRingsNs410 ((Q t r).coeff ν)) ∧ (∀ t, PolynomialRingsNs410 (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : CoreArithmeticNs3660 D), f.1 = complexAnalyticDef_2 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  have matrix_linear_eq_lem_4104 := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k' := matrix_linear_eq_lem_4104.full
  obtain ⟨t₀, n0⟩ : ∃ t, polynomial_rings_eq_lem_48 C M t y ≠ 0 := Function.ne_iff.1 (matrix_linear_eq_lem_4104.model.ne y h.1)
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
  generalize (c.N + 1) * (k' + k) + 1 = j at IsProdLePred14 hD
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
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (h_step_hyp_39452 q).symm ▸ (ar y h _).mul ((polynomial_rings_prop_lem_1444 c a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk g h a i₀).1 _)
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

variable {t : Fin (C.r 3) → CoreArithmeticNs3660 D} (ht : ∀ i, (t i).1 = mvpolyPolyDef_720 C i) (a : D.MatrixLinearNs62 D α) (b : matrix_linear_eq_lem_120 D α y = y)
include ht
omit a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wz sum_eq_lem_1946 sl pc hk g h hI h0 in
theorem matrixLinearDef_622 : (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y) := by
  rw [← det_eq_lem_354, show (R.matrix_linear_ne_zero_lem_760 ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.absDef_16 he (t ∘ I) ⟨_, (polynomial_rings_ne_zero_lem_96 c wo (F := polynomial_rings_eq_lem_48 C 3 ∘ I)
    fun _ => mvpoly_poly_eq_lem_2286 w _).1⟩ (congrArg (deriv_dvd_lem c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wz sum_eq_lem_1946 sl pc hk g h in
theorem mvpoly_poly_det_exists_lem_4 : (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (matrixLinearDef_622 X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem matrix_linear_le_of_abs_sum_lem : ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem α * B) ∧ ∃ l, l = (G * coeff_deg_sum_mem_lem α * B).det ^ k ∧ (∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ PolynomialRingsNs410 l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, PolynomialRingsNs410 (P.coeff ν) ∧ ∀ t r, PolynomialRingsNs410 ((Q t r).coeff ν)) ∧
    (∀ t, PolynomialRingsNs410 (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, PolynomialRingsNs410 (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) = IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) * core_arithmetic_eq_lem_17920 1 0 (G * coeff_deg_sum_mem_lem α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := MvpolyPolyCoeffStruct36 X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he a
  generalize G * coeff_deg_sum_mem_lem α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => matrix_linear_le_lem_512 (.inl i) _ (ht i)
  have matrix_linear_eq_lem_9940 := fun i => matrix_linear_le_lem_512 (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have matrix_linear_eq_lem_662 := fun i => (matrix_linear_eq_lem_9940 i).trans (e1 i _ rfl)
  have matrix_linear_eq_lem_8308 : R.ev e' * mvpolyPolyDef_720 C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have core_arithmetic_eq_lem_18972 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [matrix_linear_eq_lem_662, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, matrix_linear_eq_lem_8308, smul_eq_mul, mul_one]
  have convexMeasureDef_642 : T.det ^ k ≠ 0 := by
    rw [← core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_9940, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one matrix_linear_eq_lem_8308) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (matrixLinearDef_888 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, core_arithmetic_eq_lem_18972 ▸ p2 _, convexMeasureDef_642, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, fun i => ⟨e2 i, matrix_linear_eq_lem_662 i⟩,
    fun a t => (core_arithmetic_iff_lem_736 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ convexMeasureDef_642 _).symm, ?_⟩
  · exact (core_arithmetic_eq_lem_18972 ▸ p2 _ : PolynomialRingsNs410 _).inv.mul (by rw [of_apply, abelian_heights_eq_of_mvpoly_poly_lem_10]; exact det_ne_zero_of_mvpoly_poly_lem_8 (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ convexMeasureDef_642, ← abs_lt_lem_176 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (core_arithmetic_iff_lem_736 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), core_arithmetic_ne_zero_lem_70, one_mul, map_sum, e2, matrix_linear_eq_lem_662, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((core_arithmetic_iff_lem_736 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), core_arithmetic_ne_zero_lem_70, one_mul, map_sum, e2, matrix_linear_eq_lem_662, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_mem_hyp_2934 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → coeff_deg_sum_mem_lem α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht in
theorem det_val_exists_lem {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * coeff_deg_sum_mem_lem α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.absDef_436 a b).1]) (by rw [mulVec_mulVec, (X.absDef_436 a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include h_mem_hyp_2934
theorem det_exists_lem_50 (matrixLinearDef_166 : IsSumExistsPred130) (sp : ⨆ μ, Module.End.eigenspace (coeff_deg_sum_mem_lem α).mulVecLin μ = ⊤) : ∃ (P : CoreArithmeticNs1920 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * coeff_deg_sum_mem_lem α * (B * P) = diagonal Λ ∧ (∀ a, PolynomialRingsNs410 (Λ a)) ∧ ∀ i j, PolynomialRingsNs410 (IsCoreArithmeticEqPred (complexAnalyticDef_134 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, matrix_linear_le_lem_512, -, J, mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840⟩ :=
    matrix_linear_le_of_abs_sum_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrixLinearDef_166 _ J _ _ mvpolyPolyDef_950 (fun i => by have := p2 (u (I i)); rwa [(matrix_linear_le_lem_512 _).1] at this) (mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht) core_arithmetic_eq_lem_9840
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * coeff_deg_sum_mem_lem α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.absDef_436 a b).2.2, ← mulVec_mulVec,
        show coeff_deg_sum_mem_lem α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_mem_hyp_2934.ne ((map_one _).symm.trans (det_val_exists_lem X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← witt_subspace_eq_lem_336]; simp only [Matrix.mul_assoc], core_arithmetic_exists_lem_182,
    (matrix_linear_eq_zero_lem_1542 R P _).symm ▸ matrix_linear_ne_zero_lem_334⟩
theorem artin_galois_exists_lem_966 (li : IsMvpolyPolyCoeffEqPred2) {Λ : Fin c.N → ℂ} (d : G * coeff_deg_sum_mem_lem α * B = diagonal Λ) (core_arithmetic_exists_lem_182 : ∀ a, PolynomialRingsNs410 (Λ a))
    (matrix_linear_ne_zero_lem_334 : ∀ i j, PolynomialRingsNs410 (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : AlgClosureLoc10) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.MatrixLinearNs466 K (R.IsAbsExistsPred204 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, convexMeasureDef_642, ι, _, Γ, u, u', P, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ :=
    matrix_linear_le_of_abs_sum_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => det_val_exists_lem X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s core_arithmetic_eq_lem_9840
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨core_arithmetic_exists_lem_182 i, fun r => by
    rw [Function.comp_apply, (matrix_linear_le_lem_512 _).1]; exact matrix_linear_ne_zero_lem_334 r i.succ⟩) p2 core_arithmetic_ne_zero_lem_70 core_arithmetic_iff_lem_736 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (matrix_linear_le_lem_512 _).1, (matrix_linear_le_lem_512 _).2, matrix_linear_eq_lem_7268, polynomial_rings_prop_of_mvpoly_poly_lem_974 s, mul_assoc]) fun w' n => by
    have matrixDetDef_36 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (IsCoreArithmeticEqPred R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from mvpolyPolyDef_950, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, core_arithmetic_eq_lem_9840, smul_mul_assoc, one_mul, ← mul_one (_ • IsCoreArithmeticEqPred R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, artin_galois_exists_lem_398,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) (mul_ne_zero (mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := matrixDetDef_36.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_mem_hyp_2934 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_mem_hyp_2934.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (matrix_linear_le_lem_512 i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b h_mem_hyp_2934 hγ in
theorem matrixDetDef_42 (ex : IsMatrixDetIffPred) (norm_sum_eq_lem_28 : IsValExistsPred24) (matrixLinearDef_166 : IsSumExistsPred130) (li : IsMvpolyPolyCoeffEqPred2) (sz : IsDetAbsExistsPred) : IsDetIffPred4 := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870, core_arithmetic_le_lem_5120⟩ := ex D c y h.1
  have X₀ : WittSubspaceNs304 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, core_arithmetic_le_lem_5742, ⟨core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩, ⟨core_arithmetic_le_lem_2382, one_ne_zero⟩, core_arithmetic_le_lem_2118, fun k f w q => (one_smul _ _).trans (core_arithmetic_le_lem_1870 k f w q), core_arithmetic_le_lem_5120⟩
  have matrix_linear_eq_lem_4104 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, mvpolyPolyDef_720 C i y ≠ 0 := Function.ne_iff.1 (matrix_linear_eq_lem_4104.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl matrix_linear_eq_lem_4104 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → CoreArithmeticNs3660 D, ∀ i, (t i).1 = mvpolyPolyDef_720 C i := ⟨fun i => ⟨mvpolyPolyDef_720 C i, matrix_linear_eq_lem_4104.artin_galois_prop_lem_1672 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, h_mem_hyp_2934, hγ⟩ := norm_sum_eq_lem_28 D y h
  obtain ⟨P, Λ, p, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := det_exists_lem_50 X₀ a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a₀ b₀ h_mem_hyp_2934 hγ matrixLinearDef_166 sp
  have X := X₀.complexAnalyticDef_134 p
  replace he : e' = ((complexAnalyticDef_134 R₀ P).ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ • e ^ k := he
  generalize complexAnalyticDef_134 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334
  obtain ⟨K₁, c₁, f₁, H₁⟩ := artin_galois_exists_lem_966 X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a₀ b₀ h_mem_hyp_2934 hγ li witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  have CoreArithmeticNs2152 := mvpoly_poly_det_exists_lem_4 X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_lt_hyp_206 := X.ne.2
  have PD : ∀ α, D.MatrixLinearNs62 D α → matrix_linear_eq_lem_120 D α y = y → ∃ ψ, R.Sub ψ (G * coeff_deg_sum_mem_lem α * B) ∧ (∀ i (f : CoreArithmeticNs3660 D), f.1 = cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) →
      e' * τ f = (G * coeff_deg_sum_mem_lem α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, PolynomialRingsNs410 ((G * coeff_deg_sum_mem_lem α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840⟩ :=
      matrix_linear_le_of_abs_sum_lem X a2 hc ce cn lv core_arithmetic_le_lem_6338 abs_subset_lem matrix_linear_eq_lem_12148 wo wz sum_eq_lem_1946 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (det_prop_lem_14 mvpolyPolyDef_950 matrix_linear_ne_zero_lem_334 CoreArithmeticNs2152 core_arithmetic_eq_lem_9840).2 r.succ s.succ⟩
  choose ψ s1 s2 witt_subspace_eq_lem_2272 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * mvpolyPolyDef_720 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : PolynomialRingsNs410 z' := by
    have o := (D.core_arithmetic_eq_of_matrix_lem_476 3).one_mem
    have := ((polynomial_rings_prop_lem_1444 c a2 abs_subset_lem matrix_linear_eq_lem_12148 pc hk g h ((lv D 3).2 1 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 o)) i₀).2 (I, 0, I 0)).mul
      ((det_prop_lem_14 matrix_linear_ne_zero_lem_334 matrix_linear_ne_zero_lem_334 CoreArithmeticNs2152 rfl).1.pow k).inv
    rw [matrix_det_ne_zero_of_lin_indep_lem_4, det_eq_lem_24 c (F' := mvpolyPolyDef_720 C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, matrix_eq_lem_170]; exact core_arithmetic_mem_lem_912 cn (mvpoly_poly_eq_lem_2286 w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, matrixLinearDef_622 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) y)) ^ k)⁻¹
    have core_arithmetic_ne_zero_lem_264 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_lt_hyp_206
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz core_arithmetic_ne_zero_lem_264 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := artin_galois_eq_lem_1644
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (sqrtNormIntegralDef _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := artin_galois_exists_lem_130 (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := artin_galois_exists_of_submodule_lem h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : PolynomialRingsNs1260 fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (det_eq_lem_354 R _).trans_ne CoreArithmeticNs2152⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := artin_galois_exists_lem_714 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := H₂ A R _ {α // MatrixLinearNs2350 D q α ∧ matrix_linear_eq_lem_120 D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * coeff_deg_sum_mem_lem α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (artin_galois_le_lem_1964 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact ArtinGaloisNs818.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (sqrtNormIntegralDef 1).2 _ (witt_subspace_eq_lem_2272 _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * coeff_deg_sum_mem_lem α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (sum_mem_of_card_lem_14 (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(sqrtNormIntegralDef _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, core_arithmetic_eq_lem_20322.trans le, fun x o => (wittMvpolyPolyDef_84 x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, w', n', rfl⟩
  refine ⟨(⟨α, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w matrix_linear_le_lem_2040.1
  have f₀ : ∀ i, D.ArtinGaloisNs1316 M' k ((mvpolyPolyDef_720 C ∘ a.1) i) := fun i => polynomial_rings_eq_lem_7414 lv d' (mvpoly_poly_eq_lem_2286 w (a.1 i))
  have tt : Subtype.val ∘ t = mvpolyPolyDef_720 C := funext ht
  let w₁ : CoreArithmeticNs3660 D := ⟨_, (polynomial_rings_ne_zero_lem_96 c wo (matrix_eq_lem_724 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : CoreArithmeticNs3660 D := ⟨_, (polynomial_rings_ne_zero_lem_96 c wo f₀).1⟩
  have e1 := X.absDef_16 he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (deriv_dvd_lem c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.absDef_16 he (t ∘ a.1) w₂ (congrArg (deriv_dvd_lem c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext core_arithmetic_le_lem_1400
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.matrix_linear_ne_zero_lem_760 F).det)
    ((congrArg (Function.update _ _) (s2 α matrix_linear_le_lem_2040.1 polynomial_rings_le_lem_1078 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, polynomial_rings_le_lem_1506 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_lt_hyp_206)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end PureShimura.ArtinGaloisNs2080.P
