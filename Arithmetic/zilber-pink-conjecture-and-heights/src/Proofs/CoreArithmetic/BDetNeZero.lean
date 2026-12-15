import Proofs.CoreArithmetic.BSumNeZero
import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExists
import Proofs.ArtinGalois.EIffPred16
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914)
variable {D : PolynomialRingsNs280} {p d M N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {a b k τ τ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {q q' : primeDef_186 p} {r : ℝ}

def IsDetNeZeroPred4 : Prop := IsPrimePrimeExistsPred fun {D _ p _} _ _ => IsCoprimeExistsPred10 D p

theorem core_arithmetic_eq_of_det_lem_16 (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.bij_subset_lem ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((core_arithmetic_eq_lem_9512 _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, matrix_linear_ne_zero_lem_240])) m'⟩
theorem matrix_le_lem_260 (h : CoreArithmeticNs816 q r a) (abelianHeightsDef_526 : 0 ≤ r) (i) : CoreArithmeticNs816 q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg abelianHeightsDef_526 fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem core_arithmetic_exists_of_coprime_lem_14 (h : CoreArithmeticNs816 q r (a - 1)) (abelianHeightsDef_526 : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : CoreArithmeticNs816 q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (matrix_linear_mem_lem_1998.mono (le_max_left _ _)).add ((CoreArithmeticNs816.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) abelianHeightsDef_526).mvpoly_poly_eq_lem_14.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem matrix_eq_lem_202 (h : 0 < N) : IsNormLePred52 1 ((N : PolynomialRingsNs402 p) • a) 0 ↔ ∀ q, CoreArithmeticNs816 q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  core_arithmetic_iff_lem_468.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (core_arithmetic_lt_lem_222 q h), ← norm_mul]; rfl)
theorem core_arithmetic_eq_lem_21358 (hp : p.Prime) {A B : CoreArithmeticNs1920 D.n ℤ} (h : MatrixLinearNs774 M A B) : IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B)) := by
  choose Z IsConvexMeasureExistsPred82 using h
  exact core_arithmetic_eq_of_prime_lem_62 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
    simpa [matrixMatrixDef_106] using this⟩
theorem val_iff_lem_44 (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.matrixDetDef_36]
theorem core_arithmetic_eq_lem_482 (e : Loc p) : e.w.IsValLtPred4 e.v.σ := fun x m => (val_iff_lem_44 e _).1 ((e.v.fr x).2 ((e.matrixDetDef_36 x).1 m))

def ψ (q : primeDef_186 p) : PolynomialRingsNs402 p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def PolynomialRingsNs512 (q : primeDef_186 p) : Submonoid (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) := (U D.L _).comap (ψ q).mapMatrix
theorem submodule_iff_of_lin_indep_lem : matrix_linear_prop_lem_860 p α ∈ PolynomialRingsNs512 D q ↔ coeff_deg_sum_mem_lem α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 q.1.1
  have e : (ψ q).mapMatrix (matrix_linear_prop_lem_860 p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [PolynomialRingsNs512, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (matrix_linear_mem_lem_1934 ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (matrix_linear_mem_lem_1934 ι.toRingHom h)⟩
theorem matrix_exists_lem_130 (h : b ∈ PolynomialRingsNs512 D q) (h' : a * b ∈ PolynomialRingsNs512 D q) : a ∈ PolynomialRingsNs512 D q := matrix_linear_mem_lem_1250 h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 (q : primeDef_186 p) : ∃ χ : PolynomialRingsNs402 p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ PolynomialRingsNs512 D q :=
  let ⟨ι⟩ := E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (matrix_linear_mem_lem_1934 ι.toRingHom h)⟩
theorem IsArtinGaloisLtPred2 (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) {C : D.LinearRecurrenceNs6} (g : CoreArithmeticNs3436 D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : primeDef_186 p),
    (∀ a, MatrixLinearNs34 D.L a → a ^ N ∈ PolynomialRingsNs512 D q) ∧ ∃ cl : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) → Fin N, ∀ a b, MatrixLinearNs34 D.L a → MatrixLinearNs34 D.L b → cl a = cl b → a * b⁻¹ ∈ PolynomialRingsNs512 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.artin_galois_exists_lem_806
  rw [← hP] at e
  obtain ⟨N, MatrixLinearNs996, h1, cl, h2⟩ := combinatoricsGraphDef_234 _ _ _ σ
  refine ⟨N, MatrixLinearNs996, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) →+* CoreArithmeticNs1920 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(val_lt_lem_128 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, MatrixLinearNs34 D.L a → MatrixLinearNs34 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (artin_galois_eq_lem_9362 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ MatrixLinearNs1452.G g.H₀ ⊤ ⊤ → a ∈ PolynomialRingsNs512 D q := fun a h => let ⟨_, m, k⟩ := matrix_linear_exists_of_matrix_lem_22 P.mul_inv e (core_arithmetic_le_lem_1050 artin_galois_exists_lem_268 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def CoreArithmeticNs742 (q : primeDef_186 p) (u : CoreArithmeticNs1920 D.n ℚ_[q.1.1]) (τ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem witt_subspace_eq_lem_1190 (q : primeDef_186 p) : (1 : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem matrix_linear_prop_lem_644 (q : primeDef_186 p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem CoreArithmeticNs742.mul {u u'} (h : CoreArithmeticNs742 q u τ) (h' : CoreArithmeticNs742 q u' τ') : CoreArithmeticNs742 q (u * u') (τ * τ') :=
  ⟨by rw [matrix_linear_prop_lem_644, h.1, h'.1], fun q' n => by rw [matrix_linear_prop_lem_644, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem matrix_exists_lem_170 (u : CoreArithmeticNs1920 D.n ℚ_[q.1.1]) : ∃ τ, CoreArithmeticNs742 q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (witt_subspace_eq_lem_1190 q')⟩
theorem prime_mem_lem_50 (h : τ.map (· q) = 1) (abelianHeightsDef_526 : 0 ≤ r) : CoreArithmeticNs816 q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (witt_subspace_eq_lem_1190 q).symm) i j))).trans_le abelianHeightsDef_526

variable [Fact p.Prime]
theorem abs_exists_lem_514 (h : a ∈ MatrixLinearNs806 D p) (j : ℕ) : a ^ j ∈ MatrixLinearNs806 D p := by
  induction j with
  | zero => rw [pow_zero]; exact core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464
  | succ j ih => rw [pow_succ]; exact core_arithmetic_mem_lem_1212 ih h
theorem core_arithmetic_exists_lem_1044 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) (h : coeff_deg_sum_mem_lem α ∈ U D.L ℂ) {c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M} {x y E} (on : c.ArtinGaloisNs2186 x y E) :
    ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E := by
  have g2 : U e.s.L ℂ ≤ MatrixLinearNs1452.G e.H ⊤ ⊤ := e.hH.2.1 ▸ polynomial_rings_le_lem_1670 combinatoricsGraphDef_234 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) (e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370) f1 f2
  exact (matrix_linear_exists_of_matrix_lem_22 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem core_arithmetic_exists_lem_584 {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.SchemesCurvesNs244 e.v.σ y y' u ∧
    MatrixLinearNs2372.ConvexMeasureNs1122 (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.prod_mem_of_submodule_lem_12.fix _ (.inl (core_arithmetic_eq_lem_482 e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem core_arithmetic_eq_lem_15986 (h : a ∈ MatrixLinearNs806 D p) : MatrixLinearNs34 D.L a := by
  refine ⟨⟨⟨a, _, core_arithmetic_mem_lem_406 h3 h, core_arithmetic_mem_lem_1310 h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine MatrixLinearNs2814.mul (artin_galois_eq_lem_9362 (coeff_sum_mem_lem_80 p) h1.2.1.1) (polynomial_rings_prop_lem_102 fun i => matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => norm_le_lem_270.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := norm_le_lem_270.1 e q
  have a1 := e.symm.matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (matrix_linear_mem_of_mvpoly_poly_lem_196 h2) (matrix_le_lem_260 matrix_linear_mem_lem_1998 one_pos.le i)
  have a2 := matrix_le_lem_260 e (norm_nonneg _) i
  rw [one_mulVec, show matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * _ = _ from artin_galois_eq_lem_9362 (coeff_sum_mem_lem_80 p) (matrix_linear_mem_lem_924 g).2.1.1 _] at a1
  rw [sub_mulVec, L.matrix_linear_eq_lem_7996] at a2
  exact a1.trans (a2.matrix_det_eq_zero_lem_2 e (norm_nonneg _) (matrix_le_lem_260 (core_arithmetic_mem_lem_976 γ) one_pos.le i) (matrix_linear_mem_of_mvpoly_poly_lem_196 h2))
theorem core_arithmetic_mem_of_coprime_lem (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ IsNormLePred52 M (τ' * matrix_linear_prop_lem_860 p α) 1 ∧
    ∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α⁻¹ * τ)) : τ ∈ MatrixLinearNs806 D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, matrix_linear_prop_lem_860 p α₀⁻¹ * τ, a1, by rw [← mul_assoc, core_arithmetic_eq_lem_19198 a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h (3 * M) (by positivity)
  have t : ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (matrix_linear_prop_lem_860 p (α₀⁻¹ * α) - matrix_linear_prop_lem_860 p α₀⁻¹ * τ) := fun q => by
    have := (core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 polynomial_rings_eq_lem_4406 q) (norm_nonneg _) (a3 q) matrix_linear_mem_lem_1998
    rwa [e, mul_one, ← matrix_eq_lem_1392] at this
  have k := complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 a1) mvpoly_poly_eq_lem_1986
  obtain ⟨γ, g, e'⟩ := artin_galois_le_lem_2804 k (c₀.mul_left c₁) three_pos (matrix_linear_eq_lem_12938 h3) ⟨prime_mem_lem_40 k, norm_le_lem_270.2 fun q => ((t q).mono
    (ideal_dvd_lem_2 q (dvd_mul_right _ _))).trans (core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 a2 q) (norm_nonneg _) ((e _ _).trans (core_arithmetic_eq_lem_19636 a1)) (mul_one 1) (a3 q) matrix_linear_mem_lem_1998),
    core_arithmetic_iff_lem_468.2 fun q => by
      rw [matrix_eq_lem_1392, Matrix.mul_inv_rev, norm_lt_lem_98 mvpoly_poly_eq_lem_1986, inv_eq_left_inv (core_arithmetic_eq_lem_19198 a1), ← e]
      exact (polynomial_rings_eq_lem_3516 q).polynomial_rings_eq_of_matrix_lem_20 ((norm_le_lem_270.1 a2 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998)⟩
  exact ⟨γ, g, norm_le_lem_270.2 fun q => e' ▸ (t q).mono (ideal_dvd_lem_2 q (dvd_mul_left _ _))⟩
theorem core_arithmetic_exists_lem_474 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) {u : CoreArithmeticNs1920 D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ MatrixLinearNs806 D p, CoreArithmeticNs742 q u τ := by
  refine matrix_linear_prop_lem_1798 (P := fun u => ∃ τ ∈ MatrixLinearNs806 D p, CoreArithmeticNs742 q u τ) ⟨1, core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, witt_subspace_eq_lem_1190 q, fun q' _ => witt_subspace_eq_lem_1190 q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, core_arithmetic_mem_lem_1212 a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := matrix_exists_lem_170 (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := matrix_exists_lem_170 (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M _ => norm_le_lem_270.2 fun q' => prime_mem_lem_50 (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, constantZero, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, core_arithmetic_mem_of_coprime_lem h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := poly_tot_deg_mem_of_mvpoly_lem q.1.2 m
  have o := core_arithmetic_lt_lem_222 q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, polynomial_rings_exists_lem_148⟩, a7⟩ := matrix_linear_eq_lem_1756 D q.1.1 M' Z core_arithmetic_le_lem_4224 m' c' z _ (div_pos o constantZero)
  have k := complex_analytic_iff_lem_66.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, core_arithmetic_eq_of_det_lem_16 a1 a3, ⟨A, polynomial_rings_le_lem_1128⟩, A', polynomial_rings_le_lem_1056⟩
  have s : CoreArithmeticNs816 q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * matrix_linear_prop_lem_860 p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ constantZero.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact CoreArithmeticNs816.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) constantZero.le (div_pos o constantZero).le
  refine ⟨_, α, core_arithmetic_eq_of_prime_lem_4 combinatorics_graph_prop_lem_2 q j, k, norm_le_lem_270.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (ideal_dvd_lem_2 q (dvd_mul_right _ _))
  · have := (prime_mem_lem_50 (t'.2 q' c) (norm_nonneg _)).matrix_det_eq_zero_lem_2 (b := matrix_linear_prop_lem_860 p α) (b' := matrix_linear_prop_lem_860 p 1) (fun i j => (core_arithmetic_eq_of_prime_lem_62 q.1.2 polynomial_rings_exists_lem_148 i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((prime_mem_lem_50 (t'.2 q' c) le_rfl).core_arithmetic_eq_lem_12460 one_pos.le matrix_linear_mem_lem_1998)
      (by rw [convex_measure_eq_lem_3208]; exact matrix_linear_mem_lem_1998)
    rwa [convex_measure_eq_lem_3208, mul_one] at this
  · exact c ▸ core_arithmetic_exists_of_coprime_lem_14 s o.le ((ideal_dvd_lem_2 q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, core_arithmetic_eq_lem_19636 k])
  · exact ((norm_eq_lem_102 (core_arithmetic_eq_lem_25606 k)).mono (by
      rw [Nat.cast_pow, norm_pow, polynomial_rings_exists_of_coeff_lem_6 q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).polynomial_rings_eq_of_matrix_lem_20
      ((prime_mem_lem_50 (t.2 q' c) le_rfl).core_arithmetic_eq_lem_12460 one_pos.le matrix_linear_mem_lem_1998)
theorem core_arithmetic_exists_lem_352 {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) {y y' u} (h : C.SchemesCurvesNs244 e.v.σ y y' u) : ∃ u' ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 u u' := by
  obtain ⟨u', l⟩ := convexMeasureDef_2 combinatorics_graph_prop_lem_2 (fun M => matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (u M))) fun M M' m _ d => core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274
  have k := coprime_lt_lem_4 d1 d2
  have : u' * (matrix_linear_prop_lem_860 p e.δ)⁻¹ ∈ ConvexMeasureGenNs D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.1 _ _ _ (core_arithmetic_eq_lem_482 e.toLoc) a1 M 0 c
    refine ⟨γ, g, norm_le_lem_270.2 fun q => ?_⟩
    have := ((((norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 b) q).trans (norm_le_lem_270.1 (core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 a2) q)).trans (norm_le_lem_270.1 (l _ (by positivity)
      ((matrix_linear_eq_lem_12938 h3).mul_left c)) q)).mono (ideal_dvd_lem_2 q (dvd_mul_left M 3))).mul (core_arithmetic_iff_lem_468.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, matrix_eq_lem_1392, mul_assoc, core_arithmetic_mem_lem_406 h3 k.1, mul_one] at this
  have m := matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 this) k
  rw [mul_assoc, core_arithmetic_mem_lem_1310 h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem abs_eq_lem_1284 : IsLogPrimeCardExistsPred6 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g), fun M m _ => core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := core_arithmetic_exists_lem_584 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_exists_lem_352 h3 e m
    refine ⟨a * b, matrix_mem_lem_130 a1 mvpoly_poly_eq_lem_1986, fun M m c => norm_le_lem_270.2 fun q => CoreArithmeticNs816.trans ?_ ((norm_le_lem_270.1 (a2 M m c) q).matrix_det_eq_zero_lem_2
      (norm_le_lem_270.1 (polynomial_rings_eq_lem_4406 M m c) q) (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) (core_arithmetic_mem_lem_518 mvpoly_poly_eq_lem_1986))⟩
    have := (norm_le_lem_270.1 (core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 (L.artin_galois_prop_lem_720 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, matrix_eq_lem_1324, matrix_eq_lem_1392] at this⟩

variable (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196)
include matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268
theorem core_arithmetic_mem_of_norm_lem_4 (h : a ∈ MatrixLinearNs806 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : CoreArithmeticNs816 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ PolynomialRingsNs512 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine sum_ne_zero_of_abs_lem matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (L.det_ne_zero_lem_14 D.mem) (matrix_exists_lem_160 (ψ q) (core_arithmetic_eq_lem_15986 h3 h)) (pow_nonneg (core_arithmetic_lt_lem_222 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (core_arithmetic_lt_lem_222 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (polynomial_rings_exists_of_coeff_lem_6 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem core_arithmetic_mem_lem_1298 (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : k ∈ PolynomialRingsNs512 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  core_arithmetic_mem_of_norm_lem_4 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact norm_le_lem_270.1 h.2.1 _)
theorem core_arithmetic_mem_lem_1070 (h : k ∈ ConvexMeasureGenNs D p) : k ∈ PolynomialRingsNs512 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (core_arithmetic_eq_of_prime_lem_4 combinatorics_graph_prop_lem_2 q 2)
  have := mul_mem (submodule_iff_of_lin_indep_lem.2 (submodule_iff_of_lin_indep_lem.1 (core_arithmetic_mem_lem_1298 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g))))) (core_arithmetic_mem_of_norm_lem_4 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (q := q) (j := 2)
    (core_arithmetic_mem_lem_1212 (prime_mem_lem_40 (core_arithmetic_eq_lem_25606 (matrix_linear_mem_lem_924 g))) (core_arithmetic_mem_lem_922 h)) (by have := q.1.2.two_le; omega) (by
      rw [← core_arithmetic_eq_lem_19636 (matrix_linear_mem_lem_924 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, core_arithmetic_eq_lem_376, ← one_mul ‖_‖]
      exact (core_arithmetic_mem_lem_976 _).mul (norm_le_lem_270.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, core_arithmetic_eq_lem_19198 (matrix_linear_mem_lem_924 g), one_mul] at this
theorem core_arithmetic_mem_lem_1238 (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : k ∈ PolynomialRingsNs512 D q := by
  have := core_arithmetic_mem_lem_1298 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (submodule_iff_of_lin_indep_lem.2 (submodule_iff_of_lin_indep_lem.1 (matrix_exists_lem_130 (core_arithmetic_mem_lem_1070 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h2) this))) (core_arithmetic_mem_lem_1070 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h2)
theorem det_iff_lem_8 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) (q : primeDef_186 p) : a ∈ e.IsAbsExistsPred234 ↔ a ∈ MatrixLinearNs806 D p ∧ a ∈ PolynomialRingsNs512 D q := by
  have hk : (matrix_linear_mem_lem_2370 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370
  have g1 : MatrixLinearNs1452.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ core_arithmetic_le_lem_1050 artin_galois_exists_lem_268 e.hH.1
  constructor
  · rintro ⟨d, α, k, linear_recurrence_eq_lem_486, a1, rfl, h⟩
    refine ⟨core_arithmetic_mem_lem_1212 (prime_mem_lem_40 a1) linear_recurrence_eq_lem_486.1, mul_mem (submodule_iff_of_lin_indep_lem.2 ?_) (core_arithmetic_mem_lem_1238 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 linear_recurrence_eq_lem_486)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
    obtain ⟨c, m, x, E, on⟩ := e.val_fld_2590.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) hk f1 f2
    have witt_subspace_eq_lem_3180 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [witt_subspace_eq_lem_2272, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := matrix_linear_exists_of_matrix_lem_50 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (witt_subspace_eq_lem_2272 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrix_abs_eq_lem_58 (witt_subspace_eq_lem_3180 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, witt_subspace_eq_lem_3180 x⟩) (g1 m')
    have c1 : S * E ∈ coeff_eq_lem_6 D.L ℂ := mvpoly_poly_eq_lem_914.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact core_arithmetic_mem_lem_360 core_arithmetic_le_lem_4224 (h_eq_hyp_66 := 1 - S * E) (fun x => (linear_recurrence_eq_lem_228 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, matrix_linear_eq_lem_2502 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, linear_recurrence_eq_lem_486⟩, h⟩
    exact ⟨d, α, k, core_arithmetic_mem_lem_744 h3 linear_recurrence_eq_lem_486, a1, rfl, fun _ _ _ _ _ => core_arithmetic_exists_lem_1044 combinatoricsGraphDef_234 e (submodule_iff_of_lin_indep_lem.1 (matrix_exists_lem_130 (core_arithmetic_mem_lem_1070 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 linear_recurrence_eq_lem_486) h))⟩
omit h3

theorem core_arithmetic_exists_lem_446 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) : IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ d α, ArtinGaloisNs3002 D D d α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.ArtinGaloisNs2186 x y E →
    ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => core_arithmetic_exists_lem_1044 combinatoricsGraphDef_234 e (submodule_iff_of_lin_indep_lem.1 (core_arithmetic_mem_lem_1298 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 m))⟩

theorem sum_eq_lem_2258 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsCoprimeMemPred4 := fun D _ g s => by
  obtain ⟨N, MatrixLinearNs996, h⟩ := IsArtinGaloisLtPred2 artin_galois_exists_lem_268 combinatoricsGraphDef_234 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => det_iff_lem_8 (a := a) h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨core_arithmetic_eq_lem_15986 h3 m, (k (matrix_eq_lem_888 p).some _).2 ⟨abs_exists_lem_514 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (core_arithmetic_eq_lem_15986 h3 m)) 3⟩⟩⟩

theorem combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (matrix_linear_eq_lem_11916 : IsDetNeZeroPred4) : IsMatrixLinearExistsPred648 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := artin_galois_exists_lem_268 _ D.L (L.det_ne_zero_lem_14 D.mem)
  obtain ⟨c', -, matrix_linear_eq_lem_11916⟩ := matrix_linear_eq_lem_11916 D C g s
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => det_iff_lem_8 (a := a) h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 core_arithmetic_le_lem_4224 e q
  obtain ⟨q⟩ := matrix_eq_lem_888 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => core_arithmetic_exists_lem_352 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m).1, (core_arithmetic_mem_lem_938 h3 m).2, fun _ => core_arithmetic_mem_lem_1212 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, one_mem _⟩, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m.1).1, ⟨(core_arithmetic_mem_lem_938 h3 m.1).2, matrix_exists_lem_130 m.2 (by
        rw [core_arithmetic_mem_lem_1310 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨core_arithmetic_mem_lem_1212 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨core_arithmetic_mem_lem_1244, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m.1).1, coprime_exists_lem_14 h3 m, fun _ => matrix_mem_lem_130 m⟩⟩
  · have u := (core_arithmetic_eq_lem_15986 h3 m).1
    obtain ⟨d, α, k, a1, rfl, linear_recurrence_eq_lem_486⟩ := m
    refine ⟨d, a1.1, u, (matrix_eq_lem_202 a1.1).2 fun q => ?_, (matrix_eq_lem_202 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (norm_eq_lem_102 a1).mul (matrix_linear_mem_of_mvpoly_poly_lem_196 linear_recurrence_eq_lem_486) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, norm_lt_lem_98 a1]
      simpa only [one_mul] using (core_arithmetic_iff_lem_468.1 (core_arithmetic_mem_lem_744 h3 linear_recurrence_eq_lem_486).2.2 q).mul (norm_eq_lem_102 (core_arithmetic_eq_lem_25606 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := sum_exists_of_lin_indep_lem h3 (matrix_linear_eq_lem_11916 p e eg (by omega)) m
    exact ⟨d, _, a1, core_arithmetic_eq_lem_25606 a2, by rwa [inv_eq_left_inv (core_arithmetic_eq_lem_19198 a2)]⟩
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := core_arithmetic_exists_lem_474 h3 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, matrix_linear_mem_lem_1934 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [core_arithmetic_eq_lem_20322 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end PureShimura.CoreArithmeticNs1734.B
