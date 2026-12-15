import Proofs.MatrixLinear.MatrixLinearNs2294MatrixMatrix222
import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230
import Proofs.MatrixLinear.MatrixLinearNs1452PolynomialRingsNs1928

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A Complex
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ArtinGaloisNs3002 IsDisjointExistsPred12)
variable {p : ℕ}

def IsProdLePred14 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem inj_eq_lem_184 (e : Loc p) : Function.Injective (IsProdLePred14 e) := Subtype.val_injective.comp (inj_eq_lem_368 e)
theorem core_arithmetic_mem_lem_576 (e : Loc p) (w) : IsProdLePred14 e (e.artinGaloisDef_1360 w) = e.v.σ (IsProdLePred14 e w) := e.hK.1 w.1
theorem matrix_exists_lem_114 (e : Loc p) (w) : IsProdLePred14 e w ∈ e.w.V := (e.ι w).2
theorem cont_eq_zero_lem (k : IsMatrixLinearExistsPred364) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : LinearRecurrenceNs94), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (IsProdLePred14 e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, IsProdLePred14 e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := matrixMatrixDef_222 fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem core_arithmetic_eq_lem_6170 {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (complex_analytic_eq_lem_4 u w) = (complex_analytic_eq_lem_4 (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [complex_analytic_eq_lem_4, map_prod, map_zpow]
theorem poly_coeff_val_exists_lem {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (complex_analytic_eq_lem_4 u w) = complex_analytic_eq_lem_4 u w := by
  rw [core_arithmetic_eq_lem_6170, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem matrix_linear_eq_lem_7734 {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : ArtinGaloisNs1828 n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (artin_galois_eq_lem_1714 H u).map φ = artin_galois_eq_lem_1714 H fun k => Units.map φ (u k) := by simp only [artin_galois_eq_lem_1714, diagonal_map (map_zero φ), core_arithmetic_eq_lem_6170]
theorem tensorLiouvilleDef_20 (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem computable_abs_exists_lem (w : IsNcardAbsExistsPred22) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.artinGaloisDef_1360 u = u ∧ c = IsProdLePred14 e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, IsMatrixLinearLePred76, -⟩ := core_arithmetic_eq_lem_20546 w e
  have k : ∀ a : e.W, IsProdLePred14 e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), IsProdLePred14 e a = IsProdLePred14 e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => IsMatrixLinearLePred76.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (schemes_curves_eq_lem_502 pa IsMatrixLinearLePred76 f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = IsProdLePred14 e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, inj_eq_lem_184 e (mul_right_cancel₀ (zpow_ne_zero (-j) (tensorLiouvilleDef_20 e)) ?_), f⟩
  rw [core_arithmetic_mem_lem_576, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem polynomial_rings_eq_lem_1228 (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (IsProdLePred14 e u * p ^ k) = e.w.V.valuation p ^ k ∧ (IsProdLePred14 e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (IsProdLePred14 e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (IsProdLePred14 e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (tensorLiouvilleDef_20 e)) e.w.lt]⟩
theorem core_arithmetic_eq_of_coprime_norm_lem (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((polynomial_rings_eq_lem_1228 e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {τ : CoreArithmeticNs1920 D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : IsPolynomialRingsEqPred490 D.n ℂ}
theorem card_norm_le_of_matrix_lem_2 {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem core_arithmetic_mem_of_matrix_lem_60 {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem core_arithmetic_eq_lem_794 {d} (k : ArtinGaloisNs3002 D D d τ) : MatrixLinearNs2280 D.L D.L (coeff_deg_sum_mem_lem τ) := matrix_iff_lem_156.2 (B.artin_galois_eq_lem_9362 (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure AbelianHeightsNs16 : Prop where
  w : IsNcardAbsExistsPred22
  d : MatrixLinearNs1644 D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : CoreArithmeticNs1920 D.n e.W, mvpolyPolyDef_574 e P = e.P₀ ∧ mvpolyPolyDef_574 e P' = e.P₀⁻¹
variable (e τ ν u) in
def PolynomialRingsNs64 : Prop := (∀ k, e.artinGaloisDef_1360 (u k) = u k) ∧
  coeff_deg_sum_mem_lem τ * e.P₀ = e.P₀ * diagonal fun j => IsProdLePred14 e.toLoc (complex_analytic_eq_lem_4 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem MatrixLinearSizeNs {u : Fin e.l → e.Wˣ} (h : ∀ k, e.artinGaloisDef_1360 (u k) = u k) : artin_galois_eq_lem_1714 e.H u ∈ IsMeasurableAbsEqZeroPred2 e :=
  ⟨MatrixLinearNs2.matrix_linear_mem_lem_2716 u, (matrix_linear_eq_lem_7734 _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem PolynomialRingsNs64.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : MatrixLinearNs2518 e.H e.H₀ (mvpolyPolyDef_574 e F * e.P₀) V) (i : IsUnit e.P₀) (g : PolynomialRingsNs64 e τ ν u) (g' : PolynomialRingsNs64 e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ IsMeasurableAbsEqZeroPred2 e, (p : ℂ) ^ (2 * N) • (mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem (τ * e.δ ^ N)) = mvpolyPolyDef_574 e (t * cont_eq_lem_108 p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, MatrixLinearSizeNs (u := fun k => complex_analytic_eq_lem_4 (u * u' ^ N) (V k)) fun k => poly_coeff_val_exists_lem (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : coeff_deg_sum_mem_lem (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (mvpolyPolyDef_574 e (_ * F)), ← mul_nonsing_inv _ (core_arithmetic_le_lem_1128 i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [matrix_eq_lem_2252, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, matrix_eq_lem_114,
    Matrix.mul_assoc (mvpolyPolyDef_574 e _) (mvpolyPolyDef_574 e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, artin_galois_eq_lem_1714, cont_eq_lem_108, diagonal_mul_diagonal,
    show ∀ d, mvpolyPolyDef_574 e (diagonal d) = diagonal fun i => IsProdLePred14 e.toLoc (d i) from fun d => diagonal_map (map_zero (IsProdLePred14 e.toLoc))]
  refine matrix_linear_eq_lem_10736.2 fun i j a => ?_
  have mvpoly_poly_eq_lem_1986 := abs_le.1 (b i)
  have polynomial_rings_eq_lem_4406 := abs_le.1 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658 i)
  have cp : ∀ v, complex_analytic_eq_lem_4 (u' ^ N) v = complex_analytic_eq_lem_4 u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [matrix_linear_eq_of_matrix_lem_1292, ← w i j a, MatrixLinearNs2.matrix_linear_eq_lem_3816, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.sum_eq_lem_42 a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (tensorLiouvilleDef_20 e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace AbelianHeightsNs16
variable (s : AbelianHeightsNs16 e)
include s
theorem artinGaloisDef_934 {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, IsProdLePred14 e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem sumDef_8 : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem matrix_linear_le_lem_12 {d} (k : ArtinGaloisNs3002 D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, PolynomialRingsNs64 e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (core_arithmetic_eq_lem_794 k) (matrix_linear_eq_lem_3484 k) fun x m => M.submodule_le_lem_38 (W := LinearMap.eqLocus (coeff_deg_sum_mem_lem τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : artin_galois_eq_lem_1714 e.H₀ v = e.P₀⁻¹ * (coeff_deg_sum_mem_lem τ * e.P₀) := by rw [a, ← mul_assoc, s.d.mvpoly_poly_le_of_submodule_lem, one_mul]
  have c := s.artinGaloisDef_934 (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = artin_galois_eq_lem_1714 e.H₀ v i i := by rw [artin_galois_eq_lem_1714, diagonal_apply_eq, o, MatrixLinearNs2.matrix_linear_mem_lem_1168]
    exact computable_abs_exists_lem s.w e.toLoc (c := v k) (t ▸ b ▸ card_norm_le_of_matrix_lem_2 c.2 (card_norm_le_of_matrix_lem_2 (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.sumDef_8.1, s.sumDef_8.2,
        show (coeff_deg_sum_mem_lem τ).map e.v.σ = coeff_deg_sum_mem_lem τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (IsProdLePred14 e.toLoc) (u k)) * fun k => Units.mk0 _ (tensorLiouvilleDef_20 e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), MatrixLinearNs2.matrix_linear_eq_lem_3816, MatrixLinearNs2.sum_prod_mem_lem_58, core_arithmetic_eq_lem_6170]
  simp
variable (g : PolynomialRingsNs64 e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.artinGaloisDef_934 (matrix_exists_lem_114 e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => IsProdLePred14 e.toLoc (complex_analytic_eq_lem_4 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (tensorLiouvilleDef_20 e.toLoc), (polynomial_rings_eq_lem_1228 _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => IsProdLePred14 e.toLoc (complex_analytic_eq_lem_4 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • coeff_deg_sum_mem_lem τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.mvpoly_poly_le_of_submodule_lem, mul_assoc, ← k]
    exact card_norm_le_of_matrix_lem_2 c.2 (card_norm_le_of_matrix_lem_2 (M := (p : ℂ) ^ N • coeff_deg_sum_mem_lem τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem core_arithmetic_eq_lem_90 {d} (k : ArtinGaloisNs3002 D D d τ) : PolynomialRingsNs64 e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.artinGaloisDef_1360 : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← matrix_eq_lem_1966 k, mul_assoc, ← mul_assoc (coeff_deg_sum_mem_lem τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← MatrixLinearNs2.matrix_linear_eq_lem_3816, mul_inv_cancel, ← zpow_add₀ (tensorLiouvilleDef_20 e.toLoc)]
  simp [complex_analytic_eq_lem_4]
theorem IsMvpolyPolyCardExistsPred10 {N : ℕ} (k : ArtinGaloisNs3002 D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (complex_analytic_iff_lem_66.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 s.d.σ j
  exact abs_le'.2 ⟨a j, MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 f ν ▸ a i⟩
theorem core_arithmetic_eq_lem_134 {N j : ℕ} (k : ArtinGaloisNs3002 D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : ArtinGaloisNs3002 D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := complex_analytic_iff_lem_66.1 k
  complex_analytic_iff_lem_66.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, artin_galois_iff_lem_806.1 fun i j => core_arithmetic_eq_of_coprime_norm_lem e.toLoc N (artin_galois_iff_lem_806.2 polynomial_rings_le_lem_1128 i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    artin_galois_iff_lem_806.1 fun i j => core_arithmetic_eq_of_coprime_norm_lem e.toLoc N (artin_galois_iff_lem_806.2 polynomial_rings_le_lem_1056 i j) ((s.int (s.core_arithmetic_eq_lem_90 g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : CoreArithmeticNs3762.WittSubspaceNs24 e.w e.𝔱 3 h τ) (m : h ∈ core_arithmetic_le_lem e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : polynomial_rings_exists_lem_10 e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ artin_galois_le_lem_2990 j) k _ (fun z => matrix_linear_ne_zero_lem_258 (by rw [← s.d.convex_measure_le_lem_54 (artin_galois_le_lem_2990 _), z, mulVec_zero]))
    (by rw [← s.d.IsMatrixDetNeZeroPred8 h, ← artin_galois_eq_lem_5694, ← s.d.artinGaloisDef_58, matrix_eq_lem_1394 (s.d.matrix_deriv_coeff_eq_lem m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, MatrixLinearNs2.matrix_linear_eq_lem_9580, mulVec_smul])
  rw [(polynomial_rings_eq_lem_1228 _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (tensorLiouvilleDef_20 e.toLoc)) e.w.lt.ne this)
theorem IsTensorLiouvilleLtPred (z : ∀ x, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : IsDisjointExistsPred12 e.w D τ := fun x a => by
  have c := s.artinGaloisDef_934 (matrix_exists_lem_114 e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.convex_measure_le_lem_54 x ▸ core_arithmetic_mem_of_matrix_lem_60 c.2 b, core_arithmetic_mem_of_matrix_lem_60 c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← artin_galois_eq_lem_5694, s.d.artinGaloisDef_58.core_arithmetic_eq_lem_90 s.d.r _ _, mulVec_zero] at o
  rw [← s.d.IsMatrixDetNeZeroPred8 x, mulVec_mulVec _ (coeff_deg_sum_mem_lem τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((matrix_linear_mem_lem_36 (s.d.matrix_deriv_coeff_eq_lem m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (matrix_exists_lem_114 _ _), fun f => by
      have := mul_mem (matrix_exists_lem_114 _ (complex_analytic_eq_lem_4 u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end AbelianHeightsNs16
theorem core_arithmetic_eq_of_matrix_det_lem_24 {n N} {L : MatrixMatrixSumStruct n} (k : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : MatrixLinearNs1998 L (S * Q)) (c' : MatrixLinearNs1998 L (S' * Q)) : S = S' := by
  have := MatrixLinearNs1998.mvpoly_poly_eq_lem_20 k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem matrix_mem_lem_186 {a b : Type} : Function.Injective (mvpolyPolyDef_574 e (a := a) (b := b)) := Matrix.map_injective (inj_eq_lem_184 e.toLoc)
theorem AbelianHeightsNs16.core_arithmetic_le_lem_90 (s : AbelianHeightsNs16 e) {E V} (f : MatrixLinearNs718 e.toPolynomialRingsNs1658 D.y₀ E) (q : MatrixLinearNs492 e.H e.H₀ (E * e.P₀)) (w : MatrixLinearNs2518 e.H e.H₀ (E * e.P₀) V) :
    (ArtinGaloisNs3002 D D p e.δ ∧ IsDisjointExistsPred12 e.w D e.δ) ∧ ∃ ν u, PolynomialRingsNs64 e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.matrix_linear_le_lem_12 k t.2.1
  have m := s.d.sumDef_200 I
  refine ⟨⟨(congrArg (ArtinGaloisNs3002 D D · e.δ) (pow_one p)).mp (s.core_arithmetic_eq_lem_134 g k fun j => ?_), s.IsTensorLiouvilleLtPred g t m fun x a => ?_⟩, ν, u, g, matrix_linear_eq_lem_10322 e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.norm_le_of_matrix_abs_lem_2 D.mem (x := e.P₀ *ᵥ artin_galois_le_lem_2990 j) (fun z => matrix_linear_ne_zero_lem_258 (by rw [← s.d.convex_measure_le_lem_54 (artin_galois_le_lem_2990 _), z, mulVec_zero])) (by
      rw [← s.d.IsMatrixDetNeZeroPred8 (mvpoly_poly_eq_lem_10 _), ← artin_galois_eq_lem_5694, ← s.d.artinGaloisDef_58, matrix_eq_lem_1394 (s.d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]
    exact (congrArg _ (a _ e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.sum_eq_lem_42 a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.artinGaloisDef_934 (s.d.matrix_deriv_coeff_eq_lem m) a, ← mulVec_mulVec, s.d.IsMatrixDetNeZeroPred8, Int.cast_neg, ← (f.co (s.d.matrix_linear_exists_of_matrix_lem_4 q (s.d.sumDef_200 _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem measurableDef_2 (w : IsNcardAbsExistsPred22) (k : IsMatrixLinearExistsPred364) (ap : CoreArithmeticNs1770) : IsConvexMeasureIffPred6 := fun D C g IsCoreArithmeticExistsPred526 => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (MatrixLinearNs492 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.matrix_linear_eq_of_mvpoly_poly_lem_8 a'.1 hb a.2 a'.2
  have core_arithmetic_eq_lem_20322 : ∀ (t : Fin g.l → _) Q (σ : LinearRecurrenceNs94), (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → MatrixLinearNs492 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := cont_eq_zero_lem k _ u1 core_arithmetic_eq_lem_20322
  obtain ⟨c₂, h₂⟩ := cont_eq_zero_lem k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (MatrixLinearNs492 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ MatrixLinearNs1998 g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact core_arithmetic_eq_of_matrix_det_lem_24 (det_le_lem_16 a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, core_arithmetic_eq_lem_20322 t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g IsCoreArithmeticExistsPred526
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : AbelianHeightsNs16 e := ⟨w, matrix_linear_eq_lem_8002 D C e.toCoreArithmeticNs3436, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702
  obtain ⟨a, ha, x, E, on⟩ := e.val_fld_2590.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.sum_exists_of_lin_indep_lem matrix_linear_eq_lem_4906 ((surj_iff_lem_32 (s := e.toPolynomialRingsNs1658)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.coeffSumDef_2
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : mvpolyPolyDef_574 e (Q * P') = g * E := by rw [matrix_eq_lem_114, p2, show mvpolyPolyDef_574 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (core_arithmetic_eq_lem_20322 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_162 (convexMeasureDef_464 e.hH.1).1.toArtinGaloisNs636 g1
  have hE : E = g' * mvpolyPolyDef_574 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 core_arithmetic_eq_lem_20322
  generalize Q * P' = F at *
  obtain ⟨V, IsMvpolyPolyLtPred22⟩ := q.IsMvpolyPolyLtPred22
  obtain ⟨dl, ν', u', finrank_exists_lem_2, mu⟩ := s.core_arithmetic_le_lem_90 f q IsMvpolyPolyLtPred22
  refine ⟨⟨surj_iff_lem_32.2 f, matrix_mem_lem_186 ?_, fun a m => s.d.matrix_linear_exists_of_matrix_lem_4 q (M.matrix_linear_iff_lem_426 (submodule_iff_lem_144 m))⟩, ⟨P * S, matrix_mem_lem_186 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν IsMvpolyPolyCardExistsPred10 => ?_⟩
  · rw [Matrix.map_mul, s.sumDef_8.1] at sF
    rw [← Matrix.mul_one (mvpolyPolyDef_574 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => core_arithmetic_mem_lem_576 _ _
  · rw [matrix_eq_lem_114, matrix_eq_lem_114, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (IsProdLePred14 e.toLoc)) (map_one (IsProdLePred14 e.toLoc))).symm
  · have c := cd.val_lt_lem_128 s.d.artinGaloisDef_58 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [matrix_eq_lem_114, matrix_eq_lem_114, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (IsProdLePred14 e.toLoc) * mvpolyPolyDef_574 e F)
    generalize e.P₀ * S.map (IsProdLePred14 e.toLoc) = T at *
    have k : ∀ d β, ArtinGaloisNs3002 D D d β → T * mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem β * (T * mvpolyPolyDef_574 e F) = T * mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (schemes_curves_eq_zero_lem_78 hk ((f.ker ((T * mvpolyPolyDef_574 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have linear_recurrence_eq_lem_486 := k _ _ (matrix_iff_lem_14 one_pos)
    have linear_recurrence_eq_lem_500 := k _ _ hk
    have linear_recurrence_eq_lem_320 := k _ _ (core_arithmetic_eq_lem_25606 hk)
    rw [matrix_mem_lem_142, mul_one] at linear_recurrence_eq_lem_486
    generalize T * mvpolyPolyDef_574 e F = π at *
    have := MatrixLinearNs1998.mvpoly_poly_eq_lem_20 (det_ne_zero_lem_14 D.mem) (fun y => (c.val_lt_lem_128 (core_arithmetic_eq_lem_794 hk) (matrix_linear_eq_lem_3484 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) coeff_deg_sum_mem_lem α * π * matrix_eq_lem_1966 hk * π * coeff_deg_sum_mem_lem α⁻¹ + coeff_deg_sum_mem_lem α * linear_recurrence_eq_lem_486 * coeff_deg_sum_mem_lem α⁻¹ - coeff_deg_sum_mem_lem α * linear_recurrence_eq_lem_320 - linear_recurrence_eq_lem_500 * coeff_deg_sum_mem_lem α⁻¹ - π * matrix_linear_eq_lem_3484 hk + linear_recurrence_eq_lem_486)
    change coeff_deg_sum_mem_lem α * π = π * coeff_deg_sum_mem_lem α
    linear_combination (norm := noncomm_ring) this * coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem α * π * matrix_eq_lem_1966 hk
  · obtain ⟨g₂, log_sum_prod_exists_lem, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem log_sum_prod_exists_lem g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.matrix_linear_le_lem_12 hk t.2.1
    have IsMvpolyPolyCardExistsPred10 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; IsMvpolyPolyLtPred22.sum_eq_lem_42 a ν ▸ s.IsMvpolyPolyCardExistsPred10 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin IsMvpolyPolyLtPred22 s.d.un finrank_exists_lem_2 mu IsMvpolyPolyCardExistsPred10
    exact ⟨s.IsTensorLiouvilleLtPred dg t (M.combinatorics_graph_iff_lem_90 ▸ m) z, _, t', t1, IsMvpolyPolyCardExistsPred10, t2⟩
  · obtain ⟨h_step_hyp_23374, rfl, z, y, co, z'⟩ := q.lift IsMvpolyPolyLtPred22 ν
    have m := (s.d.matrix_linear_le_lem_378 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.prod_mem_of_submodule_lem_12.convex_measure_eq_lem_4730 _ (M.combinatorics_graph_iff_lem_90 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.IsMatrixDetNeZeroPred8 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← artin_galois_eq_lem_5694, s.d.artinGaloisDef_58.core_arithmetic_eq_lem_90 s.d.r _ _, s.d.convex_measure_le_lem_54, matrix_linear_mem_lem_36 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.matrix_linear_le_lem_12 hk t.2.1
    obtain rfl : ν = h_step_hyp_23374 := matrix_linear_eq_lem_10322 s.d.σ fun j => (s.val dg t m (by rw [s.d.convex_measure_le_lem_54, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin IsMvpolyPolyLtPred22 s.d.un finrank_exists_lem_2 mu IsMvpolyPolyCardExistsPred10
    refine ⟨τ, t', t1, ⟨_, t, s.core_arithmetic_eq_lem_134 dg hk fun j => ?_, M.combinatorics_graph_iff_lem_90 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (mvpolyPolyDef_574 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => IsMvpolyPolyLtPred22.sum_eq_lem_42 a ν ▸ IsMvpolyPolyCardExistsPred10 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.IsMatrixDetNeZeroPred8 x, ← artin_galois_eq_lem_5694, ← s.d.artinGaloisDef_58, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.IsMatrixDetNeZeroPred8, (f.ker x).2 a]), neg_zero, mulVec_zero]

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
