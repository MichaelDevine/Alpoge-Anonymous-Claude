import Proofs.CoreArithmetic.MatrixLinearNs2294PolynomialRingsLe
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticExists
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294 PureShimura.CoreArithmeticNs1734 PolynomialRingsNs274
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n N l l₀ R b p : ℕ} {H : ArtinGaloisNs1828 N l} {H₀ : ArtinGaloisNs1828 n l₀}

def CombinatoricsGraphNs1094 (R : ℕ) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (g : CoreArithmeticNs3436 D C) : Prop := ContainsSpecialLinear R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, PolynomialRingsNs410 R (g.P₀ i j)
def MatrixLinearNs2224 (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (_ : X = IsPrimePrimeExistsPred P) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C), Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ R, CombinatoricsGraphNs1094 R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), e.toCoreArithmeticNs3436 = g → c < p → P e c
theorem CombinatoricsGraphNs1094.matrix_linear_le_lem_4 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {g : CoreArithmeticNs3436 D C} (h : CombinatoricsGraphNs1094 R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def PolynomialRingsNs922 (R k : ℕ) : ℕ := tensorPower^[k] R
theorem combinatorics_graph_eq_lem_2142 (k) : tensorPower (PolynomialRingsNs922 R k) = PolynomialRingsNs922 R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem combinatorics_graph_le_lem_1108 (j k) : tensorPower^[j] (PolynomialRingsNs922 R k) = PolynomialRingsNs922 R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem polynomial_rings_le_lem_388 (k) : tensorPower R ≤ PolynomialRingsNs922 R (k + 1) := polynomial_rings_le_lem_1484 (k := 1) le_add_self R
theorem combinatorics_graph_le_lem_170 (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : CombinatoricsGraphNs618 R k ≤ PolynomialRingsNs922 R 2 :=
  artin_galois_le_of_nat_deg_lem (x := tensorPower R) ((matrix_linear_exists_lem_1464 R).trans le_self_add) ((artin_galois_le_of_nat_deg_lem le_self_add (by omega)).trans le_self_add)
theorem core_arithmetic_eq_lem_826 (h : 99 ≤ R) (k) : 99 * PolynomialRingsNs922 R k ≤ PolynomialRingsNs922 R (k + 1) := (tensor_liouville_le_lem_8 (h.trans (polynomial_rings_le_lem_384 k R)) le_rfl).trans (combinatorics_graph_eq_lem_2142 k).le
theorem sum_le_lem_1056 {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ PolynomialRingsNs922 R (k + 1)) : ∑ s, f s ≤ PolynomialRingsNs922 R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((tensor_liouville_le_lem_8 (by simpa using (tensor_liouville_le_lem_8 c c).trans (polynomial_rings_le_lem_388 k)) le_rfl).trans (combinatorics_graph_eq_lem_2142 _).le)
theorem combinatorics_graph_le_lem_2872 (h : ContainsSpecialLinear R) : 99 ≤ R ∧ R ≤ PolynomialRingsNs922 R 30 ∧ CombinatoricsGraphNs618 R 3 ≤ PolynomialRingsNs922 R 30 ∧ CombinatoricsGraphNs618 R 5 ≤ PolynomialRingsNs922 R 30 ∧ CombinatoricsGraphNs618 R 6 ≤ PolynomialRingsNs922 R 30 ∧ 99 * PolynomialRingsNs922 R 30 ≤ PolynomialRingsNs922 R 31 ∧
    99 * PolynomialRingsNs922 R 31 ≤ PolynomialRingsNs922 R 32 ∧ 99 * PolynomialRingsNs922 R 32 ≤ PolynomialRingsNs922 R 33 :=
  have a := core_arithmetic_le_lem_5504 h
  have b : PolynomialRingsNs922 R 2 ≤ PolynomialRingsNs922 R 30 := polynomial_rings_le_lem_1484 (by omega) R
  ⟨a, polynomial_rings_le_lem_384 _ _, (combinatorics_graph_le_lem_170 a).trans b, (combinatorics_graph_le_lem_170 a).trans b, (combinatorics_graph_le_lem_170 a).trans b, core_arithmetic_eq_lem_826 a _, core_arithmetic_eq_lem_826 a _, core_arithmetic_eq_lem_826 a _⟩

open Polynomial in
theorem combinatorics_graph_exists_lem_24 {a : ℂ} (h : PolynomialRingsNs410 R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : ArtinGaloisNs1838.SchemesCurvesNs592.PolynomialRingsNs62 p ι)
    (c : PolynomialRingsNs922 R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.MatrixLinearNs2644.norm_le_lem_130 R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ PolynomialRingsNs922 R j := fun j => r.trans (polynomial_rings_le_lem_384 j R)
  have h1 : PolynomialRingsNs410 (PolynomialRingsNs922 R 5) (R.factorial * a) := combinatorics_graph_le_lem_1108 4 1 ▸ card_sum_le_lem_134 (by
    simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := R.factorial) (R := PolynomialRingsNs922 R 1) (by simpa using (polynomial_rings_le_lem_838 R).trans (polynomial_rings_le_lem_388 0)) (one_le_two.trans (r' 1))) (polynomial_rings_le_lem_1476 h (matrix_linear_exists_lem_1464 R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((polynomial_rings_le_lem_384 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have matrix_linear_eq_lem_4104 : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : PolynomialRingsNs410 (PolynomialRingsNs922 R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 h1 (polynomial_rings_le_lem_384 4 _)) (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (polynomial_rings_le_lem_384 4 _))
    rw [combinatorics_graph_le_lem_1108, combinatorics_graph_le_lem_1108, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.MatrixLinearNs2644.norm_le_lem_130 _ _ (K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.matrix_linear_exists_of_poly_lem ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ matrix_linear_eq_lem_4104))))
theorem det_eq_lem_136 {P : CoreArithmeticNs1920 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, PolynomialRingsNs410 R (P i j)) : PolynomialRingsNs410 (PolynomialRingsNs922 R 12) P.det := by
  have r' := r.trans (polynomial_rings_le_lem_384 4 R)
  rw [det_apply', ← combinatorics_graph_le_lem_1108 4 8]
  refine card_sum_prod_le_lem_10 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (polynomial_rings_le_lem_838 R)).trans (polynomial_rings_le_lem_388 7))
    fun σ _ => combinatorics_graph_le_lem_1108 4 4 ▸ card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 ?_ (one_le_two.trans r')) (prod_le_of_card_lem_2 (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem det_sum_exists_lem_2 (w : IsNcardAbsExistsPred22) {P : CoreArithmeticNs1920 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, PolynomialRingsNs410 R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ PolynomialRingsNs922 R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ PolynomialRingsNs922 R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => PolynomialRingsNs922 R 13, sum_le_lem_1056 c fun _ => polynomial_rings_le_lem_1484 (by omega) R, fun _ _ e => combinatorics_graph_exists_lem_24 (a _ _) r (ArtinGaloisNs1838.SchemesCurvesNs592.matrixLinearDef_38 w e)⟩, _,
    (combinatorics_graph_le_lem_1108 13 12).le.trans (polynomial_rings_le_lem_1484 (by omega) R), fun _ e => combinatorics_graph_exists_lem_24 (K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem (det_eq_lem_136 c r a)) (r.trans (polynomial_rings_le_lem_384 _ _)) (ArtinGaloisNs1838.SchemesCurvesNs592.matrixLinearDef_38 w e)⟩

def CoreArithmeticNs3878 (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem matrix_eq_lem_1140 (w : IsNcardAbsExistsPred22) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → CoreArithmeticNs3878 b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (IsProdLePred14 e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((ArtinGaloisNs1838.SchemesCurvesNs592.matrixLinearDef_38 w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (IsProdLePred14 e), ← map_mul, hu, map_one, one_mul]⟩
theorem submodule_matrix_eq_zero_lem_8 (L : MatrixMatrixSumStruct n) : matrix_linear_mem_lem_2370 L ℂ = (Int.castRingHom ℂ).mapMatrix (matrix_linear_mem_lem_2370 L ℤ) := Matrix.ext fun _ _ => by simp [matrix_linear_mem_lem_2370]
theorem solve {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℂ} (h : ∀ i, (matrix_linear_mem_lem_2370 L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (matrix_linear_mem_lem_2370 L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := core_arithmetic_mem_of_matrix_lem_60 (M := (matrix_linear_mem_lem_2370 L ℂ).adjugate) (fun i j => by rw [submodule_matrix_eq_zero_lem_8, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, submodule_matrix_eq_zero_lem_8, ← RingHom.map_det] at this
theorem matrix_det_ne_zero_lem_40 (σ : Std H) : (matrix_linear_mem_lem_2370 H.L ℤ).det ≠ 0 := fun z => det_le_lem_16 σ (by rw [det_le_lem_38, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem combinatorics_graph_eq_zero_lem_636 (σ : Std H) {J : Finset (Fin N)} {π} (a : MatrixLinearNs1998 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ artin_galois_le_lem_2990 i = if i ∈ J then artin_galois_le_lem_2990 i else 0) : CoreArithmeticNs3878 (CombinatoricsGraphNs618 R 3) π := by
  refine ⟨_, matrix_det_ne_zero_lem_40 σ, le_of_add_le_left (det_card_le_of_matrix_lem σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ artin_galois_le_lem_2990 j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, artin_galois_le_lem_2990, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ artin_galois_le_lem_2990 j ∈ IsMatrixLinearExistsPred476 H := matrix_linear_mem_lem_1746 σ fun y m => by rw [← a.r, matrix_linear_eq_zero_lem_94 σ m (matrix_linear_eq_zero_lem_206 (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), matrix_linear_eq_lem_12614, matrix_mem_lem_184 c, deriv_coeff_nat_deg_eq_lem_10]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [matrix_linear_eq_zero_lem_1546 σ c z]; exact zero_mem _
  have := congrFun ((matrix_eq_lem_1394 c i).symm.trans ((a.mvpoly_poly_le_of_submodule_lem _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show artin_galois_le_lem_2990 i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [artin_galois_eq_lem_5694, deriv_coeff_nat_deg_eq_lem_10], by simp]
include s₀
theorem combinatorics_graph_eq_lem_5126 (q : MatrixLinearNs492 H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : CoreArithmeticNs3878 (CombinatoricsGraphNs618 R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.IsMvpolyPolyLtPred22
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.sqrt_norm_le_lem_4 (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(convexMeasureDef_464 q.σ).2, q.hm, fun i f => ⟨q.sqrt_norm_le_lem_4 (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.matrix_linear_eq_lem_4444 (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.matrix_linear_ne_zero_lem_306 z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem combinatorics_graph_eq_of_matrix_lem_40 (q : MatrixLinearNs492 H H₀ Q) (d : CoreArithmeticNs3878 (CombinatoricsGraphNs618 R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : MatrixLinearNs1998 H₀.L (S * Q)) : CoreArithmeticNs3878 (CombinatoricsGraphNs618 R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (matrix_det_ne_zero_lem_40 q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (det_card_le_of_matrix_lem q.σ₀ s₀ h)).trans
    (abs_le_lem_734 h (by omega))) d1).trans ((sq _).symm.trans_le (matrix_linear_le_lem_1564 (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ artin_galois_le_lem_2990 j) = S * ad H.L ℂ (artin_galois_le_lem_2990 j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← artin_galois_eq_lem_5694, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.mvpoly_poly_le_of_submodule_lem, ← mulVec_mulVec, q.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec (artin_galois_le_lem_2990 j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, artin_galois_eq_lem_5694]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ artin_galois_le_lem_2990 j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), matrix_linear_eq_lem_12614, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← matrix_linear_eq_lem_12614, ← smul_dotProduct, submodule_matrix_eq_zero_lem_8]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨matrix_linear_mem_lem_2370 H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem polynomial_rings_le_lem_14 {z : ℤ} (a : MatrixLinearNs1892 R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ PolynomialRingsNs922 R 3 :=
  (artin_galois_le_of_nat_deg_lem le_add_self (((a.absDef_436 (k := 2) h (by nlinarith)).trans (combinatorics_graph_le_lem_170 h)).trans le_self_add)).trans (combinatorics_graph_eq_lem_2142 2).le
theorem combinatorics_graph_ne_zero_of_sum_lem_8 (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ PolynomialRingsNs922 R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (matrix_linear_eq_zero_lem_1600 h ((card_le_lem_6 σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).core_arithmetic_prop_lem_12 h (s.wt σ j k)).le h
  ⟨sum_le_lem_1056 s.1 fun t => (polynomial_rings_le_lem_14 s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (polynomial_rings_le_lem_1484 (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem prime_exists_lem_34 (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → MatrixLinearNs510 H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ PolynomialRingsNs922 R 30, ∀ t, schemesCurvesDef_666 H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (schemesCurvesDef_666 H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := matrix_linear_eq_zero_lem_1600 h ((card_le_lem_6 σ).trans s.1) 3
  refine ⟨μ, PolynomialRingsNs922 R 3, polynomial_rings_le_lem_1484 (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (schemesCurvesDef_666 H ν t) fun k => by
    have w := fun i => ((val_iff_lem_104 σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).IsMvpolyPolyCardExistsPred10 t.1
        have := (c o z).IsMvpolyPolyCardExistsPred10 t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [MatrixLinearNs1892, schemesCurvesDef_666, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := polynomial_rings_le_lem_14 s h v
  generalize schemesCurvesDef_666 H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine matrix_linear_ne_zero_of_prime_lem_6 q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end PureShimuraBounds.MatrixLinearNs1452
