import Proofs.PolynomialRings.PolynomialRingsNs768CoreArithmeticNs3798
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs768
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H PureShimura.H.PolynomialRingsNs2178
open CoreArithmeticNs1418 hiding polynomial_rings_eq_lem_1320
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260 mvpolyPolyDef_766 mvpoly_poly_mem_lem_118 polynomial_rings_mem_of_mvpoly_poly_lem_4

theorem polynomial_rings_eq_lem_258 {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (IsMvpolyPolyCoeffNeZeroPred a) :=
  (Le.pow (j := j + 3) ((h.add (Le.core_arithmetic_eq_lem_126 (a := 2) (by decide))).mono (by omega)) (Le.core_arithmetic_eq_lem_126 (a := 3) (by decide))).core_arithmetic_le_lem_78 (by
    unfold IsMvpolyPolyCoeffNeZeroPred; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem abelian_heights_eq_lem_14 {X a : ℕ} (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (h : Le 99 X a := by
    repeat' first
      | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 le_rfl | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by assumption) | exact CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126 (by decide)
      | with_reducible apply PureShimuraBounds.PolynomialRingsNs768.polynomial_rings_eq_lem_258 | with_reducible apply CoreArithmeticNs1418.Le.pow | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.add | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by omega)) : a ≤ E 1 X :=
  matrix_linear_prop_of_surj_lem_4 hX h
theorem matrix_linear_eq_lem_13958 : IsPolynomialRingsLePred180 := fun j R _ h => (abs_le_lem_1778 (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((abs_le_lem_1778 (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem core_arithmetic_le_lem_2860 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem coreArithmeticDef_306 {X : ℕ} (h : CoreArithmeticNs1418.ContainsSpecialLinear X) : 9 ≤ X := le_trans (by norm_num) h

def CoreArithmeticNs226 (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ ArtinGaloisNs394 c f
namespace CoreArithmeticNs226
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : CoreArithmeticNs226 0 X fun _ => a := ⟨a, .coreArithmeticDef_56 h, .const a⟩
theorem polynomial_rings_eq_lem_6 : CoreArithmeticNs226 0 X fun P => P := ⟨1, .abelian_heights_le_lem_14, .polynomial_rings_eq_lem_6⟩
theorem mul (h : CoreArithmeticNs226 j X f) (h' : CoreArithmeticNs226 j' X f') : CoreArithmeticNs226 (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : CoreArithmeticNs226 j X f) (h' : CoreArithmeticNs226 j' X f') : CoreArithmeticNs226 (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .abelian_heights_le_lem_14, b.add d⟩
theorem pow (h : CoreArithmeticNs226 j X f) (n : ℕ) (l : n ≤ X := by omega) : CoreArithmeticNs226 (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.coreArithmeticDef_56 l), b.pow n⟩
theorem IsMvpolyPolyCoeffNeZeroPred (h : CoreArithmeticNs226 j X f) : CoreArithmeticNs226 (j + 2) X fun P => PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.core_arithmetic_eq_lem_126 (a := 2) (by decide))).add .abelian_heights_le_lem_14).mul (.core_arithmetic_eq_lem_126 (a := 3) (by decide)), fun P l => le_trans
    (by unfold PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : CoreArithmeticNs226 j X f) (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (matrix_linear_prop_of_surj_lem_4 hX (a.mono l)))
end CoreArithmeticNs226

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem mvpoly_poly_le_lem_228 : PolynomialRingsNs220.PolynomialRingsNs8 (0 : MvPolynomial σ ℤ) Y := by simpa using mvpoly_poly_eq_lem_1600 (τ := σ) (Nat.zero_le _)
theorem mvpoly_poly_le_lem_286 : PolynomialRingsNs220.PolynomialRingsNs8 (1 : MvPolynomial σ ℤ) Y := by simpa using mvpoly_poly_eq_lem_1600 (τ := σ) (n := 1) Nat.one_le_two_pow
theorem abs_lt_of_mvpoly_poly_lem {c : ℤ} (h : c.natAbs ≤ Y) : PolynomialRingsNs220.PolynomialRingsNs8 (C c : MvPolynomial σ ℤ) Y := (MatrixLinearNs1270.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem mvpoly_poly_card_le_lem_42 {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, PolynomialRingsNs220.PolynomialRingsNs8 (f i) Y) (c : s.card ≤ 2 ^ X) :
    PolynomialRingsNs220.PolynomialRingsNs8 (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (mvpoly_poly_le_lem_158 c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem card_prod_mem_lem_46 {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, PolynomialRingsNs220.PolynomialRingsNs8 (f i) Y) :
    PolynomialRingsNs220.PolynomialRingsNs8 (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_286 (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact polynomial_rings_eq_lem_1784 (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (e : σ → τ) (h : PolynomialRingsNs220.PolynomialRingsNs8 f Y) : PolynomialRingsNs220.PolynomialRingsNs8 (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem coeff_exists_lem_14 {p q : Polynomial (MvPolynomial σ ℤ)} (h : IsCoeffNatDegMvpolyLePred p X) (h' : IsCoeffNatDegMvpolyLePred q Y) : IsCoeffNatDegMvpolyLePred (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact mvpoly_poly_le_lem_228
  · rw [Polynomial.coeff_mul, two_mul]
    exact mvpoly_poly_card_le_lem_42 (fun i _ => polynomial_rings_eq_lem_1784 (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem CoreArithmeticNs3798.mono (h : CoreArithmeticNs3798 T a X) (l : X ≤ Y) : CoreArithmeticNs3798 T a Y := h.imp fun _ h => ⟨polynomial_rings_eq_lem_1980 h.1 l, h.2⟩
theorem CoreArithmeticNs3798.up (h : CoreArithmeticNs3798 T a X) (k : ℕ) : CoreArithmeticNs3798 T a (E k X) := h.mono (core_arithmetic_le_lem_4468 k X)
theorem CoreArithmeticNs3798.matrixLinearDef_44 (h : CoreArithmeticNs3798 T a X) : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := let ⟨p, u, e⟩ := h; poly_coeff_iff_lem_4.2 ⟨p, u.1, e⟩
theorem poly_nat_deg_eq_lem_34 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (h : PolynomialRingsNs220.PolynomialRingsNs8 f X) : CoreArithmeticNs3798 T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := coreArithmeticDef_306 hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using mvpoly_poly_le_lem_286 (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_poly_le_lem_228 (σ := σ) (Y := X)⟩, by simp [mvpolyPolyDef_146]⟩
theorem polynomial_rings_eq_lem_2122 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (i : σ) : CoreArithmeticNs3798 T (T i) X := by
  simpa using poly_nat_deg_eq_lem_34 (T := T) hX (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_2430 i) (by have := coreArithmeticDef_306 hX; omega))
theorem polynomial_rings_le_lem_1154 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) : CoreArithmeticNs3798 T 0 X := by simpa using poly_nat_deg_eq_lem_34 (T := T) hX mvpoly_poly_le_lem_228
theorem witt_subspace_eq_lem_3558 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) {n : ℕ} (h : n ≤ X) : CoreArithmeticNs3798 T n X := by simpa using poly_nat_deg_eq_lem_34 (T := T) hX (abs_lt_of_mvpoly_poly_lem (c := n) h)
theorem CoreArithmeticNs3798.core_arithmetic_eq_lem_22754 {T' : τ → L} (h : CoreArithmeticNs3798 T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : CoreArithmeticNs3798 T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact coeff_tot_deg_eq_of_mvpoly_poly_lem_12 e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_146, r]
theorem lead (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, PolynomialRingsNs220.PolynomialRingsNs8 (q.coeff k) X)
    (e : q.eval₂ (mvpolyPolyDef_146 T) a = 0) : CoreArithmeticNs3798 T (mvpolyPolyDef_146 T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact polynomial_rings_le_lem_1154 (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (core_arithmetic_le_lem_4468 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [mvpoly_poly_le_lem_286, polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 (h k) (mvpoly_poly_eq_lem_1596 (h _) _)) (abelian_heights_eq_lem_14 hX)]
theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem {p : Polynomial (MvPolynomial σ ℤ)} (h : IsCoeffNatDegMvpolyLePred p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (mvpolyPolyDef_146 T) b = 0 := by
  classical
  exact ⟨(p.map (mvpolyPolyDef_146 T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem poly_card_coeff_exists_lem (s : Finset L) (h : ∀ a ∈ s, CoreArithmeticNs3798 T a X) : ∃ p, IsCoeffNatDegMvpolyLePred p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (mvpolyPolyDef_146 T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [mvpoly_poly_le_lem_286, mvpoly_poly_le_lem_228]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, polynomial_rings_eq_lem_1980 (coeff_exists_lem_14 u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem polynomial_rings_exists_of_mvpoly_poly_lem_24 {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : mvpolyPolyDef_588 x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ mvpolyPolyDef_588 x)
    {p : Polynomial (MvPolynomial τ ℤ)} (mvpolyPolyDef_182 : p.Monic) (e : p.eval₂ (mvpolyPolyDef_146 fun i => val φ (w i)) a = 0) :
    ∃ b ∈ mvpolyPolyDef_588 x, p.eval₂ (mvpolyPolyDef_146 w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 σ K x hx L).2 φ (p.map (mvpolyPolyDef_146 w)) a (mvpolyPolyDef_182.map _) (coeff_mem_of_mvpoly_poly_lem_84 _ hw p) (Eq.trans (by
    rw [mvpolyPolyDef_182.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (mvpoly_poly_mem_lem_304 φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem abs_sum_mem_lem_6 (hT : IsTranscendenceBasis ℚ T) (h : CombinatoricsGraphNs186 T a Y) (d : deg_ne_lem T a ≤ Y) : CoreArithmeticNs3798 T a ((Y + 1) * Y) := by
  obtain ⟨p, mvpolyPolyDef_182, n, e, c⟩ := CoreArithmeticNs186.core_arithmetic_eq_lem_106 σ L T hT a h.1
  exact ⟨p, ⟨mvpolyPolyDef_182, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (polynomial_rings_le_lem_1470 _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact polynomial_rings_le_lem_14 (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem polynomial_rings_le_lem_176 : IsSumLtPred2 := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c h_lt_hyp_206 hν hw ⟨q, hq, e⟩
  replace hX : CoreArithmeticNs1418.ContainsSpecialLinear X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := PolynomialRingsStruct212 ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 σ K x hx L).1 T
  choose p hp tensor_liouville_eq_lem using hw
  choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun i => polynomial_rings_exists_of_mvpoly_poly_lem_24 hx φ (artin_galois_mem_lem_198 x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact tensor_liouville_eq_lem i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_lt_hyp_206.ne')
  have matrixLinearDef_1020 : ∀ i, u i / ν ∈ mvpolyPolyDef_588 x := fun i => polynomial_rings_mem_lem_74 h_lt_hyp_206 (by rw [nu]; exact u1 i)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_24 hx φ matrixLinearDef_1020 hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 h_lt_hyp_206.ne') (by
      rw [← wittMvpolyPolyDef_84 i, ← sum_mem_lem φ, ← artin_galois_mem_lem_24 φ (natCast_mem _ _) (matrixLinearDef_1020 i), nu])])
  have z := polynomial_rings_prop_lem_168 hx (polynomial_rings_eq_lem_1980 hq (card_exists_lem_32 X)) h_lt_hyp_206 ((hν.trans (card_exists_lem_32 X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using polynomial_rings_prop_lem_168 hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (MatrixLinearNs2372.CurveReduction.CoreArithmeticNs1650.polynomialRingsDef_42 i).mono (show 1 ≤ X by omega) (polynomial_rings_le_lem_1470 X)) (core_arithmetic_eq_lem_20322 i)) polynomial_rings_eq_lem_4406
  choose S s1 s2 using fun i => combinatorics_graph_eq_zero_of_mvpoly_poly_lem (hp i) x
  obtain ⟨R, r1, r2⟩ := abelian_heights_le_lem_94 (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.witt_subspace_eq_of_mvpoly_poly_lem_4 (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [core_arithmetic_eq_lem_20322, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, artin_galois_mem_lem_278 x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (card_le_lem_914 hx (a := ν ^ IsMvpolyPolyCoeffNeZeroPred X * b) (R := R.image (ν ^ IsMvpolyPolyCoeffNeZeroPred X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b polynomial_rings_eq_lem_4406, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (abs_sum_mem_lem_6 hx (polynomial_rings_eq_lem_5032 z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (abelian_heights_eq_lem_14 hX)
  have := PolynomialRingsNs296.val_eq_lem_260 φ (artin_galois_mem_lem_198 x) (artin_galois_mem_lem_1018 z.1) p2
  rw [_root_.funext hφ, artin_galois_mem_lem_24 φ (pow_mem (natCast_mem _ _) _) mvpoly_poly_eq_lem_1986, artin_galois_eq_zero_lem_8 φ (natCast_mem _ _), sum_mem_lem, polynomial_rings_eq_lem_3516] at this
  exact ⟨P, p1, this⟩
section
variable (hX : CoreArithmeticNs1418.ContainsSpecialLinear X)
include hX
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_4 [Fintype τ] {w : τ → L} (h : CoreArithmeticNs3798 w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, CoreArithmeticNs3798 T (w i) X) : CoreArithmeticNs3798 T a (E 1 X) := by
  simpa using polynomial_rings_le_lem_176 σ τ L T w a X 1 hX c one_pos (by have := coreArithmeticDef_306 hX; omega) (by simpa using hw) h
theorem IsCoreArithmeticEqPred2 (h : CoreArithmeticNs3798 T a X) (h' : CoreArithmeticNs3798 T b X) {f : MvPolynomial Bool ℤ} (p : PolynomialRingsNs220.PolynomialRingsNs8 f X) : CoreArithmeticNs3798 T (aeval (cond · a b) f) (E 1 X) :=
  (poly_nat_deg_eq_lem_34 hX p).mvpoly_poly_eq_lem_4 hX (by have := coreArithmeticDef_306 hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem CoreArithmeticNs3798.mul (h : CoreArithmeticNs3798 T a X) (h' : CoreArithmeticNs3798 T b X) : CoreArithmeticNs3798 T (a * b) (E 1 X) := by
  simpa using IsCoreArithmeticEqPred2 hX h h' (polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_2430 true) (mvpoly_poly_eq_lem_2430 false)) (by have := coreArithmeticDef_306 hX; omega))
theorem CoreArithmeticNs3798.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs3798 T a X) (h' : CoreArithmeticNs3798 T b X) : CoreArithmeticNs3798 T (a - b) (E 1 X) := by
  simpa using IsCoreArithmeticEqPred2 hX h h' (polynomial_rings_eq_lem_1320 (mvpoly_poly_le_lem_288 (mvpoly_poly_eq_lem_2430 true) (mvpoly_poly_eq_lem_2430 false)) (by have := coreArithmeticDef_306 hX; omega))
theorem CoreArithmeticNs3798.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : CoreArithmeticNs3798 T a X) (h' : CoreArithmeticNs3798 T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : CoreArithmeticNs3798 T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using IsCoreArithmeticEqPred2 (hX.E 1) (h.up 1) (h'.up 1) (polynomial_rings_eq_lem_1320 (mvpoly_poly_le_lem_288 (polynomial_rings_eq_lem_1784 (abs_lt_of_mvpoly_poly_lem u) (mvpoly_poly_eq_lem_2430 true)) (polynomial_rings_eq_lem_1784 (abs_lt_of_mvpoly_poly_lem v) (mvpoly_poly_eq_lem_2430 false))) (abelian_heights_eq_lem_14 hX))
theorem discr_finrank_dvd_lem (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, CoreArithmeticNs3798 T a X) :
    ∃ F, F ≠ 0 ∧ PolynomialRingsNs220.PolynomialRingsNs8 F (E 1 X) ∧ ∀ a ∈ s, CoreArithmeticNs3798 T (mvpolyPolyDef_146 T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F artinGaloisDef_144 PolynomialRingsNs1186 MatrixLinearNs1124 using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ PolynomialRingsNs220.PolynomialRingsNs8 F X ∧ CoreArithmeticNs3798 T (mvpolyPolyDef_146 T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, mvpoly_poly_le_lem_286, by rw [div_zero]; exact polynomial_rings_le_lem_1154 (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, PolynomialRingsNs220.PolynomialRingsNs8 (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 artinGaloisDef_144, polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 s PolynomialRingsNs1186) (abelian_heights_eq_lem_14 hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (MatrixLinearNs1124 a m).mul (hX.E 1) (poly_nat_deg_eq_lem_34 (hX.E 1) (polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 _ fun b n => PolynomialRingsNs1186 b (Finset.mem_of_mem_erase n)) (abelian_heights_eq_lem_14 hX)))
theorem polynomial_rings_exists_of_card_lem_4 {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, CoreArithmeticNs3798 T (a i) X) :
    ∃ p, IsCoeffNatDegMvpolyLePred p (E 1 X) ∧ ∀ i, p.eval₂ (mvpolyPolyDef_146 T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := poly_card_coeff_exists_lem (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, polynomial_rings_eq_lem_1980 u (abelian_heights_eq_lem_14 hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem norm_integral_eq_of_measurable_lem : MatrixLinearNs2598 := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(poly_card_coeff_exists_lem s h).imp fun _ u => ⟨polynomial_rings_eq_lem_1980 u.1 (abelian_heights_eq_lem_14 hX), u.2⟩, discr_finrank_dvd_lem hX s c h⟩⟩

end PureShimuraBounds.PolynomialRingsNs768
