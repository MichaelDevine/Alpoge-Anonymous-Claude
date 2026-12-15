import Proofs.PolynomialRings.HMvpolyPolyStruct158
import Proofs.CoreArithmetic.ArtinGaloisNs2632AbsEq568
import Proofs.CoreArithmetic.ArtinGaloisNs1208DetSumEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.ArtinGaloisNs1208
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem matrix_linear_eq_lem_2284 [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : CombinatoricsGraphNs12 X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : CombinatoricsGraphNs12 Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem matrix_linear_prop_lem_470 [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : CombinatoricsGraphNs12 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : CombinatoricsGraphNs12 X B' k a' b := matrix_linear_eq_lem_2284 (π := id) h l (Set.mapsTo_id _) e
theorem matrix_linear_eq_lem_6272 {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : MatrixLinearNs510 X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    MatrixLinearNs510 Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem matrix_linear_eq_lem_7718 {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : IsPolynomialRingsEqPred490 m ℝ) :
    coreArithmeticDef_224 α (coreArithmeticDef_224 α' y) = y := by
  rw [coreArithmeticDef_224, coreArithmeticDef_224, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem det_exists_lem_16 (jac : MvpolyPolyMatrixStruct36) {D D' : PolynomialRingsNs280} {α N β β'} (h : D'.MatrixLinearNs62 D α) (d : ∀ i k, (α i k).den ∣ N) (MatrixLinearNs996 : 0 < N) (b : ComplexAnalyticNs18 D β) (b' : ComplexAnalyticNs18 D' β') :
    ∃ J, SchemesCurvesNs116 D D' β β' (coreArithmeticDef_224 α) J (N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := jac D D' α N β β' h d MatrixLinearNs996 b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, fun f u => (prop_fld_68 f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ prop_fld_1064 M k f u⟩
  refine .trans ?_ (det_sum_eq_of_matrix_lem_34 e (s (coreArithmeticDef_224 α y)) (fun j i => matrix_eq_lem_36 D (β i) (s · j) (coreArithmeticDef_224 α y)) (J y))
  simp only [deriv_dvd_lem, fun j => (prop_fld_68 _ (u j)).2 y m]

theorem matrix_lt_lem_42 {D D' : PolynomialRingsNs280} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : SchemesCurvesNs116 D D' β β' π J L) (t' : SchemesCurvesNs116 D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : CoreArithmeticNs40 D' M w z' Δ) (b : ComplexAnalyticNs18 D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.core_arithmetic_eq_lem_19028 β' b y u
  obtain ⟨g, abelianHeightsDef_260⟩ := t.wr
  obtain ⟨g', complexAnalyticDef_38⟩ := t'.wr
  have := (abelianHeightsDef_260 _ (fun j => t'.artin_galois_prop_lem_1672.2.2 _ (e'.polynomial_rings_iff_lem_218 (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (complexAnalyticDef_38 (fun x => z' x ∘ I) (fun j => (e'.polynomial_rings_iff_lem_218 (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem complex_analytic_prop_lem_94 {D D' : PolynomialRingsNs280} {α N} (i : D'.MatrixLinearNs62 D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs) :
    ∃ α', D.MatrixLinearNs62 D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, x, x', _, A', -, u, v⟩ := ArtinGaloisNs2632.det_exists_lem_20 i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [core_arithmetic_le_lem_4728] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => linear_recurrence_dvd_of_coprime_supp_lem (congrFun (congrFun u i) k) p ?_, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩
  rw [v]
  exact dvd_mul_left _ _
theorem matrix_linear_prop_lem_744 {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, CombinatoricsGraphNs12 Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, CombinatoricsGraphNs12 Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : CombinatoricsGraphNs186 B₁ d) (hd' : CombinatoricsGraphNs186 B₂ d')
    (le : B₁ + B₂ ≤ B) (convexMeasureDef_642 : l ≠ 0) (h_step_hyp_50664 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    CoreArithmeticNs6 Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => matrix_linear_prop_lem_470 (K.witt_subspace_eq_lem_1110 (h j) hd') le fun y _ => ?_,
    fun j => matrix_linear_prop_lem_470 ((LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ _ Y _ 0 w' 1 _ a b one_pos (K.witt_subspace_eq_lem_1110 (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem polynomial_rings_eq_lem_5390 {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : CombinatoricsGraphNs186 B₁ d) (hd' : CombinatoricsGraphNs186 B₂ d') (le : B₁ + B₂ ≤ B) : CombinatoricsGraphNs186 B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem polynomial_rings_le_lem_48 {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (MatrixLinearNs996 : 0 < N) (h_lt_hyp_206 : 0 < ν) (linear_recurrence_eq_lem_476 : 0 < k) (h_step_hyp_51258 : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := abelian_heights_le_lem_14 (c := c) b MatrixLinearNs996 h_lt_hyp_206 (mul_pos (pow_pos MatrixLinearNs996 2) h_step_hyp_51258) (Nat.mul_le_mul (Nat.pow_le_pow_right MatrixLinearNs996 (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have polynomial_rings_not_lem_24 := abelian_heights_le_lem_14 (c := c) (Δ := Δ) b MatrixLinearNs996 h_lt_hyp_206 (mul_pos (pow_pos (mul_pos (pow_pos MatrixLinearNs996 2) h_step_hyp_51258) 2) linear_recurrence_eq_lem_476)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem core_arithmetic_eq_lem_224 : IsPolynomialRingsEqPred762 := by
  intro _ jac det_eq_lem_278 n
  obtain ⟨c, H⟩ := det_eq_lem_278 n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B N ν l m m' k k' b MatrixLinearNs996 h_lt_hyp_206 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have linear_recurrence_eq_lem_476 : ∀ D : PolynomialRingsNs280, 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_14 (R := ℚ) D.mem)))
  have mvpolyPolyDef_182 : ∀ {D : PolynomialRingsNs280} {r M w} {z : _ → Fin r → ℂ} {β lam}, MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos MatrixLinearNs996 2) (linear_recurrence_eq_lem_476 D')
  have le := polynomial_rings_le_lem_48 c b MatrixLinearNs996 h_lt_hyp_206 (linear_recurrence_eq_lem_476 D) (linear_recurrence_eq_lem_476 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B _ ν l l' m m' b L1 h_lt_hyp_206 e e' (mvpolyPolyDef_182 a) (mvpolyPolyDef_182 a')
  obtain ⟨d', h_finrank_le_hyp_128, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_step_hyp_60558 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (linear_recurrence_eq_lem_476 D)) h_lt_hyp_206 e' e
    (mvpolyPolyDef_182 a') (mvpolyPolyDef_182 a)
  refine ⟨d * d', mul_ne_zero d0 h_finrank_le_hyp_128, polynomial_rings_eq_lem_5390 hd hd' le, fun α i deriv_norm_integral_le_lem_2 c1 c2 => ?_⟩
  obtain ⟨α', i', h_le_hyp_9062, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := complex_analytic_prop_lem_94 i deriv_norm_integral_le_lem_2 L1
  obtain ⟨J, t⟩ := det_exists_lem_16 jac i deriv_norm_integral_le_lem_2 MatrixLinearNs996 a.1 a'.1
  obtain ⟨J', t'⟩ := det_exists_lem_16 jac i' h_le_hyp_9062 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_step_hyp_60558 ^ w / lam ^ w') e'.pos.2.2.2.1
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_6272 c2 t'.on.1 t'.on.2
  simp only [matrix_linear_eq_lem_7718 core_arithmetic_le_lem_4728] at matrix_linear_eq_lem_12938
  obtain ⟨φ, f, g⟩ := t.artin_galois_prop_lem_1672.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    matrix_linear_prop_lem_744 (J' := fun y => J' (coreArithmeticDef_224 α y)) (h _ J t c1) (fun j => matrix_linear_eq_lem_2284 (h' _ J' t' matrix_linear_eq_lem_12938 j) le_rfl t.on.1 fun y _ => by rw [matrix_linear_eq_lem_7718 core_arithmetic_le_lem_2850])
      hd hd' le a.2.1 a'.2.1 hρ (matrix_lt_lem_42 t t' (matrix_linear_eq_lem_7718 core_arithmetic_le_lem_2850) e' a'.1)⟩

end PureShimura.PolynomialRingsNs1568.H.ArtinGaloisNs1208
