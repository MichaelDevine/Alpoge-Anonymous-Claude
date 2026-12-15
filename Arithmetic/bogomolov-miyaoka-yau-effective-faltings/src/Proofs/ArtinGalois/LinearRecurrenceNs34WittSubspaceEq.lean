import Proofs.ArtinGalois.ArtinGaloisNs2700Split
import Proofs.LinearRecurrence.LinearRecurrenceNs34ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.LinearRecurrenceNs34

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting Val Data2
open ArtinGaloisNs2700 (split core_arithmetic_prop_of_prime_lem_8)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem witt_subspace_eq_lem_48 (V : ValuationSubring K) {c s x a : K} (hc : c ∈ V) (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - c * x ^ 6 - x ^ 2 + c) (h0 : V.valuation (6 * (1 - c ^ 3) ^ 2) = 1)
    (h1 : (1 / x) ^ 2 * (s * a) ∈ V) (h2 : (x * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) / a) ^ 2 * (s * a) ∈ V) : s ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * s ∈ V) : s ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : s * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    refine aux h0 ?_
    convert add_mem (mul_mem (mul_mem (convex_measure_mem_lem_12 hc h).1 (pow_mem h 2)) h1) (mul_mem (convex_measure_mem_lem_12 hc h).2 h3) using 1
    rw [← artin_galois_eq_lem_1140 c x, ← e]
    field_simp
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem tendsto_exists_lem (X : Frame k K) (c : ℕ) :
    X.D (X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) = X.x * (8 * X.x ^ 6 - 6 * c * X.x ^ 4 - 2) := by
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, X.D.map_natCast, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem artin_galois_ne_zero_lem_298 (c : ℕ) : algebraMap k K (6 * (1 - c ^ 3) ^ 2) = 6 * (1 - c ^ 3) ^ 2 := by
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_natCast]

theorem sum_eq_lem_32 [MatrixLinearNs232 k K] (cl : LinearRecurrenceNs64) (derivDef_58 : ArtinGaloisNs3152.ArtinGaloisStruct266) (X : Frame k K) {y : K} (hy : y ≠ 0) {c : ℕ}
    (c1 : (6 * (1 - c ^ 3) ^ 2 * c : k) ≠ 0) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) :
    (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  refine (coeff_sum_iff_lem_2 cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := derivDef_58 k K X Q
  have hD := tendsto_exists_lem X c
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.suppSumProdDef 0 x
  · have hx := (cl.val_fld_892 k K Q x).mpr h
    have hc := natCast_mem Q.R c
    have h1 : Q.suppSumProdDef 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem]
      rw [cl.val_fld_892, Q.matrix_linear_iff_lem_570 (pow_ne_zero 2 hy), Q.artin_galois_eq_lem_18 cl.val_eq_lem_308 hy] at this
      exact .inr (by omega)
    obtain ⟨hp, hq⟩ := convex_measure_mem_lem_12 hc hx
    have h2 : 6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x ∈ Q.R ∧
        (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]
    rw [cl.val_fld_892, cl.val_fld_892] at h2
    have h3 := Q.matrix_linear_le_lem_176 cl.val_eq_lem_308 (Q.artin_galois_eq_lem_1500 cl.val_fld_270 (6 * (1 - c ^ 3) ^ 2 * c)⁻¹) (Q.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482
      (Q.matrix_linear_le_lem_176 cl.val_eq_lem_308 h2.1 (Q.sum_mem_lem_1812 (neg_nonpos.mpr (d1 h)) h1)) (Q.matrix_linear_le_lem_176 cl.val_eq_lem_308 h2.2 (polynomial_rings_eq_lem_3096 cl X h1)))
    convert abs_prod_eq_lem_20 cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    rw [eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr c1), mul_inv_eq_iff_eq_mul₀ hy, map_mul, artin_galois_ne_zero_lem_298, map_natCast]
    linear_combination -(6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x) * e +
      (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * hD + (x ^ 7 - c * x ^ 5 - x) * x * artin_galois_eq_lem_1140 (c : K) x
  · have t := ConvexMeasureNs74.artin_galois_exists_lem_16 cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.matrix_linear_iff_lem_570 x0] at h
    have combinatoricsGraphDef_290 := ConvexMeasureNs74.const cl (y := Q) c
    have h1 := (((((combinatoricsGraphDef_290.mul cl (t.pow cl 8)).core_arithmetic_prop_lem_12 cl (t.pow cl 6)).core_arithmetic_prop_lem_12 cl (combinatoricsGraphDef_290.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).core_arithmetic_eq_lem_90 cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.matrix_linear_le_lem_176 cl.val_eq_lem_308 (abs_prod_eq_lem_20 cl (.inr (Q.artin_galois_eq_lem_9850 cl.val_eq_lem_308 x0).ge : Q.suppSumProdDef (-Q.nat_deg_exists_lem x) x⁻¹) 8) h1
    refine Q.sum_mem_lem_1812 (m := (8 : ℕ) * -Q.nat_deg_exists_lem x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_natCast, map_one]
    congr 1
    field_simp
    ring

theorem artin_galois_not_of_fin_place_lem (cl : LinearRecurrenceNs64) (derivDef_58 : ArtinGaloisNs3152.ArtinGaloisStruct266) (va : Val.CoreArithmeticNs134) (pl : WittSubspaceNs2.WittSubspaceNs188) {F K : Type} [Field F]
    [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] {n g : ℕ} (P : Plane F K n)
    (X : Frame ArtinGaloisStruct462 K) {y : K} (l : FinitePlace F) (top : adjoin ArtinGaloisStruct462 {X.x, y} = ⊤) (hy : y ≠ 0) {c : ℕ} (c0 : c ≠ 0)
    (combinatoricsGraphDef_290 : 5 ∣ c) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) (rat : P.WittSubspaceNs42 F X.x) (hl : l 5 < 1) :
    ¬IsSubmoduleSumFinPlaceIffPred P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.mvpoly_poly_exists_lem_152]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.mvpoly_poly_exists_lem_152, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.val_fld_5240 ArtinGaloisStruct462 _ nat
  generalize E.fin l = v at *
  have core_arithmetic_eq_lem_15176 (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast core_arithmetic_eq_lem_15176 n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast core_arithmetic_eq_lem_15176 5 ▸ hl
  replace combinatoricsGraphDef_290 : β c < 1 := by
    obtain ⟨d, rfl⟩ := combinatoricsGraphDef_290
    rw [Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (nat d)).trans_lt hl
  have h_eq_hyp_2792 : β 6 = 1 := by
    rw [show (6 : ArtinGaloisStruct462) = 1 + 5 by norm_num]
    exact β.map_one_add_of_lt hl
  have unit : β (6 * (1 - c ^ 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, h_eq_hyp_2792, β.map_one_sub_of_lt (by rw [map_pow]; exact pow_lt_one' combinatoricsGraphDef_290 three_ne_zero), one_pow, one_mul]
  have c1 : (6 * (1 - c ^ 3) ^ 2 * c : ArtinGaloisStruct462) ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, map_zero] at unit; exact zero_ne_one unit) (Nat.cast_ne_zero.mpr c0)
  have core_arithmetic_eq_lem_20322 : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← h_eq_hyp_2792, show (6 : ArtinGaloisStruct462) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 3))
  have x0 : X.x ≠ 0 := by simpa using artin_galois_ne_lem_38 X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).mp ((h1 2 le_rfl).1.ge (sum_eq_lem_32 cl derivDef_58 X hy c1 e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, core_arithmetic_eq_lem_15176] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, PolynomialRingsNs1990, MatrixLinearNs1474⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at MatrixLinearNs1474
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at MatrixLinearNs1474
    have h4 : V.valuation (algebraMap ArtinGaloisStruct462 K (6 * (1 - c ^ 3) ^ 2)) = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((PolynomialRingsNs1990 (6 * (1 - c ^ 3) ^ 2)⁻¹).mpr (by rw [core_arithmetic_eq_lem_15176, map_inv₀, unit]; simp))
      rw [map_inv₀, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((PolynomialRingsNs1990 _).mpr (by rw [core_arithmetic_eq_lem_15176, unit]; simp))) (h5.resolve_left ?_)
      rw [le_zero_iff, map_eq_zero, map_eq_zero]
      exact left_ne_zero_of_mul c1
    rw [artin_galois_ne_zero_lem_298] at h4
    have := (hi j).trans ((PolynomialRingsNs1990 _).mp (witt_subspace_eq_lem_48 V (natCast_mem V c) x0 y2 e h4 (X.hD ▸ MatrixLinearNs1474 X.x (by simp))
      (by rw [← tendsto_exists_lem X c, ← e]; exact MatrixLinearNs1474 _ (by simp))))
    exact_mod_cast core_arithmetic_eq_lem_15176 _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (c : ArtinGaloisStruct462) (n := m + 2) m.succ.succ_pos
  have core_arithmetic_le_lem_4402 : 0 < β c := (Valuation.pos_iff β).mpr (right_ne_zero_of_mul c1)
  have val_fld_864 (m) : β (r m) ^ (m + 2) = β c := by rw [← map_pow, hr]
  have abelianHeightsDef_526 (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, core_arithmetic_le_lem_4402.ne] using val_fld_864 m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (val_fld_864 m ▸ combinatoricsGraphDef_290)
  have := (cl.artinGaloisDef_748 ArtinGaloisStruct462 K X.x (artin_galois_ne_lem_38 X)).1
  choose μ hμ using fun m => (va.matrix_linear_eq_lem_10600 ArtinGaloisStruct462 K β X.x 0).1 (β (r m)) (abelianHeightsDef_526 m)
    (fun h => (minpoly.mem_range_of_degree_eq_one ArtinGaloisStruct462 _ (IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462
      (minpoly.irreducible h.isIntegral))).elim fun a ha => artin_galois_ne_lem_38 X a ha.symm) inferInstance
  have polynomial_rings_eq_of_matrix_lem_166 (m a) : μ m (algebraMap ArtinGaloisStruct462 K a) = β a := by
    have := hμ m (.C a)
    rw [Polynomial.aeval_C, (va.poly ArtinGaloisStruct462 β 0 (β (r m)) (abelianHeightsDef_526 m)).const] at this
    exact_mod_cast this
  have val_fld_5106 (m) : μ m c = β (r m) ^ (m + 2) := by rw [val_fld_864, ← polynomial_rings_eq_of_matrix_lem_166 m, map_natCast (algebraMap ArtinGaloisStruct462 K)]
  have IsMatrixLinearLePred76 (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly ArtinGaloisStruct462 β 0 (β (r m)) (abelianHeightsDef_526 m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / c ∈ {φ ∈ (μ m').valuationSubring | P.WittSubspaceNs42 F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq,
      and_iff_left (show P.WittSubspaceNs42 F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_natCast]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, IsMatrixLinearLePred76, val_fld_5106, div_le_one₀ (pow_pos (abelianHeightsDef_526 _) _),
      pow_le_pow_iff_right_of_lt_one₀ (abelianHeightsDef_526 _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.WittSubspaceNs42 F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, polynomial_rings_eq_of_matrix_lem_166, core_arithmetic_eq_lem_15176]
    exact NNReal.coe_le_coe.symm
  have primeDef_66 : y ^ 2 ∈ ArtinGaloisStruct462⟮X.x⟯ := by
    have := mem_adjoin_simple_self ArtinGaloisStruct462 X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, _root_.natCast_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top primeDef_66 u
    refine core_arithmetic_prop_of_prime_lem_8 (X.x • X.D) (μ m) _ (by rw [← core_arithmetic_eq_lem_20322, ← polynomial_rings_eq_of_matrix_lem_166 m, map_ofNat (algebraMap ArtinGaloisStruct462 K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) primeDef_66)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, IsMatrixLinearLePred76]
    exact_mod_cast ArtinGaloisNs2420.val_le_lem_234 va.poly X β 0 (ρ := β (r m)) (abelianHeightsDef_526 m) _ (hμ m) a ha
  have core_arithmetic_eq_lem_23628 : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, polynomial_rings_eq_of_matrix_lem_166, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, IsMatrixLinearLePred76, e] at core_arithmetic_eq_lem_23628
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine core_arithmetic_eq_lem_23628.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, IsMatrixLinearLePred76, val_fld_5106, ← pow_add] <;> exact h7 _ (by omega)

end Arithmetic2.Parshin.AbelianHeightsNs112.LinearRecurrenceNs34
