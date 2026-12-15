module
public import Proofs.PolynomialRings.LogCotangentLtMvpolyPoly
public import Proofs.PolynomialRings.PolynomialRingsNs1814Le192

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1814
variable {S : MatrixLinearNs708} {O : ValuationSubring S.E}

theorem polynomial_rings_eq_lem_6208 {p : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.ConvexMeasureNs74 x)
    (hy : p.ConvexMeasureNs74 y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem polynomial_rings_mem_of_val_lem {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def polynomialRingsDef_762 (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem polynomial_rings_eq_lem_1350 {p q : S.G.CoreArithmeticNs62 S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.ConvexMeasureNs74 a) (hq : q.ConvexMeasureNs74 w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).ConvexMeasureNs74 (polynomialRingsDef_762 j o a w) ∧ polynomialRingsDef_762 j o a w o = 1 := by
  refine ⟨?_, by simp [polynomialRingsDef_762, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : polynomialRingsDef_762 j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [polynomialRingsDef_762, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem polynomial_rings_mem_of_val_lem_22 (hO : S.ArtinGaloisNs3078 O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (h_step_hyp_19990 : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (polynomialRingsDef_762 j o x y l, polynomialRingsDef_762 j o x y₀ l, polynomialRingsDef_762 j o x₀ y l, polynomialRingsDef_762 j o x₀ y₀ l) ∈
      polynomialRingsDef_532 O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := polynomial_rings_mem_of_mvpoly_poly_lem_270 (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx h_step_hyp_19990
  refine ⟨fun l => ?_, val_eq_lem_394 hγ hγ' hB hc⟩
  have hA := polynomial_rings_mem_of_mvpoly_poly_lem_270 (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx h_step_hyp_19990
  convert Subring.mul_mem _ hA (polynomial_rings_mem_of_val_lem_18 hγ hγ' hB hc) using 1
  simp [polynomialRingsDef_762, div_eq_mul_inv]

theorem val_exists_lem_24 (hO : S.ArtinGaloisNs3078 O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.IsAbelianHeightsEqZeroPred8 o e)
    (h0 : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (h_mem_hyp_2528 : ∀ l, e l ∈ O) {p q : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.ConvexMeasureNs74 x) (hq : q.ConvexMeasureNs74 y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (h_step_hyp_28484 : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).ConvexMeasureNs74 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.CoreArithmeticNs148 O e := ⟨h_mem_hyp_2528, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have h_step_hyp_49946 := PolynomialRingsNs924.polynomial_rings_eq_lem_7002 h0 h0 hj
    rw [sub_zero] at h_step_hyp_49946
    obtain ⟨u, -, h_step_hyp_13926⟩ := h0.artin_galois_ne_zero_lem_280 h_step_hyp_49946
    have matrix_linear_eq_lem_10524 : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun h_step_hyp_13926 o
    obtain ⟨h_mem_hyp_3294, o₁, -, ho₁⟩ := hj
    have h_val_hyp_194 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun h_step_hyp_13926 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_mem_hyp_3294 o)) ?_
    rw [matrix_linear_eq_lem_10524]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, h_val_hyp_194]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h_mem_hyp_2528 o₁))
  have h_eq_hyp_5250 := polynomial_rings_mem_of_val_lem h_mem_hyp_2528 hγ hxe
  have h_mem_hyp_2612 := polynomial_rings_mem_of_val_lem h_mem_hyp_2528 hγ' h_step_hyp_28484
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have h_step_hyp_50854 : polynomialRingsDef_762 j o e e = e := by
    obtain ⟨h, h1⟩ := polynomial_rings_eq_lem_1350 h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact polynomial_rings_eq_lem_6208 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := polynomial_rings_mem_of_val_lem_22 hO hγ hγ' h_mem_hyp_2528 h_mem_hyp_2528 h_mem_hyp_2612 h_mem_hyp_2528 hee h_step_hyp_28484 hc
  obtain ⟨hn, hno⟩ := polynomial_rings_eq_lem_1350 (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := polynomialRingsDef_762 j o e y
  have h_val_hyp_34 : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [h_step_hyp_50854] at h
  have h_mem_hyp_1988 := polynomial_rings_mem_of_val_lem h_mem_hyp_2528 hγ' h_val_hyp_34
  obtain ⟨hQ, hd, hd', h_eq_hyp_8226⟩ := polynomial_rings_mem_of_val_lem_22 hO hγ hγ' h_eq_hyp_5250 h_mem_hyp_2528 h_mem_hyp_1988 h_mem_hyp_2528 hxe h_val_hyp_34 hc
  obtain ⟨hz, h_coeff_ne_hyp⟩ := polynomial_rings_eq_lem_1350 (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', h_step_hyp_49888⟩ := polynomial_rings_eq_lem_1350 (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨h_step_hyp_26576, h_step_hyp_48520⟩ := polynomial_rings_eq_lem_1350 (j := j) (o := o) h0 hn (fun h => by simp [h] at h_eq_hyp_8226)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at h_step_hyp_26576
  have h_step_hyp_58176 : polynomialRingsDef_762 j o x e = x := polynomial_rings_eq_lem_6208 hx' hp h_step_hyp_49888 hxo
  have h_step_hyp_52950 : polynomialRingsDef_762 j o e y' = y := polynomial_rings_eq_lem_6208 h_step_hyp_26576 hq h_step_hyp_48520 hyo
  refine ⟨_, hz, h_coeff_ne_hyp, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [h_step_hyp_58176, h_step_hyp_52950, h_step_hyp_50854] at h

theorem polynomial_rings_eq_zero_of_val_lem_2 (hO : S.ArtinGaloisNs3078 O) {u : S.G.CoreArithmeticNs62 S.E} {m : ℕ} (hu : S.CoreArithmeticNs22 O u 0)
    (hm : O.valuation (m : S.E) = 1) (h_eq_hyp_9392 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨h_mem_hyp_2612, o, ho, hyo⟩ := PolynomialRingsNs924.polynomial_rings_prop_of_val_lem_24 hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have h_ne_zero_hyp_1476 : x o ≠ 0 := fun h => by simp [h] at hxo
  have h_ne_zero_hyp_262 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with h_step_hyp_55846
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with h_step_hyp_6346
  have h0 : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e := hy.smul (inv_ne_zero h_ne_zero_hyp_262)
  have hu : u.ConvexMeasureNs74 x' := hx.smul (inv_ne_zero h_ne_zero_hyp_1476)
  have h_ne_hyp_284 : e o = 1 := by simp [h_step_hyp_55846, h_ne_zero_hyp_262]
  have h_step_hyp_49888 : x' o = 1 := by simp [h_step_hyp_6346, h_ne_zero_hyp_1476]
  have he : S.ω.IsAbelianHeightsEqZeroPred8 o e := ⟨ho, h_ne_hyp_284, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous h0⟩
  have h_mem_hyp_2528 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [h_step_hyp_55846, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (h_mem_hyp_2612 l)
  have h_eq_hyp_3334 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [h_step_hyp_6346, h_step_hyp_55846, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h_mem_hyp_2612 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with h_step_hyp_11090
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => h_eq_hyp_3334 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have h_le_hyp_1282 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).ConvexMeasureNs74 z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, h_ne_hyp_284, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, h_coeff_ne_hyp, h_step_hyp_40174, matrix_linear_eq_lem_8390⟩ := ih
      obtain ⟨z', hz', h_step_hyp_1782, h_eq_hyp_9328⟩ := val_exists_lem_24 hO he h0 h_mem_hyp_2528 hz hu h_coeff_ne_hyp h_step_hyp_49888 hγ hγ h_step_hyp_40174 hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (h_eq_hyp_9328 l) (matrix_linear_eq_lem_8390 l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', h_step_hyp_1782, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans h_le_hyp_1282) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, h_coeff_ne_hyp, -, h_norm_sum_le_hyp_2⟩ := step m
  rw [h_eq_hyp_9392] at hz
  have h_step_hyp_40174 : z = e := polynomial_rings_eq_lem_6208 hz h0 h_coeff_ne_hyp h_ne_hyp_284
  have h_step_hyp_47216 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := h_norm_sum_le_hyp_2 l
    rwa [h_step_hyp_40174, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have h_le_hyp_8336 : γ = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => h_step_hyp_47216 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_assoc, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have h_step_hyp_33518 : x' = e := funext fun l => by
    have h := hle l
    rw [h_le_hyp_8336] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [h_step_hyp_33518] at hu
  exact hu.ext h0

end PolynomialRingsNs1814

open PolynomialRingsNs1814 in
theorem polynomial_rings_eq_lem_7156 : PolynomialRingsNs1814 := fun _ _ hO =>
  ⟨fun _ _ he h0 h_mem_hyp_2528 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe h_step_hyp_28484 => val_exists_lem_24 hO he h0 h_mem_hyp_2528 hp hq hxo hyo hγ hγ' hxe h_step_hyp_28484,
    fun _ _ hu hm h_eq_hyp_9392 => polynomial_rings_eq_zero_of_val_lem_2 hO hu hm h_eq_hyp_9392⟩

end Corollaries.LogCotangent
