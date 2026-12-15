import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2
import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeightsEqPart2
import Proofs.WittSubspace.RelativeFormWittSubspaceLePart4

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Fintype (card)

private theorem witt_subspace_le_lem_236 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem polynomial_rings_le_lem_1534 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem core_arithmetic_le_lem_6780 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := witt_subspace_le_lem_236 hS.1 y
  have coreArithmeticDef_2274 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (witt_subspace_le_lem_236 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (polynomial_rings_le_lem_1534 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem polynomial_rings_le_lem_1680 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := core_arithmetic_le_lem_6780 hS y
  nlinarith

private theorem matrix_linear_le_lem_2 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have prop_fld_1940 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have matrix_linear_eq_lem_9940 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [matrix_linear_eq_lem_9940]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have matrix_linear_eq_lem_662 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [matrix_linear_eq_lem_662, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem witt_subspace_le_lem_258 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (matrix_linear_le_lem_2 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_6780 hS y)))

private theorem polynomial_rings_eq_zero_lem_354 (F : Type) [Field F] [NumberField F] : logNorm (0 : 𝓞 F) = 0 := by
  simp [logNorm, Arithmetic2.artinGaloisDef]

theorem polynomial_rings_eq_lem_180 : IsWittSubspaceEqPred780 := by
  intro h_eq_hyp_9320 a G G' hS h_eq_hyp_5490 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_step_hyp_61354
  set b := y + k with h_step_hyp_47810
  set c := 4 * k with h_step_hyp_13634
  have hc : 0 < c := by omega
  have abs_eq_lem_1206 : k ≤ b := by omega
  have h_le_hyp_14978 : k ≤ c * b := abs_eq_lem_1206.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_hyp_17542 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := witt_subspace_le_lem_258 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with h_step_hyp_17932
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M polynomial_rings_eq_lem_5442 hz hr hg hM h_matrix_hyp_10
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_step_hyp_28838⟩ := h_eq_hyp_9320 F
  have val_fld_5668 : 1 ≤ mvpolyPolyIdealDef_30 (G y) F := (h_step_hyp_28838 (G y)).1
  have hmono : mvpolyPolyIdealDef_30 (G y) F ≤ mvpolyPolyIdealDef_30 (G' y) F := (h_step_hyp_28838 (G y)).2.2 _ (polynomial_rings_le_lem_1680 hS y)
  have h_le_hyp_7098 := scale _ polynomial_rings_eq_lem_5442
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_step_hyp_13634]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_hyp_4674 : J ≤ c * J := by nlinarith
  have h_le_hyp_774 : (k : ℝ) ≤ b := by exact_mod_cast abs_eq_lem_1206
  have h_le_hyp_3118 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_finrank_le_hyp_52 : ((c * b + 2 : ℕ) : ℝ) ^ G y * mvpolyPolyIdealDef_30 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_step_hyp_17932]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_eq_hyp_5490 F ι κ n s y (c * b) (c * J) le_rfl h_step_hyp_17542 hn (by exact_mod_cast h_finrank_le_hyp_52)
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, h_step_hyp_34084⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_hyp_14978, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHeightFinrankDef_2 ((r i).coeff a) := Arithmetic2.WittSubspaceNs70.log_height_ne_zero_lem_4 _
      have h2 : (Q : ℝ) * logHeightFinrankDef_2 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_le_hyp_4674)
    (fun j hj => by
      obtain ⟨hg1, h_le_hyp_8336, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_hyp_14978, fun h0 => ?_, div_nonneg h_le_hyp_8336 hcpos.le, ?_⟩
      · rw [h0, polynomial_rings_eq_zero_lem_354, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm (z (u j)) / (c * J)) =
            (g j * (logNorm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_le_hyp_3118]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_le_hyp_774 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_le_hyp_3118]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_le_hyp_4674 h_lt_hyp_1466.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_not_hyp_164, lt_of_le_of_lt h_le_hyp_14978 hkp, fun P hP =>
    h_step_hyp_34084 P (Arithmetic2.WittSubspaceWeightNs10.Core.matrix_linear_le_of_prime_lem_30 p _ n h_le_hyp_14978 hcpos _ _ γ _ s hP)⟩

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
  Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Fintype (card)

namespace PolynomialRingsNs1112

theorem polynomial_rings_le_lem_1446 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem polynomial_rings_le_lem_406 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := polynomial_rings_le_lem_1446 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem polynomial_rings_le_lem_918 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end PolynomialRingsNs1112

open PolynomialRingsNs1112 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceNs168 in
theorem polynomial_rings_eq_lem_1400 : PolynomialRingsNs1112 := by
  intro hL a G G' core_arithmetic_exists_lem_630 witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := core_arithmetic_exists_lem_630.1
  have hmono := hG.1
  have IsPolyCoeffNatDegLePred6 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_finrank_le_hyp_42 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_hyp_14332⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := h_step_hyp_14332 k κ A
  set subsetLogPrice : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ subsetLogPrice := by omega
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') A A κ E subsetLogPrice Q r hσ hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) (by omega)) hr
  have h1 := polynomial_rings_le_lem_406 hG g
  have h2 := polynomial_rings_le_lem_406 hG (G g)
  have h3 := polynomial_rings_le_lem_406 hG (G (G g))
  have h4 := polynomial_rings_le_lem_406 hG (G (G (G g)))
  have h5 := polynomial_rings_le_lem_406 hG (G (G (G (G g))))
  have core_arithmetic_eq_lem_23628 := polynomial_rings_le_lem_406 hG (G (G (G (G (G g)))))
  have h7 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G g))))))
  have h_dvd_hyp_98 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G (G g)))))))
  have h_eq_hyp_32 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G (G (G g))))))))
  have polynomial_rings_eq_lem_2624 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have val_fld_2980 : A ≤ G (G (G g)) := (polynomial_rings_le_lem_918 (by omega) polynomial_rings_eq_lem_2624).trans (polynomial_rings_le_lem_1446 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_le_hyp_2660 : E + k' ≤ G (G (G (G (G g)))) := h_exp_eq_hyp_8.trans (hmono hsum)
  have h_le_hyp_3882 : subsetLogPrice ≤ G (G (G (G (G (G g))))) := by omega
  have val_fld_4214 : G subsetLogPrice ≤ G' g := by
    refine (hmono h_le_hyp_3882).trans (le_trans ?_ (core_arithmetic_exists_lem_630.2 g))
    have core_arithmetic_eq_lem_2660 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [core_arithmetic_eq_lem_2660]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G subsetLogPrice := by positivity
  have h_lt_hyp_894 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) val_fld_4214) h_lt_hyp_894.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm sumDef_588
  have matrix_eq_zero_lem_168 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.IsLogPrimeEqPred)) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (WittSubspaceNs70.log_height_ne_zero_lem_4 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs270.polynomial_rings_prop_of_mvpoly_poly_lem_778 hL hP (le_max_left _ _) val_fld_4214 matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_not_hyp_164 h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (IsPolyCoeffNatDegLePred6 _ _)
          (fun l => h_finrank_le_hyp_42 l _ _) h_le_hyp_9414 hτ
      (sumDef_588 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164)) (le_max_right _ _)

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize AbelianHeightsStateNs CoreArithmeticNs596 WittSubspaceNs64 WittSubspaceStruct6 CoreArithmeticNs3336)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2 (IsWittSubspaceLePred62 witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_prop_lem_346 witt_subspace_le_of_mvpoly_poly_lem_22)
open Fintype (card)

private theorem polynomial_rings_le_lem_1822 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem polynomial_rings_le_lem_1268 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem polynomial_rings_le_lem_572 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem polynomial_rings_le_lem_610 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_le_hyp_10960 : 1 ≤ P ^ E * ρ') (h_le_hyp_2484 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_ne_zero_hyp_1314 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have h_step_hyp_50318 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_572 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have val_fld_2864 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ val_fld_2864, mul_min_of_nonneg _ _ val_fld_2864, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right h_step_hyp_50318 h_lt_hyp_2194.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_le_hyp_10960 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right h_step_hyp_50318 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_ne_zero_hyp_1314 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_le_hyp_2484 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem nat_deg_eq_lem_196 : IsWittSubspaceEqPred126 := by
  intro levels conclusion scale denominator a G G' hS computable_eq_lem_998 merge mvpolyPolyDef_368 input h_step_hyp_53488 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_norm_le_hyp_6 h_step_hyp_44322 h_step_hyp_44314 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have prop_fld_1244 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := polynomial_rings_le_lem_1822 (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_step_hyp_6708, h_step_hyp_32674, h_step_hyp_42096, hpres⟩ :=
    mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (witt_subspace_prop_lem_346 hcover (by omega))
  obtain ⟨h_step_hyp_1028, h_exists_hyp_126⟩ : ∃ h_step_hyp_1028 : ℕ, h_step_hyp_1028 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = IsWittSubspaceLePred62 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, h_dvd_hyp_186, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_step_hyp_1028 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨polynomialRingsDef_390, h_le_hyp_15442⟩ : ∃ polynomialRingsDef_390 : ℕ, polynomialRingsDef_390 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_step_hyp_24042 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ h_dvd_hyp_186)
  rw [← h_exists_hyp_126, ← hk', ← h_le_hyp_15442] at h_step_hyp_24042
  have h_step_hyp_21298 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h_dvd_hyp_98 := polynomial_rings_le_lem_1268 (g + a)
  obtain ⟨ρ', h_eq_hyp_8320, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ)
    den num WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n k' e polynomialRingsDef_390 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have h_le_hyp_6354 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact polynomial_rings_le_lem_610 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_eq_hyp_8320 hδ h_step_hyp_24042
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G polynomialRingsDef_390 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_ne_zero_hyp_1938 : (0 : ℝ) < card γ + 3 := by positivity
  have h_lt_hyp_1470 : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_lt_hyp_894 : 0 < ρ := by rw [hρ]; positivity
  have h_le_hyp_10326 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have h_le_hyp_6920 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_ne_zero_hyp_1938).mp h1
    linarith
  have h_le_hyp_186 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ h_lt_hyp_1470).mp h1
    linarith
  have h_step_hyp_53510 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_le_hyp_6670 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 prop_fld_1244.le]
  refine ⟨ρ, h_le_hyp_6354, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_step_hyp_1028) (G polynomialRingsDef_390) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_step_hyp_44314 ?_ hN h_step_hyp_3164 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) h_step_hyp_53510 (by omega) h_le_hyp_6670 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_6920 h_le_hyp_186⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_step_hyp_1028 den cof num hn hW hpres (by omega)
      (witt_subspace_prop_lem_346 hcover (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_32674 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ matrix_eq_zero_lem_168 hc ht' val_fld_2606
    have hcov := witt_subspace_prop_lem_346 hcover (show g ≤ g + a by omega)
    have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left h_lt_hyp_1466 (by linarith)
    have h_abs_le_hyp_124 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this h_lt_hyp_1466
    rw [hH]
    exact ⟨fun f i => witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcov.2.2.1 f i) hcov.1 hcard matrix_eq_zero_lem_168 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_abs_le_hyp_124) (val_fld_2606.trans h_abs_le_hyp_124),
      fun f => witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcov.2.2.2 f) hcov.1 hcard matrix_eq_zero_lem_168 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_abs_le_hyp_124) (val_fld_2606.trans h_abs_le_hyp_124)⟩

end Arithmetic2.RelativeForm

end
