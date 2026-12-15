import Proofs.WittSubspace.FixedDegreeDefsCoreArithmeticDeg
import Proofs.WittSubspace.WittSubspaceNs360SignWittSubspaceLePart2
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2
import Proofs.MatrixLinear.FixedDegreeCardSumLe
import Proofs.AbelianHeights.CombinatoricsGraphNs438CombinatoricsGraphNs668
import Proofs.WittSubspace.FixedDegreeMonoLe116Part2
import Proofs.AbelianHeights.FixedDegreeDataLogHeightLePart2
import Proofs.WittSubspace.FixedDegreeLogHeightLePart5
import Proofs.WittSubspace.FixedDegreeLogHeightLePart4
import Proofs.WittSubspace.FixedDegreePointWittSubspaceMatrixPart2
import Proofs.AbelianHeights.FixedDegreeAbelianHeightsLePart2
import Proofs.WittSubspace.FixedDegreeDefsIndexPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.FixedDegree.WittSubspaceSignNs.WittSubspaceNs360
open AbcStatement (ht)

private theorem witt_subspace_le_of_inf_place_fin_place_lem_10 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι}
    {κ₁ : FinitePlace F → WittSubspaceNs8 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (inf_place_fld_8 v).e l → v (x l) ≤ 1) ∧ ((inf_place_fld_8 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact witt_subspace_le_lem_854 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem witt_subspace_le_of_inf_place_fin_place_lem {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι}
    {κ₁ : FinitePlace F → WittSubspaceNs8 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact witt_subspace_le_lem_854 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact witt_subspace_le_lem_854 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_finrank_eq_lem_28 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem witt_subspace_eq_lem_1566 : InfPlaceFinPlaceFinrankStruct := by
  intro F ι φ _ _ _ _ K D W x J u inf_place_fld_8 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := log_height_eq_of_inf_place_fin_place_lem (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using witt_subspace_le_of_inf_place_fin_place_lem_10 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using witt_subspace_le_of_inf_place_fin_place_lem hx hK w l₁)
  rw [key, log_height_finrank_eq_lem_28]
  exact le_of_eq (by ring)

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_24898 : WittSubspaceSignNs :=
  core_arithmetic_prop_lem_2288 det_ne_zero_lem_112 witt_subspace_eq_lem_234 matrix_linear_eq_lem_10180 core_arithmetic_eq_lem_11416 abelian_heights_le_lem_480
    (core_arithmetic_prop_lem_2818 core_arithmetic_eq_lem_1370 witt_subspace_le_lem_636 abelian_heights_eq_lem_340 det_exists_lem_40
        abelian_heights_eq_lem_1956 matrix_linear_ne_zero_lem_386
      core_arithmetic_eq_lem_2564 witt_subspace_eq_lem_1956 polynomial_rings_eq_lem_3760 witt_subspace_eq_lem_652 witt_subspace_eq_lem_896
      (fun _ => witt_subspace_eq_lem_616) (fun _ => witt_subspace_eq_lem_2682) abelian_heights_eq_lem_722 witt_subspace_eq_lem_2212 core_arithmetic_eq_lem_22154
          witt_subspace_eq_lem_1566)

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm Arithmetic2.One
open AbcStatement (ht)

namespace MatrixLinearNs1966

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => log_height_le_lem_88 (c i)]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem polynomial_rings_le_lem_1326 {σ : Type} {r : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.PolynomialRingsNs10 g) :
    𝓛.PolynomialRingsNs10 g' :=
  ⟨hL.1.trans h, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hL.2.1 i), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hL.2.2 i)⟩

theorem matrix_linear_prop_lem_1050 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (matrix_linear_exists_lem_1318 : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : IsMvpolyPolyExistsPred246 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using matrix_linear_exists_lem_1318⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem abelian_heights_le_lem_226 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : IsInfPlaceFinPlaceFinrankExistsPred4 x V G) (hfin : ∀ w, IsIdealNormIdealMatrixExistsPred w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with h_step_hyp_57466
  have h_exp_le_hyp_80 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have h_exp_le_hyp_112 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := h_exp_le_hyp_80.trans h_exp_le_hyp_112
  have h_exp_lt_hyp_6 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_prod_hyp_16 : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have h_step_hyp_57044 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [diff_det_eq_of_matrix_lem_6]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [diff_det_eq_of_matrix_lem_6, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos h_prod_hyp_16
          · exact h_step_hyp_57044 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have h_log_le_hyp_542 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have diff_on_diff_exists_lem_8 : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem matrix_linear_le_lem_1270 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ wittSubspaceDef_38 d ∧ d + 1 ≤ wittSubspaceDef_38 d := by
  have h1 : (d + 3) ^ 6 ≤ wittSubspaceDef_38 d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem matrix_linear_le_lem_588 (d L : ℕ) : wittSubspaceDef_38 d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have h_dvd_hyp_98 : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc wittSubspaceDef_38 d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem witt_subspace_le_lem_732 (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem matrix_linear_le_lem_2086 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : wittSubspaceDef_362 K k L s ≤
    wittSubspaceDef_362 K k L s' := by
  unfold wittSubspaceDef_362
  gcongr

theorem matrix_linear_le_lem_934 (K k L s : ℕ) : k * (K + 1) ≤ wittSubspaceDef_362 (K ^ 3) k L s := by
  unfold wittSubspaceDef_362
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem matrix_linear_le_lem_1742 {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sum_le_of_card_lem {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (val_fld_1558 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast val_fld_1558
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have val_fld_2864 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem matrix_linear_not_lem_12 {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have h_le_hyp_1738 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end MatrixLinearNs1966

open MatrixLinearNs1966 in
theorem abelian_heights_le_lem_782 : MatrixLinearNs1966 := by
  intro val_fld_5846 h_step_hyp_30558 h_step_hyp_44922 h_step_hyp_11562 val_fld_6544 h_le_hyp_9776 h_step_hyp_22306 h_mem_hyp_4116 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize h_step_hyp_42128 hs hL
      h_step_hyp_41356 M g h_eq_hyp_6070
  have hM : M = wittSubspaceDef_362 (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = artinGaloisDef_40 d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨val_fld_1558, hSd⟩ := matrix_linear_le_lem_1270 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((h_step_hyp_30558 d).2.2 (coreArithmeticDef_1626 d) (h_step_hyp_30558 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have h_step_hyp_26740 : 1 ≤ height_2 c := mvpoly_poly_le_lem_62 c
  by_cases hz : ∃ i, coeffDef_90 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact matrix_linear_prop_lem_1050 (coeffDef_90 k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have val_fld_1586 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_le_hyp_4810 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_44922 k d 𝓛 c (coeffDef_90 k d x₀) h_step_hyp_42128
  obtain ⟨N, ξ, hN, hξ, h_eq_hyp_1620⟩ := h_step_hyp_22306 d
  have h_le_hyp_13786 := matrix_linear_le_lem_588 d L
  generalize wittSubspaceDef_38 d = S at *
  rcases h_step_hyp_11562 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (coeffDef_90 k d x₀) v ξ le_rfl
    (polynomial_rings_le_lem_1326 (val_fld_1586.trans h_le_hyp_4810) hsize) h_step_hyp_42128 core_arithmetic_eq_lem_15176
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_le_hyp_13786.trans h_le_hyp_4810) (hξ i)) with hrel | h_mem_hyp_3662
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, h_step_hyp_10992, c', x, V, A, f, hr, hsr, -, hsize', hc', h_le_hyp_8720, -, hf, hP⟩ :=
    val_fld_6544 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (coeffDef_90 k d x₀) v ξ (by omega) h_le_hyp_13786
      (polynomial_rings_le_lem_1326 val_fld_1586 hsize) h_step_hyp_42128 core_arithmetic_eq_lem_15176 hξ hz
  have artin_galois_eq_lem_3870 : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_le_hyp_6800 : wittSubspaceDef_362 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ matrix_linear_le_lem_2086 _ _ _ artin_galois_eq_lem_3870
  have h_step_hyp_33912 : ((2 ^ 2 ^ wittSubspaceDef_362 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (height_2 c' + mvpolyPolyIdealDef_30 (2 ^ wittSubspaceDef_362 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ h_eq_hyp_6070
    have h1 := ((val_fld_5846 k).2 (2 ^ wittSubspaceDef_362 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have deriv_coeff_nat_deg_le_lem_6 : 2 ^ 2 ^ wittSubspaceDef_362 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_le_hyp_6800)
    have mvpoly_poly_supp_mem_lem_114 := ((val_fld_5846 k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h_le_hyp_6800)
    exact mul_le_mul (by exact_mod_cast deriv_coeff_nat_deg_le_lem_6) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have matrix_eq_zero_lem_168 : (M : ℝ) + 1 ≤ ht x₀ := by
    have h_eq_hyp_6136 := ((val_fld_5846 k).2 (2 ^ M)).1
    have h_le_hyp_3390 : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_3390
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (height_2 c + mvpolyPolyIdealDef_30 (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this h_eq_hyp_6070
    linarith
  have h_le_hyp_2748 : 𝓛.s + r ≤ 2 * S := by omega
  have h_le_hyp_12152 : 𝓛.s + r ≤ S ^ 3 := h_le_hyp_2748.trans (matrix_linear_le_lem_1742 (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sum_le_of_card_lem _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) val_fld_1558
        (by simpa using h_le_hyp_2748) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (h_le_hyp_9776 k F d x₀ hd).2 _ P hPb
  have core_arithmetic_eq_lem_1694 : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, h_step_hyp_59976, h_step_hyp_36702⟩ := h_mem_hyp_4116 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r h_step_hyp_10992 c' x V A
    (ht x₀) (by omega) core_arithmetic_eq_lem_1694 hs hr h_le_hyp_12152 (polynomial_rings_le_lem_1326 (witt_subspace_le_lem_732 d L) hsize') h_le_hyp_8720 h_step_hyp_33912 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, prop_fld_236⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, core_arithmetic_eq_lem_15176.1] at h1
    exact prop_fld_236 h1
  have h_step_hyp_41270 : IsMvpolyPolyFinPlaceExistsPred ξ (coeffDef_90 k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, h_step_hyp_46566⟩ := h_mem_hyp_3662 (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, h_step_hyp_46566⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have artin_galois_le_lem_3434 : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (coeffDef_90 k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have h_step_hyp_32668 := abelian_heights_le_lem_226 _ _ hX (h_eq_hyp_1620 k F x₀ 1 v₁ hd hx0 hx1 hli h_step_hyp_41270) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := h_step_hyp_59976 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, artin_galois_le_lem_3434 i] at h
    exact h) (fun w i => by
    have h := h_step_hyp_36702 w (f i)
    rw [(hf i).1, artin_galois_le_lem_3434 i] at h
    exact h)
  have h_abs_le_hyp_130 : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ matrix_linear_le_lem_934 S (2 * (n + 2)) _ d
  exact matrix_linear_not_lem_12 h_step_hyp_41356 h_step_hyp_32668 h_abs_le_hyp_130 matrix_eq_zero_lem_168

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_10758 : IsCoreArithmeticEqPred1258 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 d b
  have h := ((witt_subspace_eq_of_mvpoly_poly_lem_350 d).2.2 (coreArithmeticDef_1626 d) (witt_subspace_eq_of_mvpoly_poly_lem_350 d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_13922 : IsCoreArithmeticEqPred700 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 d b b' h
  exact ((witt_subspace_eq_of_mvpoly_poly_lem_350 d).1.1.iterate (9 ^ 3)) h

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

private theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem discr_finrank_log_le_lem_16 : DiscrFinrankLogStruct2 := by
  intro F _ _ n x₀ Y h_mem_hyp_2608 core_arithmetic_eq_lem_15176
  have hS : 0 ≤ logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (log_le_lem_490 x₀) (div_nonneg (discr_abs_le_lem_22 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold matrixLinearDef_792 discrFinrankLogDef_4
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end Arithmetic2.FixedDegree

end
