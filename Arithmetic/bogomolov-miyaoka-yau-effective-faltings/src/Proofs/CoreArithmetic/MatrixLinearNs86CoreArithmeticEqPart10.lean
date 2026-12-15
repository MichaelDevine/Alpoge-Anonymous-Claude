import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs3640

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem core_arithmetic_eq_lem_15176 (X : Frame k F) (f h : F) : mvpoly_poly_val_exists_lem X f h = f * X.D h := rfl

theorem coeff_eq_zero_lem_272 (P : Place k F) (z : F) {i : ℤ} {f : F} (h : i < P.nat_deg_exists_lem f) : P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem; rw [if_pos h]

theorem matrix_linear_eq_lem_9812 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem core_arithmetic_eq_lem_22794 (hC : LinearRecurrenceNs64) (P : Place k F) (n : ℤ) : P.suppSumProdDef 0 (n : F) := by
  have := P.artin_galois_eq_lem_1500 hC.val_fld_270 (n : k)
  rwa [map_intCast] at this

end CoreArithmeticNs3640

open CoreArithmeticNs3640 in
theorem core_arithmetic_eq_lem_10496 : IsMatrixLinearEqPred278 := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.val_eq_lem_308; have hA := hC.artinGaloisDef_482
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (Place k F) := fun f => if hf : f = 0 then ∅ else (hC.val_fld_6160 k F f hf).toFinset
    have IsConvexMeasureExistsPred82 : ∀ f P, P ∉ Z f → P.suppSumProdDef 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.nat_deg_exists_lem (a P.polynomial_rings_exists_lem_18)).toNat, fun P hP => ⟨P.matrix_linear_exists_lem_1188 hC.val_fld_3306, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.polynomial_rings_exists_lem_18 = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.nat_deg_exists_lem (a P.polynomial_rings_exists_lem_18)).toNat ≤ D.sup fun P => (1 - P.nat_deg_exists_lem (a P.polynomial_rings_exists_lem_18)).toNat :=
          Finset.le_sup (f := fun P : Place k F => (1 - P.nat_deg_exists_lem (a P.polynomial_rings_exists_lem_18)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := IsConvexMeasureExistsPred82 _ _ hx
      have h_eq_hyp_8480 := IsConvexMeasureExistsPred82 _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have core_arithmetic_eq_lem_1284 : P.suppSumProdDef 1 t := htd ▸ P.matrix_linear_prop_lem_254 hC.val_fld_4816 hx0
      have h_step_hyp_24056 : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have matrix_linear_exists_lem_1318 : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at h_step_hyp_24056; exact zero_ne_one h_step_hyp_24056
      have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
      obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058, matrix_linear_eq_lem_12148, matrix_linear_le_lem_1420⟩ := co k F X P P.polynomial_rings_exists_lem_18 hz
      obtain ⟨hDz, h_val_ne_zero_hyp_18⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
      have hm : P.nat_deg_exists_lem t = 1 := by
        have IsSumExistsPred28 : P.suppSumProdDef (P.nat_deg_exists_lem t - 1) (X.D t / X.D P.polynomial_rings_exists_lem_18) := by
          rw [combinatoricsGraphDef_290]; intro l hl; rw [polynomial_rings_prop_lem_1164, coeff_eq_zero_lem_272 P _ (show l + 1 < P.nat_deg_exists_lem t by omega), mul_zero]
        rw [h_step_hyp_24056, P.matrix_linear_iff_lem_570 (one_div_ne_zero hDz), one_div, P.artin_galois_eq_lem_9850 hM hDz] at IsSumExistsPred28
        have := (P.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).mp core_arithmetic_eq_lem_1284
        omega
      have hat : a t ∈ P.R := by
        rw [hC.val_fld_892 k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.matrix_linear_eq_lem_4472 hM hA h_eq_hyp_8480 (P.artin_galois_eq_lem_1500 hC.val_fld_270 _)
      have hpres := ((hC.val_fld_568 k F P t a d hm ha).1).mpr hat
      rw [← hC.val_fld_892 k F P]
      exact hpres _ ((hC.val_fld_892 k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058, matrix_linear_eq_lem_12148, matrix_linear_le_lem_1420⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  have core_arithmetic_le_lem_2090 := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.suppSumProdDef (1 - N) (a z) → ∀ i h, P.suppSumProdDef i h → P.suppSumProdDef (i - N) (a h) := by
    intro N hN i h hh
    rw [combinatoricsGraphDef_290]; intro l hl
    rw [(hC.val_fld_568 k F P z a d hz ha).2 h l, (combinatoricsGraphDef_290 i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(combinatoricsGraphDef_290 _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(combinatoricsGraphDef_290 i h).mp hh (l - j + 1) (by omega), mul_zero]
  have h_step_hyp_35606 : ∀ n h, sum_eq_lem_6 X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := core_arithmetic_le_lem_2090 n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : sum_eq_lem_6 X n a h = X.D z ^ n * (sum_eq_lem_6 X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have h_exp_le_hyp_40 : ∀ n : ℤ, P.suppSumProdDef (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.artin_galois_eq_zero_lem_668 hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have h_norm_lt_hyp_44 : P.suppSumProdDef (-N) (X.D (a z) / X.D z) := by
      rw [combinatoricsGraphDef_290]; intro l hl; rw [polynomial_rings_prop_lem_1164, (combinatoricsGraphDef_290 _ _).mp hN _ (by omega), mul_zero]
    have hg : P.suppSumProdDef (i + n * X.K P) (h / X.D z ^ n) := (matrix_linear_eq_lem_12148 n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.matrix_linear_le_lem_176 hM (h_exp_le_hyp_40 n) (shift N hN _ _ hg)
    have t2 := P.matrix_linear_le_lem_176 hM (P.matrix_linear_le_lem_176 hM (core_arithmetic_eq_lem_22794 hC P n) h_norm_lt_hyp_44) hh
    rw [h_step_hyp_35606]
    exact hA k F P _ _ _ (P.sum_mem_lem_1812 (by omega) t1) (P.sum_mem_lem_1812 (by omega) t2)
  · have hp := ((hC.val_fld_568 k F P z a d hz ha).1).mpr ((hC.val_fld_892 k F P _).mpr h0)
    exact (hC.val_fld_892 k F P _).mp (hp h ((hC.val_fld_892 k F P _).mpr hh))
  · have hp := ((hC.val_fld_568 k F P z a d hz ha).1).mpr ((hC.val_fld_892 k F P _).mpr h0)
    have h_norm_lt_hyp_44 : P.suppSumProdDef 0 (X.D (a z) / X.D z) := by
      rw [combinatoricsGraphDef_290]; intro l hl; rw [polynomial_rings_prop_lem_1164]
      by_cases h1 : l + 1 < 0
      · rw [(combinatoricsGraphDef_290 _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.suppSumProdDef 0 (h / X.D z ^ n) := (matrix_linear_eq_lem_12148 n 0 h).mp (by simpa using hh)
    have h_le_hyp_8424 : P.suppSumProdDef 0 (a (h / X.D z ^ n)) := (hC.val_fld_892 k F P _).mp (hp _ ((hC.val_fld_892 k F P _).mpr hg))
    have := (matrix_linear_eq_lem_12148 n 0 (sum_eq_lem_6 X n a h)).mpr (by
      rw [core_arithmetic_le_lem_2090 n z h hDz]
      exact hA k F P 0 _ _ h_le_hyp_8424 (by simpa using P.matrix_linear_le_lem_176 hM (P.matrix_linear_le_lem_176 hM (core_arithmetic_eq_lem_22794 hC P n) h_norm_lt_hyp_44) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨h_step_hyp_27910, hK'⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz'
    let a' : Derivation ℤ F F := a - mvpoly_poly_val_exists_lem X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, core_arithmetic_eq_lem_15176, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have h_eq_hyp_7546 : a' z = 0 := by simp only [a', Derivation.sub_apply, core_arithmetic_eq_lem_15176]; field_simp; ring
    have hp := ((hC.val_fld_568 k F P z a' d hz hl').1).mpr (by rw [h_eq_hyp_7546]; exact P.R.zero_mem)
    have h1 : P.suppSumProdDef 0 (a' z') := (hC.val_fld_892 k F P _).mp (hp _ ((hC.val_fld_892 k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.suppSumProdDef (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.artin_galois_eq_lem_9850 hM h_step_hyp_27910, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, core_arithmetic_eq_lem_15176]; field_simp
    rw [e]; simpa using P.matrix_linear_le_lem_176 hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.artin_galois_eq_zero_lem_4] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : sum_eq_lem_6 X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [core_arithmetic_le_lem_2090 n z _ hDz, mul_div_cancel_right₀ _ hw, matrix_linear_eq_lem_9812 a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold coeff_eq_lem_6
    rw [e1, c1, c2, c2, matrix_linear_eq_lem_12938, matrix_linear_eq_lem_12938, polynomial_rings_prop_lem_1164]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
