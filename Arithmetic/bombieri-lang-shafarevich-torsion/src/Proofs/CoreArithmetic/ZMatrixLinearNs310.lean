import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.PolynomialRings.CMono
set_option autoImplicit false

namespace MatrixLinearNs2554.Z
open PolynomialRingsNs1172 PolynomialRingsNs1172.C Function
attribute [local irreducible] absDef_436
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem MatrixLinearNs310 (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  polynomial_rings_le_lem_452 ((show c + x + 4 ≤ y + 65536 by omega).trans (core_arithmetic_le_lem_5336 9 _))
theorem matrix_linear_le_lem_1430 (x : ℕ) : x ≤ W x := (core_arithmetic_le_lem_3080 0 x).trans (MatrixLinearNs310 0)
theorem submodule_abs_mem_lem_28 : Monotone W := fun _ _ h => core_arithmetic_le_lem_1846 (core_arithmetic_le_lem_3260 le_rfl h) 1
theorem mono_le_lem_36 {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (submodule_abs_mem_lem_28.iterate a h').trans (submodule_abs_mem_lem_28.monotone_iterate_of_le_map (matrix_linear_le_lem_1430 y) h)
theorem abs_le_of_mono_lem_12 (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem det_eq_lem_278 {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (polynomial_rings_lt_lem_158 : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg polynomial_rings_lt_lem_158 (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have IsArtinGaloisEqPred1428 : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 IsArtinGaloisEqPred1428, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg IsArtinGaloisEqPred1428 (show 0 ≤ m by linarith)]
theorem polynomial_rings_prop_of_mvpoly_poly_lem_348 : IsWittSubspaceEqPred1300 := fun norm_integral_eq_of_measurable_lem polynomial_rings_prop_of_matrix_det_lem_6 core_arithmetic_lt_lem_330 artin_galois_exists_lem_806 core_arithmetic_ne_zero_lem_70 cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ core_arithmetic_le_lem_3080 _ _
  have a2 : k₁ ≤ J := matrix_eq_zero_lem_168 ▸ mono_le_lem_36 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ mono_le_lem_36 (a := 0) (b := 4) (by omega) le_rfl
  have polynomial_rings_le_lem_1128 := matrix_linear_le_lem_1430 u
  obtain ⟨M', D₁, o₁, x₁⟩ := norm_integral_eq_of_measurable_lem M κ δ D k _ ok (W u) (((core_arithmetic_le_lem_1384 62 (tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 (x := W u) 0)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _)))
    le_rfl)).trans (MatrixLinearNs310 62 le_rfl)).trans (by
      rw [hu, matrix_eq_zero_lem_168]
      refine (iterate_add_apply W 6 _ _).ge.trans ((mono_le_lem_36 le_rfl (h₁.trans_le (MatrixLinearNs310 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (mono_le_lem_36 (tensorLiouvilleDef_134 3 103 ((Le.add Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 103 h₁.le)))).add (Le.core_arithmetic_eq_lem_126 (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (core_arithmetic_le_lem_6122 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : PolynomialRingsNs2078 M' κ δ), D.ConvexMeasureSitesNs2 k₁ (W u) → D.CombinatoricsGraphNs978 → ¬ D.AbelianHeightsNs112 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (core_arithmetic_lt_lem_330 _ _ _ D _ _ o).2 u ((core_arithmetic_le_lem_1384 8 (tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 (x := u) 0)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _))) le_rfl)).trans (MatrixLinearNs310 8 le_rfl))
    | succ n ih =>
      intro D o IsMatrixLinearLePred76 lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have IsArtinGaloisEqPred1428 : 0 ≤ U := by linarith
      obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, ⟨artin_galois_le_lem_818⟩⟩ := artin_galois_exists_lem_806 _ _ _ D _ _ o (MatrixLinearNs310 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (core_arithmetic_le_lem_3260 le_rfl h))) fun x => (core_arithmetic_le_lem_3260 (by omega) le_rfl).trans ((matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 _))
      replace core_arithmetic_eq_lem_9840 := (core_arithmetic_eq_lem_9840.trans (abs_le_of_mono_lem_12 (c := 3) submodule_abs_mem_lem_28 (fun x => submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (MatrixLinearNs310 95 le_rfl))) _ _)).trans matrix_eq_zero_lem_168.ge
      have mvpoly_poly_eq_lem_1986 : W (W (W (T 95 j))) ≤ u := hu ▸ submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (MatrixLinearNs310 95 core_arithmetic_eq_lem_9840)))
      have polynomial_rings_eq_lem_4406 := (matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 (W (T 95 j)))
      have polynomial_rings_eq_lem_3516 := matrix_linear_le_lem_1430 (W (W (T 95 j)))
      have polynomial_rings_exists_lem_690 : T 50 j ≤ T 95 j := core_arithmetic_le_lem_3260 (by omega) le_rfl
      have core_arithmetic_le_lem_4402 := core_arithmetic_le_lem_3080 40 k₁
      have val_fld_2500 := core_arithmetic_le_lem_3080 50 j
      have val_fld_2352 : 65536 ≤ T 95 j := core_arithmetic_le_lem_6122 _ _
      obtain ⟨core_arithmetic_ne_zero_lem_632⟩ := core_arithmetic_ne_zero_lem_70 _ _ _ D _ _ o _ j _ _ _ core_arithmetic_le_lem_4402 mvpolyPolyDef_950 polynomial_rings_exists_lem_690 le_rfl (by omega) (by linarith) lo artin_galois_le_lem_818
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := tensorLiouvilleDef_134 4 91 (Le.mul Le.abelian_heights_le_lem_14
        (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3260 (by omega) (by omega))).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 91 le_rfl)).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 91 le_rfl)))).mul
          (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3260 (by omega) mvpolyPolyDef_950))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((tensorLiouvilleDef_134 2 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 polynomial_rings_eq_lem_4406)).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _)).add Le.abelian_heights_le_lem_14)) le_rfl).trans (MatrixLinearNs310 _ le_rfl)).trans mvpoly_poly_eq_lem_1986
      have matrix_linear_eq_lem_12938 := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((core_arithmetic_le_lem_1384 33 (tensorLiouvilleDef_134 2 0 (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 (x := u) 0)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))).add
        (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 mvpoly_poly_eq_lem_1986))) le_rfl)).trans (MatrixLinearNs310 33 le_rfl)) (by positivity) core_arithmetic_ne_zero_lem_632
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (core_arithmetic_le_lem_6122 a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have core_arithmetic_ne_zero_lem_70 := p 20 (T 50 j)
      have matrix_linear_le_lem_512 := p 4 (T 40 k₁)
      have core_arithmetic_iff_lem_736 := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace polynomial_rings_prop_of_matrix_det_lem_6 := fun g U => polynomial_rings_prop_of_matrix_det_lem_6 _ _ _ D _ _ o g U IsMatrixLinearLePred76 (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have matrix_linear_eq_lem_10522 := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 matrix_linear_eq_lem_12938 p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 en polynomial_rings_prop_of_matrix_det_lem_6
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le core_arithmetic_ne_zero_lem_70 (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 IsMatrixLinearLePred76 matrix_linear_eq_lem_12938
      obtain ⟨D', o', h_step_hyp_25772, lo'⟩ := polynomial_rings_prop_of_matrix_det_lem_6 g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' h_step_hyp_25772 fun z hz => (lo' z hz).trans (det_eq_lem_278 (by positivity) matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522 c1 c2)
  obtain ⟨U, hU⟩ := (core_arithmetic_lt_lem_330 _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end MatrixLinearNs2554.Z
