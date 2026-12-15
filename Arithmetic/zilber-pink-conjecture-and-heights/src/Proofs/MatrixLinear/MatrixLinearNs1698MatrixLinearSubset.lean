import Proofs.MatrixLinear.MatrixLinearNs1698DerivNormIntegral
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem matrix_linear_subset_lem_40 (val_fld_3294 : IsMatrixLinearIffPred28) {𝔫 𝔪 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (a : OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T) (b : OptimalSubvarieties.ArtinGaloisNs1668 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T) : OptimalSubvarieties.submoduleAbsDef (𝔫 ⊔ 𝔪) T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (val_fld_3294 g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((val_fld_3294 g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem matrix_linear_mem_lem_46 {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : AbelianHeightsNs14 g ℂ} (y : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞)
    (z : Z ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔟) : Y * Z - Z * Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔟 :=
  matrix_linear_mem_of_submodule_matrix_lem_30 (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem matrix_linear_iff_of_inj_lem {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔠 ↔ up f x ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨matrixLinearDef_438 (fun x => up f x ∈ 𝔩) (by rw [tensor_liouville_eq_lem_944]; exact zero_mem _) (fun x y a b => by rw [matrix_linear_lt_lem_356]; exact add_mem a b)
      (fun c x a => by rw [matrix_lt_lem_112]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [matrix_eq_lem_1712, ← matrix_eq_lem_1118 hf, ← matrix_eq_lem_1118 hf]; exact matrix_linear_mem_of_submodule_lem_232 a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [mvpoly_poly_iff_lem_178, hc, inj_iff_lem_12]⟩
theorem matrix_linear_eq_zero_lem_620 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : IsInjEqZeroPred f 𝔫) {n : AbelianHeightsNs14 (g + r) ℂ} (h : n ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [matrix_eq_lem_200] at b
    rw [inj_eq_of_matrix_lem] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem matrix_linear_eq_zero_lem_1276 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : AbelianHeightsNs14 g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (convexMeasureDef_4 R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, abs_eq_zero_lem_196 d]
  have b : up f A * convexMeasureDef_4 R h = 0 := by simp [up, Matrix.mul_assoc, abs_eq_zero_lem_196 fun x y => (d y x).symm]
  rw [matrix_eq_lem_200] at a
  rw [inj_eq_of_matrix_lem] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem core_arithmetic_eq_of_matrix_lem_232 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : AbelianHeightsNs14 g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (convexMeasureDef_4 R f)ᵀ * (X * convexMeasureDef_4 R h) = 0 := by rw [inj_eq_of_matrix_lem, matrix_eq_lem_200]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (convexMeasureDef_4 R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem schemes_curves_eq_lem_32 (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : IsInjEqZeroPred (Fin.castAdd g₁) 𝔫) {W : ArtinGaloisNs1088 ((g₀ + g₁) + r)}
    (coreArithmeticDef_1512 : W ∈ absDef_574 (g₀ + g₁) r) {A : AbelianHeightsNs14 (g₀ + r) ℂ} (n : matrixLinearDef_1292 W - up (ih r (Fin.castAdd g₁)) A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫) :
    artinGaloisDef_132 (tau_2 W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * artinGaloisDef_132 (tau_2 W) := by
  obtain ⟨v, S, -, e, -⟩ := matrix_linear_exists_lem_1000 E coreArithmeticDef_1512
  have pu : ∀ x y, matrixLinearDef_1292 W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      artinGaloisDef_132 (tau_2 W) x y := fun x y => congrFun (congrFun
    ((congrArg artin_galois_mem_lem_1100 e).trans ((E.artin_galois_le_lem_818.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := matrix_linear_eq_zero_lem_1276 (matrix_linear_ne_lem_64 (r := r) fun (x : Fin g₁) (y : Fin g₀) => (zmod_ne_lem_10 y x).symm) A
  have z : ∀ x y, artinGaloisDef_132 (tau_2 W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      artinGaloisDef_132 (tau_2 W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := matrix_linear_eq_zero_lem_620 nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have core_arithmetic_le_lem_1694 := core_arithmetic_eq_of_matrix_lem_232 fun x y => (z x y).1
  have y2 := core_arithmetic_eq_of_matrix_lem_232 fun x y => (z y x).2
  have o := eq_sub_of_add_eq (core_arithmetic_eq_lem_9026 (R := ℝ) g₀ g₁)
  rw [o] at core_arithmetic_le_lem_1694 y2
  linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_1694 - y2

theorem matrix_linear_eq_lem_5356 : IsMatrixLinearEqPred312 := by
  intro E val_fld_3294 val_fld_146 _ hD g₀ g₁ r T₀ h_step_hyp_18052 T₁ T₁' N Y 𝔨 B h_step_hyp_25170 B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := inj_lt_lem_26 (r := r) hf
  have val_fld_5106 := E.artin_galois_le_lem_818.2.2.2.2.1
  have IsMatrixLinearLePred76 := ((val_fld_146 g₀ r g₀ r).1 h_step_hyp_18052 T₀).1.1 ad.1
  have nil := matrix_linear_prop_of_inj_lem_20 E t.1 hh zmod_ne_lem_10
  have base : ∀ X₀ ∈ absDef_574 g₀ r, ∀ X₁ ∈ absDef_574 g₁ r, matrixLinearDef_1292 (core_arithmetic_eq_lem_10620 X₀ X₁) - up (ih r (Fin.castAdd g₁)) (matrixLinearDef_1292 X₀) =
      up (ih r (Fin.natAdd g₀)) (matrixLinearDef_1292 X₁ - I • OptimalSubvarieties.toC (IsConvexMeasureLtPred g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, matrix_eq_lem_1712, matrix_lt_lem_112, ← matrix_linear_eq_lem_6954, IsConvexMeasureLtPred, IsConvexMeasureLtPred, core_arithmetic_eq_lem_22468, tensor_liouville_eq_lem_944, Matrix.mul_zero]
    abel
  have sum_le_lem_288 := (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_26 hh)).2 ⟨_, matrix_linear_mem_lem_2434 E t.1 a, base _ IsMatrixLinearLePred76.2 _ a.1⟩
  have na' := (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_26 hh)).2 ⟨_, matrix_linear_mem_lem_2434 E t'.1 a', base _ IsMatrixLinearLePred76.1 _ a'.1⟩
  have matrix_eq_lem_2602 := ((hD g₀ g₁ r).1 _ IsMatrixLinearLePred76.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ IsMatrixLinearLePred76.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : ArtinGaloisNs1088 (G + r)}, X ∈ absDef_574 G r → X' ∈ absDef_574 G r →
      zmodDef_96 X X' ∈ absDef_574 _ _ ∧ matrixLinearDef_1292 (zmodDef_96 X X') = matrixLinearDef_806 (matrixLinearDef_1292 X) (matrixLinearDef_1292 X') := fun x y =>
    ⟨((val_fld_146 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((val_fld_146 _ r _ r).1 _ _).2.2 (((val_fld_146 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, matrix_linear_prop_of_prime_lem_26⟩ := matrix_linear_eq_zero_of_diff_lem hf nil (matrix_linear_prop_of_inj_lem_20 E t'.1 hh zmod_ne_lem_10) ad.2.1 (convex_measure_eventually_lem_94 sz (Nat.le_add_left N₀ N))
    (matrix_linear_eq_of_matrix_lem_1150 (submodule_eq_lem_298 (inj_lt_lem_26 hh) (submodule_eq_lem_36 E t)) (Nat.le_add_right N N₀))
    (matrix_linear_eq_of_matrix_lem_1150 (submodule_eq_lem_298 (inj_lt_lem_26 hh) (submodule_eq_lem_36 E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' matrix_eq_lem_2602).1, par, (gb ma' matrix_eq_lem_2602).2 ▸ (matrix_linear_prop_of_prime_lem_26 _ _).2
    ⟨_, _, (gb IsMatrixLinearLePred76.1 IsMatrixLinearLePred76.2).2 ▸ ad.2.2, na', sum_le_lem_288⟩⟩, z, fun U ⟨mU, hU⟩ W coreArithmeticDef_1512 core_arithmetic_le_lem_4580 => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (matrix_linear_prop_of_prime_lem_26 _ _).1 ((gb mU coreArithmeticDef_1512).2 ▸ core_arithmetic_le_lem_4580.2.2)
  have IsMatrixSumEqPred2 := artin_galois_eq_lem_4930 hu t.1.2.1
  have h_step_hyp_62058 : subsetEqualIndicator g₀ L ≤ subsetEqualIndicator g₀ (𝔲 ⊔ L) := fun _ x =>
    ((core_arithmetic_iff_lem_988 E).1 x).elim fun S s => (core_arithmetic_iff_lem_988 E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, h_eq_hyp_5300⟩ : ∃ X' ∈ absDef_574 g₀ r, matrixLinearDef_1292 X' = A' ∧ matrixLinearDef_1292 X' - matrixLinearDef_1292 h_step_hyp_18052 ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (matrix_linear_iff_lem_1254 E).1 hU
    have x : A' - matrixLinearDef_1292 h_step_hyp_18052 ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((matrix_linear_iff_lem_1254 E (g := g₀)).2 ⟨S, submodule_ne_of_matrix_lem le_sup_left s, rfl⟩)
        (linear_recurrence_iff_lem_90 h_step_hyp_62058 (matrix_linear_mem_of_inj_lem_2 E t'.1 hh zmod_ne_lem_10 (sub_mem na' n')))
      have e' := congrArg (deriv_norm_integral_le_lem_2 (ih r (Fin.castAdd g₁))) e
      rw [matrix_linear_eq_lem_10294, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, matrix_linear_eq_of_inj_lem_14 hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (matrix_linear_iff_lem_1254 E).1 x
    obtain ⟨X', y, w⟩ := artin_galois_eq_of_prime_lem_122 E IsMatrixLinearLePred76.1 (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 s')
    have : matrixLinearDef_1292 X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, mvpolyPolyProdDef_8, rfl⟩ : ∃ X ∈ absDef_574 g₀ r, matrixLinearDef_1292 X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W coreArithmeticDef_1512 (schemes_curves_eq_lem_32 E nil coreArithmeticDef_1512 n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := matrix_linear_exists_lem_1000 E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (matrix_linear_iff_lem_1254 E).1 (matrix_linear_mem_of_inj_lem_2 E t.1 hh zmod_ne_lem_10 n)
    obtain ⟨X, x, w⟩ := artin_galois_eq_of_prime_lem_122 E x₀ (s₁.sub (submodule_abs_eq_lem_4 t.1.2.1 s₂))
    have matrix_linear_eq_lem_9940 := congrArg (deriv_norm_integral_le_lem_2 (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, matrix_linear_eq_lem_764 zmod_ne_lem_10] at matrix_linear_eq_lem_9940
    rw [map_sub, matrix_linear_eq_of_inj_lem_14 hi] at e₂ matrix_linear_eq_lem_9940
    refine ⟨X, x, w.trans ?_⟩
    have := polynomial_rings_mem_lem_640 (0 : ℂ) 0 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g₀ r ℂ) 0 S₁ S₂ E.artin_galois_le_lem_818.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← matrix_linear_eq_lem_9940]
    abel
  have h_eq_hyp_9278 := (fib X' ⟨mX', h_eq_hyp_5300⟩ X mvpolyPolyProdDef_8 ⟨(gb mX' mvpolyPolyProdDef_8).1, ad.2.1, (gb mX' mvpolyPolyProdDef_8).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, core_arithmetic_ne_zero_lem_70⟩ := (val_fld_5106 g₀ r).2.2 T₀ IsMatrixLinearLePred76.2
  obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, core_arithmetic_exists_lem_1208⟩ := (val_fld_5106 _ r).2.2 _ matrix_eq_lem_2602
  have suppCoeffSumDef_2 : ∀ x ∈ matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), IsTensorLiouvilleExistsPred10 x := fun x y => MatrixLinearNs1842.G.polynomial_rings_ne_zero_lem_164.2 ⟨0, (nil x y).1⟩
  have matrix_linear_prop_lem_2132 : OptimalSubvarieties.ArtinGaloisNs1668 (matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (core_arithmetic_eq_lem_10620 T₀ T₁) := ⟨matrix_eq_lem_2602, suppCoeffSumDef_2, fun x y => by
    have := add_mem (matrix_linear_mem_lem_46 (matrix_linear_exists_lem_826 hf nil p1.2.1) ((matrix_linear_iff_of_inj_lem_8 hi).2 ⟨_, p1.2.2, rfl⟩) (submodule_le_lem_112 y))
      (matrix_linear_mem_lem_46 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) sum_le_lem_288 (submodule_le_lem_112 y))
    convert this using 1
    noncomm_ring⟩
  have norm_sum_le_lem_4 : ∀ S : MatrixLinearNs1734 r ℚ, up (ih r (Fin.castAdd g₁)) (linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g₀ r ℚ) S) = linearRecurrenceDef 0 0 0 S := fun S => by
    rw [core_arithmetic_eq_lem_22468, tensor_liouville_eq_lem_944, Matrix.mul_zero]
  refine matrix_linear_subset_lem_40 val_fld_3294 matrix_linear_prop_lem_2132 (core_arithmetic_exists_lem_182 _ (core_arithmetic_exists_lem_1208 𝔲 hu).1).1 (sup_le ((matrix_linear_ne_zero_lem_334 _ suppCoeffSumDef_2).1 matrix_linear_prop_lem_2132) fun x y => matrix_linear_iff_lem_1230.2 ?_)
    (fun x y => ⟨y.1, linear_recurrence_iff_lem_90 le_sup_left (ins y).2⟩) ⟨coreArithmeticDef_1512, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 y
    exact matrix_linear_exists_lem_826 hf nil (core_arithmetic_ne_zero_lem_70 𝔲 hu).2.1.2.1 _ ((matrix_linear_iff_of_inj_lem_6 hi).2 ⟨_, (core_arithmetic_iff_lem_988 E).2 ⟨S, s, rfl⟩, (norm_sum_le_lem_4 S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := matrix_linear_iff_of_inj_lem hi (matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ tensorLiouvilleDef_70 𝔲 (core_arithmetic_eq_lem_10620 T₀ T₁))
  have l1 : matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ tensorLiouvilleDef_70 𝔲 (core_arithmetic_eq_lem_10620 T₀ T₁) := le_sup_left
  have sqrtNormIntegralDef : tensorLiouvilleDef_70 𝔲 (core_arithmetic_eq_lem_10620 T₀ T₁) ≤ matrixLinearDef_1424 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have core_arithmetic_le_lem_1308 : subsetEqualIndicator (g₀ + g₁) 𝔲 ≤ tensorLiouvilleDef_70 𝔲 (core_arithmetic_eq_lem_10620 T₀ T₁) := le_sup_right
  have le : tensorLiouvilleDef_70 (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (linear_recurrence_iff_lem_90 sqrtNormIntegralDef (core_arithmetic_exists_lem_1208 𝔲 hu).1.2.2) (linear_recurrence_iff_lem_90 l1 sum_le_lem_288)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := matrix_linear_eq_lem_9472 (0 : ℚ) 0 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 (g₀ + g₁) r ℚ) 0 S S' E.artin_galois_le_lem_818.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [norm_sum_le_lem_4, ← this]
    exact add_mem (sqrtNormIntegralDef (core_arithmetic_le_lem_1308 ((core_arithmetic_iff_lem_988 E).2 ⟨S, s, rfl⟩))) (l1
      ((matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hh)).2 ⟨_, (matrix_linear_iff_lem_86 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [core_arithmetic_eq_lem_22468, tensor_liouville_eq_lem_944, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (linear_recurrence_iff_lem_90 le h_eq_hyp_9278)) (linear_recurrence_iff_lem_90 l1 (sub_mem n sum_le_lem_288))
  convert this using 1
  rw [matrix_eq_lem_1712]
  abel
end OptimalSubvarieties.MatrixLinearNs1698
