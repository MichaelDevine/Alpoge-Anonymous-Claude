import Proofs.LinearRecurrence.MatrixLinearNs1090LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.MatrixLinear.MatrixLinearNs44MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix Filter Topology PureShimura.L PureShimura.MatrixLinearNs806
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {n m k : ℕ} {L : MatrixMatrixSumStruct n}

section
variable {R S : Type} [CommRing R] [CommRing S]
theorem matrix_sum_eq_lem_132 (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem sum_eq_lem_322 (f : R →+* S) (A : CombinatoricsGraphNs978 m n R) (x : IsPolynomialRingsEqPred490 n R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext (f.map_mulVec A x)
theorem matrix_linear_eq_lem_512 {g : CoreArithmeticNs1920 n R} (h : ∀ a : IsPolynomialRingsEqPred490 n ℤ, g * ad L R (Int.castRingHom R ∘ a) = ad L R (g *ᵥ (Int.castRingHom R ∘ a)) * g) : MatrixLinearNs2814 L g :=
  LinearMap.congr_fun (f := (LinearMap.mulLeft R g).comp (matrixDef_478 L R)) (g := (LinearMap.mulRight R g).comp ((matrixDef_478 L R).comp g.mulVecLin))
    ((Pi.basisFun R _).ext fun i => by
      rw [Pi.basisFun_apply, show (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) = Int.castRingHom R ∘ Pi.single i 1 from funext fun j => by
        simp [Pi.single_apply]]
      exact h _)
theorem artin_galois_eq_lem_9362 (f : R →+* S) {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map f) := matrix_linear_eq_lem_512 fun a => by
  have := congrArg (·.map f) (h (Int.castRingHom R ∘ a))
  simp only [Matrix.map_mul, matrix_sum_eq_lem_132, sum_eq_lem_322] at this
  rwa [show f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a from funext fun _ => map_intCast f _] at this
theorem polynomial_rings_prop_lem_102 (f : R →+* S) (i : Function.Injective f) {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L (g.map f)) : MatrixLinearNs2814 L g := fun x =>
  Matrix.map_injective i (by simpa only [Matrix.map_mul, matrix_sum_eq_lem_132, sum_eq_lem_322] using h (f ∘ x))
end

theorem matrix_eq_lem_1324 (A : CombinatoricsGraphNs978 m n ℤ) (B : CombinatoricsGraphNs978 n k ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_2850 (A : CombinatoricsGraphNs978 m n ℚ) (B : CombinatoricsGraphNs978 n k ℚ) : submoduleMatrixMatrixDef_2 (A * B) = submoduleMatrixMatrixDef_2 A * submoduleMatrixMatrixDef_2 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem val_mem_lem_76 {α : CoreArithmeticNs1920 n ℚ} (h : α.rank = n) : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℚ).symm))))
theorem matrix_linear_eq_lem_7010 (lv : F.CanonicalHeights) : IsLinearRecurrenceExistsPred40 := fun D => by
  refine ⟨fun g ⟨⟨w, e⟩, a⟩ y u v => ?_, fun γ g y u e => congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem lv dvd_rfl u ⟨γ, g⟩ e)⟩
  have d := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 a (e ▸ w.mul_inv))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ (by exact_mod_cast d))
  have z := polynomial_rings_prop_lem_102 (Int.castRingHom ℚ) Int.cast_injective a
  have k : ∀ γ : matrixLinearDef_768 D.n, MatrixLinearNs2814 D.L γ.1 → ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X → arithmeticAction γ '' D.X ⊆ D.X := fun γ a y u v =>
    ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, u, rfl⟩ (Set.forall_mem_image.2 fun _ t => (artin_galois_eq_lem_9362 (Int.castRingHom ℝ) a).matrix_linear_nonempty_lem_12 (matrix_linear_eq_lem_8980 γ).1
        (connectedComponentIn_subset _ _ t))).trans (connectedComponentIn_eq v).ge
  replace v : arithmeticAction γ y ∈ D.X := WittSubspaceNs26.matrix_linear_eq_lem_8040 γ ▸ v
  exact ⟨γ, AbelianHeightsNs16.matrix_linear_iff_lem_886 lv ⟨z, (k γ z y u v).antisymm fun x t => ⟨_, k γ⁻¹ (z.core_arithmetic_eq_lem_90 γ.mul_inv) _ v ((matrix_linear_eq_lem_4446 γ y).symm ▸ u) ⟨x, t, rfl⟩,
    matrix_linear_eq_lem_4446 γ⁻¹ x⟩⟩, rfl⟩

variable {ℓ : ℕ} [p : Fact ℓ.Prime] {a b : ℤ} {g g' : CombinatoricsGraphNs978 m n ℚ_[ℓ]}
abbrev matrixLinearDef_1552 (ℓ : ℕ) [Fact ℓ.Prime] (A : CombinatoricsGraphNs978 m n ℤ) : CombinatoricsGraphNs978 m n ℚ_[ℓ] := A.map (Int.castRingHom ℚ_[ℓ])
theorem sum_le_lem_8 : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 p.out.one_lt
theorem artinGaloisDef (j : ℕ) : 0 < ℓ ^ j := pow_pos p.out.pos j
theorem CoreArithmeticNs1746.mono (h : CoreArithmeticNs1746 ℓ a g) (l : b ≤ a) : CoreArithmeticNs1746 ℓ b g := fun i k => (h i k).trans (zpow_le_zpow_right₀ sum_le_lem_8.le (neg_le_neg l))
theorem CoreArithmeticNs1746.add (h : CoreArithmeticNs1746 ℓ a g) (h' : CoreArithmeticNs1746 ℓ a g') : CoreArithmeticNs1746 ℓ a (g + g') := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i k) (h' i k))
theorem CoreArithmeticNs1746.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs1746 ℓ a g) : CoreArithmeticNs1746 ℓ a (-g) := fun i k => (norm_neg _).trans_le (h i k)
theorem CoreArithmeticNs1746.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {f : ι → CombinatoricsGraphNs978 m n ℚ_[ℓ]} (h : ∀ x ∈ s, CoreArithmeticNs1746 ℓ a (f x)) : CoreArithmeticNs1746 ℓ a (∑ x ∈ s, f x) :=
  Finset.sum_induction f _ (fun _ _ => CoreArithmeticNs1746.add) (fun _ _ => norm_zero.trans_le (by positivity)) h
theorem CoreArithmeticNs1746.mul {w : CombinatoricsGraphNs978 n k ℚ_[ℓ]} (h : CoreArithmeticNs1746 ℓ a g) (h' : CoreArithmeticNs1746 ℓ b w) : CoreArithmeticNs1746 ℓ (a + b) (g * w) := fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ (one_pos.trans sum_le_lem_8).ne']
  exact mul_le_mul (h i j) (h' j k) (norm_nonneg _) (by positivity)
theorem CoreArithmeticNs1746.smul (h : CoreArithmeticNs1746 ℓ a g) (b : ℤ) : CoreArithmeticNs1746 ℓ (b + a) ((ℓ : ℚ_[ℓ]) ^ b • g) := fun i k => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (one_pos.trans sum_le_lem_8).ne']
  exact mul_le_mul_of_nonneg_left (h i k) (by positivity)
theorem matrix_linear_iff_lem_1088 (A : CombinatoricsGraphNs978 m n ℤ) : CoreArithmeticNs1746 ℓ 0 (matrixLinearDef_1552 ℓ A) := fun i k => (Padic.norm_int_le_one _).trans_eq (by simp)
theorem artin_galois_mem_lem_350 {A B : CombinatoricsGraphNs978 m n ℤ} {j : ℕ} : MatrixLinearNs774 (ℓ ^ j) A B ↔ CoreArithmeticNs1746 ℓ j (matrixLinearDef_1552 ℓ A - matrixLinearDef_1552 ℓ B) := forall₂_congr fun i k => by
  rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, Matrix.sub_apply, Int.cast_sub]
  rfl
theorem CoreArithmeticNs1746.suppCoeffDef {c : ℤ} {g : CombinatoricsGraphNs978 m n ℚ_[ℓ]} (h : CoreArithmeticNs1746 ℓ c g) (x : IsPolynomialRingsEqPred490 n ℚ_[ℓ]) : ‖g *ᵥ x‖ ≤ (ℓ : ℝ) ^ (-c) * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) (by positivity))
theorem matrix_linear_eq_lem_8428 {A : CombinatoricsGraphNs978 m n ℤ} {α : CombinatoricsGraphNs978 m n ℚ} {e : ℕ} (h : matrixMatrixDef_106 A = (ℓ ^ e : ℚ) • α) :
    matrixLinearDef_1552 ℓ A = (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map (Rat.castHom ℚ_[ℓ]) := Matrix.ext fun i j => by
  simpa using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ h i j)
theorem polynomial_rings_eq_lem_2166 : Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  simp only [_root_.zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (sum_le_lem_8 (ℓ := ℓ))).inv_tendsto_atTop
theorem tendsto_eventually_lem_48 {x : ℕ → CombinatoricsGraphNs978 m n ℚ_[ℓ]} (h : ∀ j : ℕ, CoreArithmeticNs1746 ℓ j (x j)) : Tendsto x atTop (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun j => h j i k) polynomial_rings_eq_lem_2166
theorem core_arithmetic_eq_lem_16604 (g : CombinatoricsGraphNs978 m n ℚ_[ℓ]) : ∀ᶠ c : ℕ in atTop, CoreArithmeticNs1746 ℓ (-c) g := eventually_all.2 fun i => eventually_all.2 fun k => by
  simpa only [neg_neg, zpow_natCast] using (tendsto_pow_atTop_atTop_of_one_lt (sum_le_lem_8 (ℓ := ℓ))).eventually_ge_atTop ‖g i k‖
variable {u u' : ℕ → CoreArithmeticNs1920 n ℤ} {h h' : CoreArithmeticNs1920 n ℚ_[ℓ]}
theorem tendsto_eq_lem_592 (t : MatrixLinearNs2860 ℓ u h) (j : ℕ) : CoreArithmeticNs1746 ℓ j (h - matrixLinearDef_1552 ℓ (u (ℓ ^ j))) := t j
theorem tendsto_exists_lem_62 (t : MatrixLinearNs2860 ℓ u h) : Tendsto (fun j => matrixLinearDef_1552 ℓ (u (ℓ ^ j))) atTop (𝓝 h) := by
  simpa using (tendsto_eventually_lem_48 (tendsto_eq_lem_592 t)).const_sub h
theorem tendsto_exists_of_matrix_lem (c : CoreArithmeticNs3900 u) : ∃! h, MatrixLinearNs2860 ℓ u h := by
  have d : ∀ j j' : ℕ, j ≤ j' → CoreArithmeticNs1746 ℓ j (matrixLinearDef_1552 ℓ (u (ℓ ^ j')) - matrixLinearDef_1552 ℓ (u (ℓ ^ j))) := fun j j' l =>
    artin_galois_mem_lem_350.1 (matrix_eq_lem_450 (c _ _ (artinGaloisDef j') (pow_dvd_pow ℓ l)))
  choose h t using fun i k => cauchySeq_tendsto_of_complete (u := fun j => (u (ℓ ^ j) i k : ℚ_[ℓ])) (cauchySeq_of_le_tendsto_0' _
    (fun j j' l => (dist_eq_norm' _ _).trans_le (d j j' l i k)) polynomial_rings_eq_lem_2166)
  exact existsUnique_of_exists_of_unique ⟨of h, fun j i k => le_of_tendsto ((t i k).sub_const _).norm
    ((eventually_ge_atTop j).mono fun j' l => d j j' l i k)⟩ fun _ _ a b => tendsto_nhds_unique (tendsto_exists_lem_62 a) (tendsto_exists_lem_62 b)
theorem matrix_eq_lem_1458 : matrixLinearDef_1552 ℓ (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem matrix_linear_eq_lem_872 (t : MatrixLinearNs2860 ℓ u h) : CoreArithmeticNs1746 ℓ 0 h := by
  have := (tendsto_eq_lem_592 t 0).add (matrix_linear_iff_lem_1088 (u (ℓ ^ 0)))
  rwa [sub_add_cancel] at this
theorem matrix_linear_eq_lem_11254 (t : MatrixLinearNs2860 ℓ u h) {j : ℕ} (c : MatrixLinearNs774 (ℓ ^ j) (u (ℓ ^ j)) 1) : CoreArithmeticNs1746 ℓ j (h - 1) := by
  have := (tendsto_eq_lem_592 t j).add (artin_galois_mem_lem_350.1 c)
  rwa [sub_add_sub_cancel, matrix_eq_lem_1458] at this
theorem core_arithmetic_eq_lem_13356 (t : MatrixLinearNs2860 ℓ u h) (t' : MatrixLinearNs2860 ℓ u' h') : MatrixLinearNs2860 ℓ (fun N => u' N * u N) (h' * h) := fun j => by
  have := (((tendsto_eq_lem_592 t' j).mul (matrix_linear_eq_lem_872 t)).mono (add_zero _).ge).add (((matrix_linear_iff_lem_1088 (u' (ℓ ^ j))).mul (tendsto_eq_lem_592 t j)).mono (zero_add _).ge)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.map_mul] at this
  exact this
theorem artin_galois_eventually_lem_6 {v : ℕ → CoreArithmeticNs1920 m ℤ} {w : CoreArithmeticNs1920 m ℚ_[ℓ]} {A B : CombinatoricsGraphNs978 m n ℤ} (t : MatrixLinearNs2860 ℓ u h) (t' : MatrixLinearNs2860 ℓ v w)
    (c : ∀ N, 0 < N → MatrixLinearNs774 N (v N * A) (B * u N)) : w * matrixLinearDef_1552 ℓ A = matrixLinearDef_1552 ℓ B * h := sub_eq_zero.1 (tendsto_nhds_unique
  (((Continuous.tendsto (f := fun q : CoreArithmeticNs1920 m ℚ_[ℓ] × CoreArithmeticNs1920 n ℚ_[ℓ] => q.1 * matrixLinearDef_1552 ℓ A - matrixLinearDef_1552 ℓ B * q.2) (by fun_prop) (w, h)).comp
    ((tendsto_exists_lem_62 t').prodMk_nhds (tendsto_exists_lem_62 t)))) (tendsto_eventually_lem_48 fun j => by
      have := artin_galois_mem_lem_350.1 (c _ (artinGaloisDef (ℓ := ℓ) j))
      simp only [Matrix.map_mul] at this
      exact this))
theorem matrix_linear_eq_lem_4988 (c : ∀ N, 0 < N → MatrixLinearNs774 N (u N) 1) : MatrixLinearNs2860 ℓ u 1 := fun j => by
  have := artin_galois_mem_lem_350.1 (matrix_eq_lem_450 (c _ (artinGaloisDef (ℓ := ℓ) j)))
  rw [matrix_eq_lem_1458] at this
  exact this

theorem polynomial_rings_eq_lem_1118 {ι : Type} {x : ι → ℂ} (x0 : x ≠ 0) {σ : ℂ ≃+* ℂ} (f : ∀ i j, σ (x i / x j) = x i / x j) : ConvexMeasureNs1122 x fun i => σ (x i) := by
  obtain ⟨j, (a : x j ≠ 0)⟩ := Function.ne_iff.1 x0
  have b := (map_ne_zero σ).2 a
  exact ⟨σ (x j) / x j, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← f, map_div₀, div_mul_cancel₀ _ b]⟩
theorem combinatorics_graph_eq_lem_20 (lv : F.CanonicalHeights) (mkPlacedTensor : IsMatrixLinearEqPred1402) (S : WittSubspaceNs1120) : IsMatrixLinearExistsPred648 S := fun D ℓ _ y m => by
  classical
  generalize S.C D = C
  have co : ∀ {σ u}, C.SchemesCurvesNs244 σ y y u → CoreArithmeticNs3900 u := fun t => (C.wf _ _ _ _ t).2.2.2.1
  refine ⟨fun σ u t => ⟨tendsto_exists_of_matrix_lem (co t), fun u' t' N q => ?_⟩, fun M q => ?_, fun s => ⟨⟨⟨C.rho ℓ s y, ?_⟩, .refl ℂ, fun _ => 1, fun _ _ => rfl,
    (C.one y m _ _).2 ⟨1, one_mem _, (WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm, fun _ _ => artin_galois_eq_lem_6518⟩, matrix_linear_eq_lem_4988 fun _ _ => artin_galois_eq_lem_6518⟩, rfl, ?_⟩⟩
  · obtain ⟨w, a, b⟩ := C.inv _ _ _ _ t
    obtain ⟨γ, c, d, e⟩ := (C.one y m _ _).1 (σ.symm_trans_self ▸ C.mul _ _ _ _ _ _ _ a t')
    obtain rfl := (matrix_linear_eq_lem_7010 lv D).2 γ c y m d.symm
    have t1 := matrix_dvd_lem_12 (e N q) (artin_galois_eq_lem_6518 (A := u N))
    have t2 := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u' N)) (b N q)
    simp only [Units.val_one, one_mul, mul_one, mul_assoc] at t1 t2
    exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 t1) t2
  · have q' : 0 < 3 * M := by omega
    have B := (C.base _ q' (dvd_mul_right 3 M)).1
    refine ⟨insert (C.ζ (3 * M)) (Finset.univ.image fun p : _ × _ => C.θ (3 * M) y p.1 / C.θ (3 * M) y p.2), fun σ f => ?_⟩
    obtain ⟨a, b⟩ := C.ex _ σ q' (dvd_mul_right 3 M) (f _ (Finset.mem_insert_self _ _))
    obtain ⟨y', u, c, d⟩ := a y m
    obtain ⟨γ, i, rfl⟩ := (B.sep y m y' (b _ _ _ c d).2.1).1 (MatrixLinearNs44.matrix_linear_eq_lem_12252 (polynomial_rings_eq_lem_1118 (B.model.ne y m) fun i j =>
      f _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (b _ _ _ c d).2.2)
    have e := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ c).2.2.1 _ (inv_mem (core_arithmetic_le_lem_6248 (dvd_mul_right 3 M) i))).1
    rw [matrix_linear_eq_lem_4446] at e
    exact ⟨_, e, core_arithmetic_dvd_lem_168 (co e _ _ q' (dvd_mul_left M 3)) (core_arithmetic_eq_lem_21510 (dvd_mul_left M 3)
      (by simpa using matrix_dvd_lem_12 (((lv D _).1 _).1 (inv_mem i)).2 d))⟩
  · rintro _ _ ⟨σ, u, a, b, c⟩ ⟨σ', u', a', b', c'⟩
    exact ⟨_, _, fun z i => (congrArg σ (a' z i)).trans (a z i), C.mul _ _ _ _ _ _ _ b' b, core_arithmetic_eq_lem_13356 c' c⟩
  · rintro g ⟨σ, u, a, b, c⟩
    obtain ⟨w, d, e⟩ := C.inv _ _ _ _ b
    obtain ⟨g', f, -⟩ := tendsto_exists_of_matrix_lem (ℓ := ℓ) (co d)
    have o := (tendsto_exists_of_matrix_lem ((co d).mul (co b))).unique (core_arithmetic_eq_lem_13356 c f) (matrix_linear_eq_lem_4988 e)
    refine ⟨⟨IsUnit.of_mul_eq_one_right _ o, matrix_linear_eq_lem_512 fun x => sub_eq_zero.1 (tendsto_nhds_unique ((Continuous.tendsto
      (f := fun q : CoreArithmeticNs1920 D.n ℚ_[ℓ] => q * ad D.L _ (Int.castRingHom _ ∘ x) - ad D.L _ (q *ᵥ (Int.castRingHom _ ∘ x)) * q)
        (by unfold ad; fun_prop) g).comp (tendsto_exists_lem_62 c)) (tendsto_eventually_lem_48 fun j => by
          have := artin_galois_mem_lem_350.1 ((C.wf _ _ _ _ b).2.2.2.2 _ (artinGaloisDef (ℓ := ℓ) j) x).1
          simp only [Matrix.map_mul, matrix_sum_eq_lem_132, sum_eq_lem_322] at this
          exact this))⟩, matrix_linear_eq_lem_872 c,
      ⟨g', ⟨_, _, fun z i => σ.symm_apply_eq.2 (a z i).symm, d, f⟩, o⟩, fun x i => ?_⟩
    obtain ⟨r, A, -, abelianHeightsDef_526, j, -⟩ := core_arithmetic_exists_lem_586 x x
    have := artin_galois_eventually_lem_6 (A := replicateCol (Fin 1) A) (B := replicateCol (Fin 1) A) (matrix_linear_eq_lem_4988 (u := fun _ => 1) fun _ _ => artin_galois_eq_lem_6518) c fun N q k _ => by
      rw [Matrix.mul_one]
      refine mkPlacedTensor D C σ y u b A ?_ N k q
      rw [j, show matrix_linear_prop_of_prime_lem_26 ((r : ℚ) • x) = (r : ℝ) • matrix_linear_prop_of_prime_lem_26 x from funext fun _ => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 from i, smul_zero]
    have z : (r : ℚ_[ℓ]) • (fun i => (x i : ℚ_[ℓ])) = fun i => (A i : ℚ_[ℓ]) := funext fun k => by
      simpa [submoduleDef_248] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun j k).symm
    refine smul_right_injective _ (Nat.cast_ne_zero.2 abelianHeightsDef_526.ne' : (r : ℚ_[ℓ]) ≠ 0) ?_
    simp only [← mulVec_smul, z]
    rw [Matrix.mul_one] at this
    exact funext fun k => congrFun₂ this k 0

end PureShimura.MatrixLinearNs1090
