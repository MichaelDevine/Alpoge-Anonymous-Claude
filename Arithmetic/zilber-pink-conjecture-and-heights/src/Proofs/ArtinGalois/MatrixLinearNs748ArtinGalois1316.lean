import Proofs.ArtinGalois.MatrixLinearNs748ConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38 CardStruct)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem artin_galois_prop_lem_1316 (h0 : CardStruct) {κ : Type} [Fintype κ] {k : MatrixLinearNs1842.AlgClosureLoc10} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : ArtinGaloisNs2632 k x) (ne : x ≠ 0) :
    WittSubspaceNs1056 (IsMvpolyPolyCoeffNeZeroPred x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem artin_galois_le_lem_744 (h0 : CardStruct) (h1 : AbelianHeightsNs24) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : MatrixLinearNs1842.AlgClosureLoc10} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : ArtinGaloisNs2632 k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    WittSubspaceNs1056 y ∧ absDef_560 y ≤ absDef_560 (IsMvpolyPolyCoeffNeZeroPred x) ∧ ArtinGaloisNs2632 k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = IsMvpolyPolyCoeffNeZeroPred x (f a, f b) := fun a b => by rw [IsMvpolyPolyCoeffNeZeroPred, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (artin_galois_le_of_sum_lem_10 fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (artin_galois_prop_lem_1316 h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem finrank_card_le_lem_10 {I : Type} [Fintype I] (k : MatrixLinearNs1842.AlgClosureLoc10) [FiniteDimensional ℚ k] {P : I → MatrixLinearNs1842.AlgClosureLoc10 → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : MatrixLinearNs1842.AlgClosureLoc10, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : MatrixLinearNs1842.AlgClosureLoc10, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : MatrixLinearNs1842.AlgClosureLoc10, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (core_arithmetic_le_lem_1308 i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul sqrtNormIntegralDef (d a)

theorem artin_galois_prop_of_finrank_lem (h0 : CardStruct) (linear_recurrence_eq_lem_228 : MatrixLinearNs790.PolynomialRingsNs2176) {M : ℕ} {k : MatrixLinearNs1842.AlgClosureLoc10} {τ : ArtinGaloisNs1088 g} (hk : ArtinGaloisNs846 M k τ) (ne : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : absDef_560 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) ≤ X) : PolynomialRingsNs56 M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have sumDef_200 : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := linear_recurrence_eq_lem_228 k _ _ sumDef_200
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, sumDef_200, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem matrix_linear_eq_lem_5254 {M : ℕ} (M0 : 0 < M) {τ : ArtinGaloisNs1088 g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ C) (P x) :
    ∃ a, ‖MatrixLinearNs1854.IsArtinGaloisLePred46 τ x‖ ≤ Real.exp (C + t) * ‖core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖convex_measure_eq_lem_120 M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [convex_measure_prop_of_coprime_lem] at a1 a2
  rw [core_arithmetic_eq_lem_154, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : artinGaloisDef_1040 g → ℤ) = 0 from rfl, matrix_linear_eq_zero_lem_934] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem submodule_matrix_le_lem_10 (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (j : Fin r) : (v *ᵥ fun i => (suppCoeffDef (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [suppCoeffDef, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem matrix_linear_eq_of_matrix_lem_1150 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : MatrixLinearNs1724 U X) (le : X ≤ Y) : MatrixLinearNs1724 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem artin_galois_eq_lem_1266 : IsMatrixLinearEqPred70 := by
  intro ⟨f, linear_recurrence_eq_lem_228, _, artin_galois_le_lem_818, _, b, _⟩ h0 h1 n1 matrix_linear_eventually_of_submodule_lem_4 core_arithmetic_eq_lem_17920 pt dg matrix_linear_iff_lem_120 sum_eq_lem_1098 gp c1 g c c0
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (sum_eq_lem_1098 g c c0) (gp g)) (matrix_linear_eq_lem_3854 (b.2.2.1 g c c0) (f.val_fld_4032 g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, sum_eq_lem_1098⟩, C, gp⟩, ⟨C₀, C0, lo⟩, val_fld_1812, -⟩ r
  obtain ⟨m, e₂, core_arithmetic_eq_lem_17920⟩ := core_arithmetic_eq_lem_17920 (artinGaloisDef_1040 g)
  obtain ⟨e₃, dg⟩ := dg (artinGaloisDef_1040 g)
  obtain ⟨e₄, matrix_linear_iff_lem_120⟩ := matrix_linear_iff_lem_120 (artinGaloisDef_1040 g) M (m * r) val_fld_1812 M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (artinGaloisDef_1040 g) M val_fld_1812 M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (artinGaloisDef_1040 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ArtinGaloisNs42 fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst IsConvexMeasureExistsPred82 hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, core_arithmetic_eq_lem_15176, _⟩ ⟨_, matrix_linear_le_lem_842, abs_mem_lem_412, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace IsConvexMeasureExistsPred82 := congrFun IsConvexMeasureExistsPred82 X
  replace he := he X
  beta_reduce at hp hδ hβ IsConvexMeasureExistsPred82 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have log_sum_prod_exists_lem : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ val_fld_1812
  have d := matrix_linear_eq_lem_12394 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N MatrixLinearNs996 polynomial_rings_not_lem_24 y => convex_measure_prop_of_coprime_lem N _ y ▸ (b.1 g N MatrixLinearNs996 polynomial_rings_not_lem_24 _ hr.1).1 y
  simp only [convex_measure_prop_of_coprime_lem] at co
  have z0 : ∀ v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, v *ᵥ artinGaloisDef_98 0 = 0 := fun v => by simp [show artinGaloisDef_98 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have matrix_linear_mem_lem_1776 : ∀ (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) j, v *ᵥ artinGaloisDef_98 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, artinGaloisDef_98, Pi.single_apply]
  have nu : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) = core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T)) M 0 := funext fun a => by
    rw [matrix_linear_eq_lem_14048 (matrix_linear_eq_lem_12394 f) hr.1]
    simp [core_arithmetic_eq_lem_154, SchemesCurvesNs116, artinGaloisDef_26, exp_norm_eq_lem_52]
  have s0 := artin_galois_le_lem_744 h0 h1 rk (ne M M0 log_sum_prod_exists_lem 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeff_eq_zero_lem_232 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [submodule_matrix_le_lem_10] at coeff_eq_zero_lem_232
  have s1 := fun j => artin_galois_le_lem_744 h0 h1 rk (ne M M0 log_sum_prod_exists_lem ((polynomial_rings_eq_lem_2610 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _) (coeff_eq_zero_lem_232 j)
  clear co coeff_eq_zero_lem_232 b artin_galois_le_lem_818 hT rk
  generalize tau_2 T = τ at *
  generalize polynomial_rings_eq_lem_2610 T = v at *
  have hk : ArtinGaloisNs846 M k τ := ⟨hr.1, matrix_linear_le_lem_842, abs_mem_lem_412, fun a b => by rw [artin_galois_eq_lem_56, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, 𝔩, hl, polynomial_rings_exists_lem_690⟩ := sum_eq_lem_1098 τ k _ hr hk (artin_galois_prop_of_finrank_lem h0 linear_recurrence_eq_lem_228 hk (nu ▸ ne M M0 log_sum_prod_exists_lem 0) dX (nu ▸ s0.2.1.trans hX))
  clear sum_eq_lem_1098
  have polynomial_rings_eq_lem_3520 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := core_arithmetic_eq_lem_17920 _ _ p T'.matrix_linear_eq_of_mvpoly_poly_lem_274 d.1 (Nat.cast_nonneg _) (core_arithmetic_le_lem_6308 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_3520)
  clear core_arithmetic_eq_lem_17920
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_le_hyp_11232 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : PolynomialRingsNs300 (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [MatrixLinearNs790.det_eq_lem_278, matrix_linear_exists_lem]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (matrix_linear_eventually_of_submodule_lem_4.2 g τ hr.1) (a1 l).1 M0 log_sum_prod_exists_lem
  have MatrixLinearNs996 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, sqrtNormIntegralDef, d2, r2⟩ := finrank_card_le_lem_10 k₁ (b := β) (P := fun (i : Fin (m * r)) K => ArtinGaloisNs2632 K (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (coreArithmeticDef_1294 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (MatrixLinearNs996 i.divNat)
    obtain ⟨K₁, _, u1, core_arithmetic_le_lem_1694, abelianHeightsDef_260⟩ := finrank_le_lem_88 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := MatrixLinearNs996 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, core_arithmetic_eq_lem_20322, complexAnalyticDef_38, y2⟩ := dg _ _ _ K₁ _ _ T' (MatrixLinearNs996 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, wittMvpolyPolyDef_84, complexAnalyticDef_128, h_val_hyp_172⟩ := dg _ _ _ K₂ _ _ T' (MatrixLinearNs996 _) fun σ hσ => G K₂ (u1.trans core_arithmetic_eq_lem_20322) σ hσ 0
    rw [matrix_linear_mem_lem_1776] at y2
    rw [z0] at h_val_hyp_172
    refine ⟨K₃, inferInstance, complexAnalyticDef_128.trans ((Nat.mul_le_mul_right _ (complexAnalyticDef_38.trans (Nat.mul_le_mul_right _ abelianHeightsDef_260))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (wittMvpolyPolyDef_84 (core_arithmetic_eq_lem_20322 core_arithmetic_le_lem_1694)) (fun a b => wittMvpolyPolyDef_84 (y2 a b)) h_val_hyp_172 a b)⟩
    have := h_le_hyp_11232 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, polynomial_rings_not_lem_24, -, convexMeasureDef_106⟩ := n1 _ _ _ g T' (MatrixLinearNs1854.deriv_eq_lem_18 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ absDef_560 (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (absDef_560 (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have submoduleDef_176 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := matrix_linear_iff_lem_120 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (coreArithmeticDef_1294 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (MatrixLinearNs1854.deriv_eq_lem_18 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => submoduleDef_176 p (by omega) ((abs_neg _).trans_le ((mvpoly_poly_eq_lem_1986 i j).trans polynomial_rings_eq_lem_3520))) s0.1 (submoduleDef_176 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have witt_subspace_eq_lem_336 := (convexMeasureDef_106 _ ((polynomial_rings_not_lem_24 _).2 (s1 i.modNat).1)).1 _ (MatrixLinearNs996 i.divNat) (dvd_mul_left _ _)
      have core_arithmetic_exists_lem_182 := (convexMeasureDef_106 _ ((polynomial_rings_not_lem_24 _).2 s0.1)).1 _ (MatrixLinearNs996 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182.1).imp_right fun h => submoduleDef_176 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (artinGaloisDef_1040 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (artinGaloisDef_1040 g))
      push_cast
      linarith [witt_subspace_eq_lem_336.2, core_arithmetic_exists_lem_182.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (matrix_linear_eq_lem_5254 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (submoduleDef_176 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_4406.trans polynomial_rings_eq_lem_3520) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ sqrtNormIntegralDef r2)
  obtain ⟨q, v₀, U, q0, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := c1 τ hr.1 v (fun l => coreArithmeticDef_1294 (A l)) D ((Z + 2) ^ e₄ + δ) core_arithmetic_eq_lem_15176 (fun l => ⟨(a1 l).1.1,
    (h_le_hyp_11232 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have combinatorics_graph_eq_lem_5482 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, core_arithmetic_le_lem_6308 polynomial_rings_exists_lem_690 (polynomial_rings_eq_lem_3520.trans combinatorics_graph_eq_lem_5482), core_arithmetic_le_lem_6308 polynomial_rings_eq_lem_3516 (polynomial_rings_eq_lem_3520.trans combinatorics_graph_eq_lem_5482), q0, core_arithmetic_le_lem_1694.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), matrix_linear_eq_of_matrix_lem_1150 h_val_hyp_172 he, IsWittSubspaceLtPred50⟩

end OptimalSubvarieties.MatrixLinearNs748
