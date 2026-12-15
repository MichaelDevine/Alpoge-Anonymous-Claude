module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256

section PadicValLogPrimeStruct4
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev IsMvpolyPolyIdealExistsPred78 : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem matrix_linear_exists_of_mvpoly_poly_lem_50 {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem matrix_linear_mem_lem_1068 {x : L} :
    x ∈ IsAbsMvpolyPolyExistsPred O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ IsMvpolyPolyIdealExistsPred78 O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := matrix_linear_exists_of_mvpoly_poly_lem_50 O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem matrix_linear_mem_lem_1810 {x y : L} (hy : y ∈ O) (hx : x ∈ IsAbsMvpolyPolyExistsPred O D) : y * x ∈ IsAbsMvpolyPolyExistsPred O D := by
  obtain ⟨hx, hI⟩ := (matrix_linear_mem_lem_1068 O D).1 hx
  exact (matrix_linear_mem_lem_1068 O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem matrix_linear_mem_lem_2402 {x y : L} (hx : x ∈ IsAbsMvpolyPolyExistsPred O D) (hy : y ∈ IsAbsMvpolyPolyExistsPred O D) :
    x + y ∈ IsAbsMvpolyPolyExistsPred O D := by
  obtain ⟨hx, hxI⟩ := (matrix_linear_mem_lem_1068 O D).1 hx
  obtain ⟨hy, hyI⟩ := (matrix_linear_mem_lem_1068 O D).1 hy
  exact (matrix_linear_mem_lem_1068 O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem mvpoly_poly_mem_lem_170 : algebraMap (MvPolynomial τ ℚ) L D ∈ IsAbsMvpolyPolyExistsPred O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def mvpolyPolyDef_942 : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact matrix_linear_mem_lem_2402 O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using matrix_linear_mem_lem_1810 O D O.zero_mem hx
  algebraMap_mem' a x hx := matrix_linear_mem_lem_1810 O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem matrix_linear_le_lem_994 : (mvpolyPolyDef_942 O D : Set L) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O D) := rfl

omit [Fintype τ] in
theorem mvpoly_poly_submodule_ne_zero_lem_4 : O ≤ mvpolyPolyDef_942 O D := fun _ hy _ hx => matrix_linear_mem_lem_1810 O D hy hx

theorem submodule_prop_of_mvpoly_poly_lem_6 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (mvpolyPolyDef_942 O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (mvpoly_poly_mem_lem_170 O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem mvpoly_poly_le_of_submodule_lem_2 (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    IsMvpolyPolyIdealExistsPred78 O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem submodule_prop_of_mvpoly_poly_lem (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : DivisorialModels O.toSubmodule) : DivisorialModels (mvpolyPolyDef_942 O D).toSubmodule := by
  obtain ⟨N, hN⟩ := mvpoly_poly_le_of_submodule_lem_2 O D hfg
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x ∈ IsAbsMvpolyPolyExistsPred O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (matrix_linear_mem_lem_1068 O D).1 hx
    exact matrix_linear_exists_of_mvpoly_poly_lem_50 O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have h_mem_hyp_2126 : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, h_le_hyp_2026⟩ := deriv_coeff_nat_deg_le_lem_6 _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at h_le_hyp_2026
    rw [Algebra.smul_def, mul_left_comm, h_le_hyp_2026, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨h_mem_hyp_2126, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem matrix_linear_mem_of_mvpoly_poly_lem_36 (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : mvpolyPolyDef_942 O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := mvpoly_poly_le_of_submodule_lem_2 O D hfg
  have h_step_hyp_6878 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ IsMvpolyPolyIdealExistsPred78 O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ IsMvpolyPolyIdealExistsPred78 O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨h_mem_hyp_3294, h_le_hyp_2860⟩ := (matrix_linear_mem_lem_1068 O D).1 hj
    have h_step_hyp_59288 : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, h_mem_hyp_3294⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx h_le_hyp_2860)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨h_step_hyp_59288, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (h_step_hyp_6878 _ x.2)).pow _).mul ((h_step_hyp_6878 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ IsMvpolyPolyIdealExistsPred78 O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := matrix_linear_exists_of_mvpoly_poly_lem_50 O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (h_step_hyp_6878 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ IsMvpolyPolyIdealExistsPred78 O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end PadicValLogPrimeStruct4

theorem mvpoly_poly_ne_zero_lem_314 : IsMvpolyPolySubmoduleExistsPred16 := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨mvpolyPolyDef_942 O D, matrix_linear_le_lem_994 O D, mvpoly_poly_submodule_ne_zero_lem_4 O D, submodule_prop_of_mvpoly_poly_lem_6 O D hfg hD',
    submodule_prop_of_mvpoly_poly_lem O D hfg hD', fun hle => matrix_linear_mem_of_mvpoly_poly_lem_36 O D hfg hint hle⟩

end Arithmetic2.ArtinGaloisNs1256
