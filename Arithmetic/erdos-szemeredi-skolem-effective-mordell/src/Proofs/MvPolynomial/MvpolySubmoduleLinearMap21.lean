module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876

section logFinsetSumDef_21
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev mvpolyIdealAlgHomDef_9 : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem eq_of_mvpoly_ideal_lem_12 {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem aux_iff_lem_835 {x : L} :
    x ∈ mvpolySubalgebraDef O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ mvpolyIdealAlgHomDef_9 O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := eq_of_mvpoly_ideal_lem_12 O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem aux_mem_lem_1772 {x y : L} (hy : y ∈ O) (hx : x ∈ mvpolySubalgebraDef O D) : y * x ∈ mvpolySubalgebraDef O D := by
  obtain ⟨hx, hI⟩ := (aux_iff_lem_835 O D).1 hx
  exact (aux_iff_lem_835 O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem aux_mem_lem_2367 {x y : L} (hx : x ∈ mvpolySubalgebraDef O D) (hy : y ∈ mvpolySubalgebraDef O D) :
    x + y ∈ mvpolySubalgebraDef O D := by
  obtain ⟨hx, hxI⟩ := (aux_iff_lem_835 O D).1 hx
  obtain ⟨hy, hyI⟩ := (aux_iff_lem_835 O D).1 hy
  exact (aux_iff_lem_835 O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem mvpoly_alg_hom_mem_lem_5 : algebraMap (MvPolynomial τ ℚ) L D ∈ mvpolySubalgebraDef O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def mvpolySubalgebraDef_4 : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := aux_decl_480 (mvpolySubalgebraDef O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact aux_mem_lem_2367 O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using aux_mem_lem_1772 O D O.zero_mem hx
  algebraMap_mem' a x hx := aux_mem_lem_1772 O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem aux_eq_lem_6768 : (mvpolySubalgebraDef_4 O D : Set L) = aux_decl_480 (mvpolySubalgebraDef O D) := rfl

omit [Fintype τ] in
theorem aux_le_lem_4880 : O ≤ mvpolySubalgebraDef_4 O D := fun _ hy _ hx => aux_mem_lem_1772 O D hy hx

theorem of_mvpoly_alg_hom_lem_16 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (mvpolySubalgebraDef_4 O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (mvpoly_alg_hom_mem_lem_5 O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem aux_le_lem_6907 (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    mvpolyIdealAlgHomDef_9 O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem of_mvpoly_alg_hom_lem_3 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : aux_sym_6159 O.toSubmodule) : aux_sym_6159 (mvpolySubalgebraDef_4 O D).toSubmodule := by
  obtain ⟨N, hN⟩ := aux_le_lem_6907 O D hfg
  have aux_sym_5406 : ∀ x ∈ mvpolySubalgebraDef O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (aux_iff_lem_835 O D).1 hx
    exact eq_of_mvpoly_ideal_lem_12 O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have h_step_27609 : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, h_step_7475⟩ := aux_sym_5406 _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at h_step_7475
    rw [Algebra.smul_def, mul_left_comm, h_step_7475, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨h_step_27609, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem mem_of_mvpoly_lem_23 (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : mvpolySubalgebraDef_4 O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := aux_le_lem_6907 O D hfg
  have h_step_6012 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ mvpolyIdealAlgHomDef_9 O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ mvpolyIdealAlgHomDef_9 O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨h_step_42856, h_step_10507⟩ := (aux_iff_lem_835 O D).1 hj
    have h_step_52459 : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, h_step_42856⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx h_step_10507)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨h_step_52459, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (h_step_6012 _ x.2)).pow _).mul ((h_step_6012 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ mvpolyIdealAlgHomDef_9 O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := eq_of_mvpoly_ideal_lem_12 O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (h_step_6012 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ mvpolyIdealAlgHomDef_9 O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end logFinsetSumDef_21

theorem aux_sym_10626 : mvpolySubalgebraDef_3 := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨mvpolySubalgebraDef_4 O D, aux_eq_lem_6768 O D, aux_le_lem_4880 O D, of_mvpoly_alg_hom_lem_16 O D hfg hD',
    of_mvpoly_alg_hom_lem_3 O D hfg hD', fun hle => mem_of_mvpoly_lem_23 O D hfg hint hle⟩

end aux_sym_5167.AuxNs2876
