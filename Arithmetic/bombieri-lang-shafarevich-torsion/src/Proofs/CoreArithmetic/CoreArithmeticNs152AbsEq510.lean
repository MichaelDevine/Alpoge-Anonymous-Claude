import Proofs.ArtinGalois.CoreArithmeticNs2522NcardAbsEq
import Proofs.AbelianHeights.CoreArithmeticNs2522BoundsLogHeightFinrank

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs152

open CoreArithmeticNs1168.K PolynomialRingsNs410 Module

open private PolynomialRingsNs1366.factor_zeros_in_closed_ball from Proofs.ArtinGalois.CoreArithmeticNs2522NcardAbsEq

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {h_step_hyp_57080 : AddSubgroup (PolynomialRingsStruct384 (Fin g))}
  {F F' : V (Fin g) → ℂ}

theorem abs_eq_lem_510 {q : ℕ} (h : MatrixLinearNs1424 Ω h_step_hyp_57080 q F) (n : ℕ) : MatrixLinearNs1424 Ω h_step_hyp_57080 (n * q) (F ^ n) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => 1, differentiable_const 1, fun x => ?_⟩, fun l _ => funext fun x => ?_⟩
    · simp [PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
    · simp [mvpoly_poly_eq_lem_4, PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem core_arithmetic_eq_lem_23830 {q : ℕ} (h : MatrixLinearNs1424 Ω h_step_hyp_57080 q F) (c : ℂ) :
    MatrixLinearNs1424 Ω h_step_hyp_57080 q fun a => c * F a :=
  (submoduleMatrixDef_4 Ω h_step_hyp_57080 q).smul_mem c h

theorem core_arithmetic_prop_lem_810 {σ : RingAut ℂ} {u : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ h_step_hyp_57080)} (c : CoreArithmeticNs1308 σ u F F')
    (n : ℕ) : CoreArithmeticNs1308 σ u (F ^ n) (F' ^ n) := fun a =>
  (c a).imp fun _ h => ⟨h.1, fun a' e => by rw [Pi.pow_apply, map_pow, h.2 a' e, Pi.pow_apply]⟩

theorem core_arithmetic_exists_lem_712 (H : Subgroup (RingAut ℂ)) {L : Type} [Field L] (i : L →+* ℂ)
    (fix : ∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) {ι : Type} (v : ι → ℂ)
    (h : ∀ σ ∈ H, ∃ μ : ℂ, ∀ t, σ (v t) = μ * v t) : ∃ y, PolynomialRingsRepresentsNs i y v := by
  by_cases z : ∀ t, v t = 0
  · exact ⟨0, 1, one_ne_zero, funext fun t => by simp [z t]⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 z
  have mem (t : ι) : v t / v t₀ ∈ i.range := fix _ fun σ hσ => by
    obtain ⟨μ, hμ⟩ := h σ hσ
    have μ₀ : μ ≠ 0 := by
      rintro rfl
      exact h₀ ((map_eq_zero σ).1 (by rw [hμ, zero_mul]))
    rw [map_div₀, hμ, hμ, mul_div_mul_left _ _ μ₀]
  choose y hy using mem
  refine ⟨y, v t₀, h₀, funext fun t => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

theorem artin_galois_mem_lem_324 (hΓ : Γ.index ≠ 0) (K : Subgroup Γ) (hK : K.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), ∀ {ι : Type} (v : ι → ℂ),
      (∀ σ ∈ K, ∃ μ : ℂ, ∀ t, σ.1 (v t) = μ * v t) → ∃ y, PolynomialRingsRepresentsNs i y v := by
  have : (K.map Γ.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK hΓ⟩
  obtain ⟨L, hL, hN, -, i, -, fix, -⟩ :=
    artin_galois_eq_of_galois_finrank_lem_4 (K.map Γ.subtype).normalCore Subgroup.FiniteIndex.index_ne_zero
  refine ⟨L, hL, hN, i, fun v core_arithmetic_eq_lem_15176 => core_arithmetic_exists_lem_712 _ i fix v fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hσ)
  exact core_arithmetic_eq_lem_15176 τ hτ

theorem core_arithmetic_ne_zero_lem_502 (X : PolynomialRingsNs1366 g k Γ) (b : PolynomialRingsStruct384 (Fin g)) :
    ∃ S : Subgroup Γ, S.index ≠ 0 ∧ ∀ σ ∈ S, X.action σ (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = b := by
  obtain ⟨n, n₀, hn⟩ := X.abs_ne_zero_of_finrank_lem b
  let : MulAction Γ (PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) :=
    { smul σ y := X.action σ y
      one_smul y := congr($(map_one X.action) y)
      mul_smul σ τ y := congr($(map_mul X.action σ τ) y) }
  have fin : {y : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice | n • y = 0}.Finite :=
    Set.finite_of_encard_le_coe (X.ncard_abs_eq_zero_lem_2 n₀)
  have sub : MulAction.orbit Γ (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ⊆ {y | n • y = 0} := by
    rintro _ ⟨σ, rfl⟩
    change n • X.action σ (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = 0
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hn, map_zero]
  refine ⟨MulAction.stabilizer Γ (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice), ?_, fun σ hσ => hσ⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (fin.subset sub)).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 (X : PolynomialRingsNs1366 g k Γ) {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.MatrixLinearNs2140 r F)
    (hG : X.MatrixLinearNs2140 s G) (ne : ∀ a, ∃ l, F l a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (β : ℂ), (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ a, X.ConvexMeasureFixedNs a → (∃ x, PolynomialRingsRepresentsNs i x (F · a)) ∧ (∃ y, PolynomialRingsRepresentsNs i y (G · a)) ∧
        ∃ w, PolynomialRingsRepresentsNs i w (Sum.elim (fun l => F l a ^ s ^ 2) fun j => β * G j a ^ r ^ 2) := by
  obtain ⟨HF, h_step_hyp_18300, h_step_hyp_23480⟩ := hF.polynomial_rings_prop_lem_2038
  obtain ⟨MatrixLinearNs1216, h_step_hyp_34368, hHG⟩ := hG.polynomial_rings_prop_lem_2038
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have h_eq_hyp_4046 (l : ι) : MatrixLinearNs1424 X.Ω X.lattice ((r * s) ^ 2) (F l ^ s ^ 2) := by
    rw [show (r * s) ^ 2 = s ^ 2 * r ^ 2 by ring]
    exact abs_eq_lem_510 (hF.form l) _
  have mvpolyPolyCoeffDef_50 (j : κ) : MatrixLinearNs1424 X.Ω X.lattice ((r * s) ^ 2) (G j ^ r ^ 2) := by
    rw [show (r * s) ^ 2 = r ^ 2 * s ^ 2 by ring]
    exact abs_eq_lem_510 (hG.form j) _
  have smul_pow (d : ℂ) (n : ℕ) (H : V (Fin g) → ℂ) : (d • H) ^ n = d ^ n • H ^ n :=
    funext fun x => by simp [mul_pow]
  obtain ⟨β, K, hK, hβ, key⟩ : ∃ (β : ℂ) (K : Subgroup Γ), K.index ≠ 0 ∧ (β ≠ 0 ∨ ∀ j a, G j a = 0) ∧
      ∀ σ ∈ K, ∃ d d' : ℂ, (∀ l, CoreArithmeticNs1308 σ.1 (X.action σ) (F l) (d • F l)) ∧
        (∀ j, CoreArithmeticNs1308 σ.1 (X.action σ) (G j) (d' • G j)) ∧ σ.1 β * d' ^ r ^ 2 = β * d ^ s ^ 2 := by
    by_cases hz : ∀ j a, G j a = 0
    · refine ⟨0, HF ⊓ MatrixLinearNs1216, Subgroup.index_inf_ne_zero h_step_hyp_18300 h_step_hyp_34368, Or.inr hz, fun σ hσ => ?_⟩
      obtain ⟨d, -, hd⟩ := h_step_hyp_23480 σ hσ.1
      obtain ⟨d', -, hd'⟩ := hHG σ hσ.2
      exact ⟨d, d', hd, hd', by simp⟩
    push Not at hz
    obtain ⟨j₀, a₀, h₀⟩ := hz
    obtain ⟨b, hb⟩ : ∃ b, G j₀ (linear_recurrence_eq_of_computable_lem b) ≠ 0 := by
      by_contra hb
      push Not at hb
      exact h₀ (congrFun (matrix_linear_ne_zero_lem_384 X.absDef_314 (hG.form j₀).1 hb) a₀)
    obtain ⟨l₁, hl₁⟩ := ne (linear_recurrence_eq_of_computable_lem b)
    obtain ⟨S, S₀, hS⟩ := core_arithmetic_ne_zero_lem_502 X b
    refine ⟨F l₁ (linear_recurrence_eq_of_computable_lem b) ^ s ^ 2 / G j₀ (linear_recurrence_eq_of_computable_lem b) ^ r ^ 2, HF ⊓ MatrixLinearNs1216 ⊓ S,
      Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero h_step_hyp_18300 h_step_hyp_34368) S₀,
      Or.inl (div_ne_zero (pow_ne_zero _ hl₁) (pow_ne_zero _ hb)), fun σ hσ => ?_⟩
    obtain ⟨d, d₀, hd⟩ := h_step_hyp_23480 σ hσ.1.1
    obtain ⟨d', h_finrank_lt_hyp_12, hd'⟩ := hHG σ hσ.1.2
    obtain ⟨c, c₀, hc⟩ := PolynomialRingsNs1366.factor_zeros_in_closed_ball ((r * s) ^ 2) (hS σ hσ.2)
    have IsArtinGaloisLtPred82 := hc _ _ ((submoduleMatrixDef_4 _ _ _).smul_mem (d ^ s ^ 2) (h_eq_hyp_4046 l₁))
      (smul_pow d _ (F l₁) ▸ core_arithmetic_prop_lem_810 (hd l₁) (s ^ 2))
    have h_le_hyp_10430 := hc _ _ ((submoduleMatrixDef_4 _ _ _).smul_mem (d' ^ r ^ 2) (mvpolyPolyCoeffDef_50 j₀))
      (smul_pow d' _ (G j₀) ▸ core_arithmetic_prop_lem_810 (hd' j₀) (r ^ 2))
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, map_pow] at IsArtinGaloisLtPred82 h_le_hyp_10430
    refine ⟨d, d', hd, hd', ?_⟩
    rw [map_div₀, map_pow, map_pow, IsArtinGaloisLtPred82, h_le_hyp_10430]
    field_simp
  obtain ⟨L, hL, hN, i, hi⟩ := artin_galois_mem_lem_324 hΓ K hK
  refine ⟨L, hL, hN, i, β, hβ, fun a ha => ⟨hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_, hi _ fun σ hσ => ?_⟩⟩
  · obtain ⟨d, -, hd, -, -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ r hF.ne_zero hF.even
    refine ⟨κ * d, fun l => ?_⟩
    rw [hκ _ _ (hF.form l) ((submoduleMatrixDef_4 _ _ _).smul_mem d (hF.form l)) (hd l)]
    simp [mul_assoc]
  · obtain ⟨-, d', -, hd', -⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ s hG.ne_zero hG.even
    refine ⟨κ * d', fun j => ?_⟩
    rw [hκ _ _ (hG.form j) ((submoduleMatrixDef_4 _ _ _).smul_mem d' (hG.form j)) (hd' j)]
    simp [mul_assoc]
  · obtain ⟨d, d', hd, hd', eβ⟩ := key σ hσ
    obtain ⟨κ, -, hκ⟩ := ha σ (r * s) rs₀ (hF.even.mul_right s)
    refine ⟨κ * d ^ s ^ 2, ?_⟩
    rintro (l | j)
    · have e := hκ _ _ (h_eq_hyp_4046 l) ((submoduleMatrixDef_4 _ _ _).smul_mem (d ^ s ^ 2) (h_eq_hyp_4046 l))
        (smul_pow d _ (F l) ▸ core_arithmetic_prop_lem_810 (hd l) (s ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inl, e]
      ring
    · have e := hκ _ _ (mvpolyPolyCoeffDef_50 j) ((submoduleMatrixDef_4 _ _ _).smul_mem (d' ^ r ^ 2) (mvpolyPolyCoeffDef_50 j))
        (smul_pow d' _ (G j) ▸ core_arithmetic_prop_lem_810 (hd' j) (r ^ 2))
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [Sum.elim_inr, map_mul, e]
      linear_combination (κ * G j a ^ r ^ 2) * eβ

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs152
