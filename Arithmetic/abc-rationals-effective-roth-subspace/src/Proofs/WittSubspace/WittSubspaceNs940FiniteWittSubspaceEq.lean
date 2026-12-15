import Proofs.ArtinGalois.WittSubspaceNs940GaloisCardStruct

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open NumberField IsDedekindDomain

section WittSubspaceNs1140
variable {K : Type} [Field K] [NumberField K]

private theorem witt_subspace_eq_lem_1810 (v : primeSpectrumDef_62 K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    IsSubmoduleAbsSubmoduleExistsPred6 v (y * z) = IsSubmoduleAbsSubmoduleExistsPred6 v y + IsSubmoduleAbsSubmoduleExistsPred6 v z := by
  unfold IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem witt_subspace_eq_lem_594 (v : primeSpectrumDef_62 K) (y : K) (m : ℤ) : IsSubmoduleAbsSubmoduleExistsPred6 v (y ^ m) = m *
    IsSubmoduleAbsSubmoduleExistsPred6 v y := by
  unfold IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem witt_subspace_eq_lem_550 (v : primeSpectrumDef_62 K) (y : K) : IsSubmoduleAbsSubmoduleExistsPred6 v y⁻¹ = -IsSubmoduleAbsSubmoduleExistsPred6 v y :=
    by
  simpa using witt_subspace_eq_lem_594 v y (-1)

private theorem val_iff_lem_64 (v : primeSpectrumDef_62 K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < IsSubmoduleAbsSubmoduleExistsPred6 v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold IsSubmoduleAbsSubmoduleExistsPred6
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem fin_place_ideal_norm_ideal_eq_lem_6 (P : primeSpectrumDef_62 K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-IsSubmoduleAbsSubmoduleExistsPred6 P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -IsSubmoduleAbsSubmoduleExistsPred6 P y := by
    unfold IsSubmoduleAbsSubmoduleExistsPred6
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem fin_place_ideal_norm_ideal_eq_lem_4 (P : primeSpectrumDef_62 K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (IsSubmoduleAbsSubmoduleExistsPred6 P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [fin_place_ideal_norm_ideal_eq_lem_6 P (inv_ne_zero hx), witt_subspace_eq_lem_550, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem witt_subspace_lt_of_ideal_lem (v : primeSpectrumDef_62 K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < IsSubmoduleAbsSubmoduleExistsPred6 v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (val_iff_lem_64 v (Nat.cast_ne_zero.2 hq)).1 h1

end WittSubspaceNs1140

private theorem witt_subspace_ne_zero_of_val_lem {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : primeSpectrumDef_62 F) (w : primeSpectrumDef_62 L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → IsSubmoduleAbsSubmoduleExistsPred6 w (ι y) = e * IsSubmoduleAbsSubmoduleExistsPred6 P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_hyp_22308 : IsSubmoduleAbsSubmoduleExistsPred6 P π = 1 := by
    unfold IsSubmoduleAbsSubmoduleExistsPred6
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < IsSubmoduleAbsSubmoduleExistsPred6 w (ι u) ↔ 0 < IsSubmoduleAbsSubmoduleExistsPred6 P u) := fun u hu => by
    rw [← val_iff_lem_64 w ((map_ne_zero ι).2 hu), ← hS,
      val_iff_lem_64 P hu]
  have hunit : ∀ u : F, u ≠ 0 → IsSubmoduleAbsSubmoduleExistsPred6 P u = 0 → IsSubmoduleAbsSubmoduleExistsPred6 w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, witt_subspace_eq_lem_550, witt_subspace_eq_lem_550] at h2
    omega
  refine ⟨IsSubmoduleAbsSubmoduleExistsPred6 w (ι π), (hpos π nat_deg_lt_fld_2).2 (by omega), fun y hy => ?_⟩
  set k := IsSubmoduleAbsSubmoduleExistsPred6 P y
  have h_step_hyp_24270 : π ^ (-k) ≠ 0 := zpow_ne_zero _ nat_deg_lt_fld_2
  have h_step_hyp_21172 : y * π ^ (-k) ≠ 0 := mul_ne_zero hy h_step_hyp_24270
  have hzw := hunit _ h_step_hyp_21172 (by rw [witt_subspace_eq_lem_1810 P hy h_step_hyp_24270, witt_subspace_eq_lem_594, h_step_hyp_22308]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ nat_deg_lt_fld_2, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, witt_subspace_eq_lem_1810 w ((map_ne_zero ι).2 h_step_hyp_21172) ((map_ne_zero ι).2 (zpow_ne_zero _ nat_deg_lt_fld_2)),
    hzw, map_zpow₀, witt_subspace_eq_lem_594]
  ring

private theorem prime_mem_of_ideal_lem_4 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem witt_subspace_eq_of_ideal_prime_lem {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 coeff_ne_zero_of_val_lem)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section WittSubspaceNs360
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem inf_place_prop_of_sum_lem (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem finrank_card_le_lem_50 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  let : Algebra F L := (σ : F →+* L).toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let : Algebra F ℂ := φ.toAlgebra
  have : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := fun g g' h =>
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (DFunLike.congr_fun h y))
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, AlgHom.card F L ℂ] at hle
  rw [← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hle

private theorem finrank_card_eq_lem_20 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrank_card_le_lem_50 σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ h_step_hyp_33494 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrank_card_le_lem_50 σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem witt_subspace_prop_of_finrank_sum_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrank_card_eq_lem_20 σ τ φ

private theorem inf_place_prop_of_finrank_log_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have h_abs_hyp_36 : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => h_abs_hyp_36 g,
    witt_subspace_prop_of_finrank_sum_lem σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    inf_place_prop_of_sum_lem (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end WittSubspaceNs360

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem abelian_heights_eq_of_val_lem_2 {P P' : primeSpectrumDef_62 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem ideal_prime_mem_lem_12 (P : primeSpectrumDef_62 F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  prime_mem_of_ideal_lem_4 P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem fin_place_finrank_iff_of_ideal_lem (h_step_hyp_33864 : GaloisIdealNormIdealStruct) (σ : F →ₐ[ℚ] L) (w : primeSpectrumDef_62 L) (q : ℕ)
    (hw : LiesOver2 w q) (P : primeSpectrumDef_62 F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (wittSubspaceDef_478 w q (g (σ x))) 0 * Real.log q := by
  have h_lt_hyp_378 : (0 : ℝ) < IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) := by
    exact_mod_cast witt_subspace_lt_of_ideal_lem P hw.1.ne_zero hq
  have h_mem_hyp_1504 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      wittSubspaceDef_478 w q (g (σ x)) = (IsSubmoduleAbsSubmoduleExistsPred6 P x : ℝ) / IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) := fun g hg => by
    obtain ⟨e, he, h_step_hyp_30152⟩ :=
      witt_subspace_ne_zero_of_val_lem P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : IsSubmoduleAbsSubmoduleExistsPred6 w (g (σ x)) = e * IsSubmoduleAbsSubmoduleExistsPred6 P x := h_step_hyp_30152 x hx
    have h2 : IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) = e * IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) := by
      simpa using h_step_hyp_30152 (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have matrix_linear_eq_zero_lem_1192 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold wittSubspaceDef_478
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ matrix_linear_eq_zero_lem_1192]
  have h_eq_hyp_3664 := h_step_hyp_33864 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_eq_hyp_3664
  have hm : max ((IsSubmoduleAbsSubmoduleExistsPred6 P x : ℝ) / IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)) 0 * IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) = max
      (IsSubmoduleAbsSubmoduleExistsPred6 P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ h_lt_hyp_378.le, div_mul_cancel₀ _ h_lt_hyp_378.ne', zero_mul]
  rw [fin_place_ideal_norm_ideal_eq_lem_4 P hx, Finset.sum_congr rfl fun g hg => by rw [h_mem_hyp_1504 g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((IsSubmoduleAbsSubmoduleExistsPred6 P x : ℝ) / IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)) 0)) * h_eq_hyp_3664 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem witt_subspace_prop_of_sum_lem_22 {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (matrix_linear_eq_lem_11738 : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, matrix_linear_eq_lem_11738 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → matrix_linear_eq_lem_11738 v₁ = matrix_linear_eq_lem_11738 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (matrix_linear_eq_lem_11738 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have h_step_hyp_4028 : Set.InjOn (fun p : (Σ _ : α, β) => (matrix_linear_eq_lem_11738 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (matrix_linear_eq_lem_11738 p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (matrix_linear_eq_lem_11738 v) g = ∑ p ∈ T.sigma S, H (matrix_linear_eq_lem_11738 p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (matrix_linear_eq_lem_11738 p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (matrix_linear_eq_lem_11738 p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) h_step_hyp_4028).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem log_prime_supp_eq_lem_2 (σ : F →ₐ[ℚ] L) (w : Nat.Primes → primeSpectrumDef_62 L)
    (hw : ∀ q : Nat.Primes, LiesOver2 (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (wittSubspaceDef_478 (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have h_inj_hyp_28 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (witt_subspace_eq_of_ideal_prime_lem (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage h_inj_hyp_28.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have h_mem_hyp_1504 : 0 < wittSubspaceDef_478 (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have h_log_le_hyp_20 : (0 : ℝ) < IsSubmoduleAbsSubmoduleExistsPred6 (w q) ((q : ℕ) : L) := by
    exact_mod_cast witt_subspace_lt_of_ideal_lem (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < IsSubmoduleAbsSubmoduleExistsPred6 (w q) (g (σ x)) := by
    unfold wittSubspaceDef_478 at h_mem_hyp_1504
    exact (div_pos_iff_of_pos_right h_log_le_hyp_20).1 h_mem_hyp_1504
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [fin_place_ideal_norm_ideal_eq_lem_6 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem log_prop_of_fin_place_finrank_lem (h_step_hyp_33864 : GaloisIdealNormIdealStruct) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → primeSpectrumDef_62 L) (hw : ∀ q : Nat.Primes, LiesOver2 (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (wittSubspaceDef_478 (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have h_sum_hyp_296 : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact core_arithmetic_eq_lem_15176 (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at h_sum_hyp_296
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (ideal_prime_mem_lem_12 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose artinGaloisDef_94 hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (wittSubspaceDef_478 (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (artinGaloisDef_94 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (artinGaloisDef_94 v) g := fun v => by
    have h := fin_place_finrank_iff_of_ideal_lem h_step_hyp_33864 σ (w (artinGaloisDef_94 v)) (artinGaloisDef_94 v) (hw (artinGaloisDef_94 v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have h_abs_ne_zero_hyp := log_prime_supp_eq_lem_2 σ w hw hx
  rw [h_sum_hyp_296, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := h_abs_ne_zero_hyp.toFinset ∪ T.image artinGaloisDef_94)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (h_abs_ne_zero_hyp.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine witt_subspace_prop_of_sum_lem_22 T A artinGaloisDef_94 c _ c0
    (fun v core_arithmetic_eq_lem_15176 => Finset.mem_union_right _ (Finset.mem_image_of_mem _ core_arithmetic_eq_lem_15176)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    abelian_heights_eq_of_val_lem_2 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem finrank_lt_lem_8 : IsGaloisPrimeNeZeroPred := by
  intro h_step_hyp_33864 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := log_prop_of_fin_place_finrank_lem h_step_hyp_33864 σ w hw hx
  have hinf := inf_place_prop_of_finrank_log_lem σ τ x
  unfold AbcStatement.ht logPrimeCardDef
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end ExplicitBounds.WittSubspaceNs940
