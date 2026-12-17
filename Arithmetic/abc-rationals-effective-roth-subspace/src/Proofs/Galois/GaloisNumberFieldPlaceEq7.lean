import Proofs.Galois.GaloisNumberFieldMatrix6

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open NumberField IsDedekindDomain

section AuxNs6470
variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_lem_8383 (v : numberFieldDef_206 K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_5622 v (y * z) = aux_sym_5622 v y + aux_sym_5622 v z := by
  unfold aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem aux_eq_lem_3026 (v : numberFieldDef_206 K) (y : K) (m : ℤ) : aux_sym_5622 v (y ^ m) = m *
    aux_sym_5622 v y := by
  unfold aux_sym_5622
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem aux_eq_lem_2819 (v : numberFieldDef_206 K) (y : K) : aux_sym_5622 v y⁻¹ = -aux_sym_5622 v y :=
    by
  simpa using aux_eq_lem_3026 v y (-1)

private theorem aux_iff_lem_208 (v : numberFieldDef_206 K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < aux_sym_5622 v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold aux_sym_5622
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem place_ideal_eq_lem_13 (P : numberFieldDef_206 K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-aux_sym_5622 P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -aux_sym_5622 P y := by
    unfold aux_sym_5622
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem place_ideal_lem_8 (P : numberFieldDef_206 K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (aux_sym_5622 P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [place_ideal_eq_lem_13 P (inv_ne_zero hx), aux_eq_lem_2819, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem aux_lt_lem_807 (v : numberFieldDef_206 K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < aux_sym_5622 v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (aux_iff_lem_208 v (Nat.cast_ne_zero.2 hq)).1 h1

end AuxNs6470

private theorem ne_zero_of_number_field_ring_hom_lem_4 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : numberFieldDef_206 F) (w : numberFieldDef_206 L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → aux_sym_5622 w (ι y) = e * aux_sym_5622 P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_19723 : aux_sym_5622 P π = 1 := by
    unfold aux_sym_5622
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < aux_sym_5622 w (ι u) ↔ 0 < aux_sym_5622 P u) := fun u hu => by
    rw [← aux_iff_lem_208 w ((map_ne_zero ι).2 hu), ← hS,
      aux_iff_lem_208 P hu]
  have hunit : ∀ u : F, u ≠ 0 → aux_sym_5622 P u = 0 → aux_sym_5622 w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, aux_eq_lem_2819, aux_eq_lem_2819] at h2
    omega
  refine ⟨aux_sym_5622 w (ι π), (hpos π aux_sym_5293).2 (by omega), fun y hy => ?_⟩
  set k := aux_sym_5622 P y
  have h_step_21499 : π ^ (-k) ≠ 0 := zpow_ne_zero _ aux_sym_5293
  have h_step_18726 : y * π ^ (-k) ≠ 0 := mul_ne_zero hy h_step_21499
  have hzw := hunit _ h_step_18726 (by rw [aux_eq_lem_8383 P hy h_step_21499, aux_eq_lem_3026, h_step_19723]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ aux_sym_5293, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, aux_eq_lem_8383 w ((map_ne_zero ι).2 h_step_18726) ((map_ne_zero ι).2 (zpow_ne_zero _ aux_sym_5293)),
    hzw, map_zpow₀, aux_eq_lem_3026]
  ring

private theorem prime_of_ideal_lem_2 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem eq_of_ideal_prime_lem_5 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra aux_sym_8036
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 aux_sym_8036)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section AuxNs2209
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem place_ring_hom_eq_lem (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem finrank_ring_hom_le_of_complex_lem [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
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

private theorem finrank_ring_hom_eq_of_complex_lem [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrank_ring_hom_le_of_complex_lem σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ h_step_29491 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrank_ring_hom_le_of_complex_lem σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem finrank_ring_hom_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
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
  exact_mod_cast finrank_ring_hom_eq_of_complex_lem σ τ φ

private theorem place_finrank_of_ring_hom_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have h_step_12338 : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => h_step_12338 g,
    finrank_ring_hom_lem σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    place_ring_hom_eq_lem (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end AuxNs2209

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_4661 {P P' : numberFieldDef_206 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem prime_mem_lem_3 (P : numberFieldDef_206 F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  prime_of_ideal_lem_2 P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem place_finrank_iff_lem (h_step_29835 : galoisNumberFieldFinrankDef_4) (σ : F →ₐ[ℚ] L) (w : numberFieldDef_206 L) (q : ℕ)
    (hw : auxDef_100 w q) (P : numberFieldDef_206 F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (aux_sym_4704 w q (g (σ x))) 0 * Real.log q := by
  have h_step_9467 : (0 : ℝ) < aux_sym_5622 P (q : F) := by
    exact_mod_cast aux_lt_lem_807 P hw.1.ne_zero hq
  have h_step_18509 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      aux_sym_4704 w q (g (σ x)) = (aux_sym_5622 P x : ℝ) / aux_sym_5622 P (q : F) := fun g hg => by
    obtain ⟨e, he, h_step_26621⟩ :=
      ne_zero_of_number_field_ring_hom_lem_4 P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : aux_sym_5622 w (g (σ x)) = e * aux_sym_5622 P x := h_step_26621 x hx
    have h2 : aux_sym_5622 w (q : L) = e * aux_sym_5622 P (q : F) := by
      simpa using h_step_26621 (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have aux_sym_7719 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold aux_sym_4704
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ aux_sym_7719]
  have h_step_20760 := h_step_29835 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_step_20760
  have hm : max ((aux_sym_5622 P x : ℝ) / aux_sym_5622 P (q : F)) 0 * aux_sym_5622 P (q : F) = max
      (aux_sym_5622 P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ h_step_9467.le, div_mul_cancel₀ _ h_step_9467.ne', zero_mul]
  rw [place_ideal_lem_8 P hx, Finset.sum_congr rfl fun g hg => by rw [h_step_18509 g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((aux_sym_5622 P x : ℝ) / aux_sym_5622 P (q : F)) 0)) * h_step_20760 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem sum_le_of_finset_lem_89 {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (aux_sym_9275 : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, aux_sym_9275 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → aux_sym_9275 v₁ = aux_sym_9275 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (aux_sym_9275 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have h_step_3544 : Set.InjOn (fun p : (Σ _ : α, β) => (aux_sym_9275 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (aux_sym_9275 p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (aux_sym_9275 v) g = ∑ p ∈ T.sigma S, H (aux_sym_9275 p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (aux_sym_9275 p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (aux_sym_9275 p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) h_step_3544).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem alg_hom_log_lem (σ : F →ₐ[ℚ] L) (w : Nat.Primes → numberFieldDef_206 L)
    (hw : ∀ q : Nat.Primes, auxDef_100 (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (aux_sym_4704 (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have h_step_4927 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (eq_of_ideal_prime_lem_5 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage h_step_4927.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have h_step_18509 : 0 < aux_sym_4704 (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have h_step_1349 : (0 : ℝ) < aux_sym_5622 (w q) ((q : ℕ) : L) := by
    exact_mod_cast aux_lt_lem_807 (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < aux_sym_5622 (w q) (g (σ x)) := by
    unfold aux_sym_4704 at h_step_18509
    exact (div_pos_iff_of_pos_right h_step_1349).1 h_step_18509
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [place_ideal_eq_lem_13 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem place_finrank_le_lem_4 (h_step_29835 : galoisNumberFieldFinrankDef_4) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → numberFieldDef_206 L) (hw : ∀ q : Nat.Primes, auxDef_100 (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (aux_sym_4704 (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have h_step_46482 : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact aux_sym_6589 (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at h_step_46482
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (prime_mem_lem_3 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose aux_sym_521 hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (aux_sym_4704 (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (aux_sym_521 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (aux_sym_521 v) g := fun v => by
    have h := place_finrank_iff_lem h_step_29835 σ (w (aux_sym_521 v)) (aux_sym_521 v) (hw (aux_sym_521 v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have h_step_4286 := alg_hom_log_lem σ w hw hx
  rw [h_step_46482, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := h_step_4286.toFinset ∪ T.image aux_sym_521)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (h_step_4286.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sum_le_of_finset_lem_89 T A aux_sym_521 c _ c0
    (fun v aux_sym_6589 => Finset.mem_union_right _ (Finset.mem_image_of_mem _ aux_sym_6589)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    aux_eq_lem_4661 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem aux_lem_1704 : galoisNumberFieldRingHomDef_5 := by
  intro h_step_29835 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := place_finrank_le_lem_4 h_step_29835 σ w hw hx
  have hinf := place_finrank_of_ring_hom_lem σ τ x
  unfold aux_sym_4157.ht numberFieldRingHomAlgHomDef_2
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end aux_sym_4781.aux_sym_8528
