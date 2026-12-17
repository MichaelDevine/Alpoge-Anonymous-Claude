module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

section AuxNs6470
variable {K : Type} [Field K] [NumberField K]

theorem aux_eq_lem_8383 (v : aux_sym_7730 K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_61 v (y * z) = aux_sym_61 v y + aux_sym_61 v z := by
  unfold aux_sym_61
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem aux_eq_lem_3026 (v : aux_sym_7730 K) (y : K) (m : ℤ) : aux_sym_61 v (y ^ m) = m * aux_sym_61 v y := by
  unfold aux_sym_61
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem aux_eq_lem_2819 (v : aux_sym_7730 K) (y : K) : aux_sym_61 v y⁻¹ = -aux_sym_61 v y := by
  have h := aux_eq_lem_3026 v y (-1)
  rw [zpow_neg_one] at h
  rw [h]
  ring

theorem aux_iff_lem_208 (v : aux_sym_7730 K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < aux_sym_61 v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold aux_sym_61
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  constructor <;> intro h <;> omega

theorem place_ideal_eq_lem_13 (P : aux_sym_7730 K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-aux_sym_61 P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -aux_sym_61 P y := by
    unfold aux_sym_61
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0, hu,
    toAdd_ofAdd, hl]
  push_cast
  rfl

theorem place_ideal_lem_8 (P : aux_sym_7730 K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) = max (aux_sym_61 P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [place_ideal_eq_lem_13 P (inv_ne_zero hx), aux_eq_lem_2819, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

end AuxNs6470

theorem ne_zero_of_number_field_ring_hom_lem_4 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (P : aux_sym_7730 F) (w : aux_sym_7730 L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → aux_sym_61 w (ι y) = e * aux_sym_61 P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_19723 : aux_sym_61 P π = 1 := by
    unfold aux_sym_61
    rw [hπ, WithZero.log_exp]
    norm_num
  have hunit : ∀ u : F, u ≠ 0 → aux_sym_61 P u = 0 → aux_sym_61 w (ι u) = 0 := by
    intro u hu h0
    have h1 : ¬ 0 < aux_sym_61 w (ι u) := by
      rw [← aux_iff_lem_208 w ((map_ne_zero ι).2 hu), ← hS, aux_iff_lem_208 P hu]
      omega
    have h2 : ¬ 0 < aux_sym_61 w (ι u⁻¹) := by
      rw [← aux_iff_lem_208 w ((map_ne_zero ι).2 (inv_ne_zero hu)), ← hS,
        aux_iff_lem_208 P (inv_ne_zero hu), aux_eq_lem_2819]
      omega
    rw [map_inv₀, aux_eq_lem_2819] at h2
    omega
  refine ⟨aux_sym_61 w (ι π), ?_, fun y hy => ?_⟩
  · rw [← aux_iff_lem_208 w ((map_ne_zero ι).2 aux_sym_5293), ← hS, aux_iff_lem_208 P aux_sym_5293,
      h_step_19723]
    exact one_pos
  · obtain ⟨k, hk⟩ : ∃ k, k = aux_sym_61 P y := ⟨_, rfl⟩
    have h_step_21499 : π ^ (-k) ≠ 0 := zpow_ne_zero _ aux_sym_5293
    have h_step_18726 : y * π ^ (-k) ≠ 0 := mul_ne_zero hy h_step_21499
    have h_step_7754 : aux_sym_61 P (y * π ^ (-k)) = 0 := by
      rw [aux_eq_lem_8383 P hy h_step_21499, aux_eq_lem_3026, h_step_19723, mul_one]
      omega
    have hzw := hunit _ h_step_18726 h_step_7754
    have hy' : y * π ^ (-k) * π ^ k = y := by
      rw [mul_assoc, ← zpow_add₀ aux_sym_5293, neg_add_cancel, zpow_zero, mul_one]
    rw [← hk]
    conv_lhs => rw [← hy']
    rw [map_mul, aux_eq_lem_8383 w ((map_ne_zero ι).2 h_step_18726) ((map_ne_zero ι).2 (zpow_ne_zero _ aux_sym_5293)), hzw,
      map_zpow₀, aux_eq_lem_3026]
    ring

theorem prime_of_ideal_lem_2 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] :
    ∀ m : ℕ, 0 < m → (m : R) ∈ I → ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmem
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (by simpa using hmem))
    have hq := Nat.minFac_prime hm1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd m
    have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hr; omega)
    rw [hr, Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨_, hq, h⟩
    · have hrm : r < m := by
        have h2 := hq.two_le
        have h3 : r < m.minFac * r := by nlinarith
        omega
      exact ih r hrm hr0 h

theorem eq_of_ideal_prime_lem_5 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] {q q' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) : q = q' := by
  by_contra aux_sym_8036
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 aux_sym_8036)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * q + v * q' : ℤ) : R) = 1 := by rw [huv]; simp
  rw [← h1]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')


section AuxNs2209
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

theorem place_ring_hom_eq_lem (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v),
      f (InfinitePlace.mk φ) = f v := fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

theorem finrank_ring_hom_le_of_complex_lem [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  letI : Algebra F L := (σ : F →+* L).toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  letI : Algebra F ℂ := φ.toAlgebra
  haveI : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have hcard := AlgHom.card F L ℂ
  have h_step_7012 := Module.finrank_mul_finrank ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := by
    intro g g' h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    apply τ.injective
    exact DFunLike.congr_fun h y
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, hcard] at hle
  rw [← h_step_7012]
  exact Nat.mul_le_mul_left _ hle

theorem finrank_ring_hom_eq_of_complex_lem [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrank_ring_hom_le_of_complex_lem σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)) (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hE : Fintype.card (F →+* ℂ) = Module.finrank ℚ F := Embeddings.card F ℂ
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ h_step_29491 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrank_ring_hom_le_of_complex_lem σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ, hE,
    smul_eq_mul] at h2
  exact lt_irrefl _ h2

theorem finrank_ring_hom_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have h1 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ),
      f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) = f φ := fun g hg => by rw [(Finset.mem_filter.1 hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrank_ring_hom_eq_of_complex_lem σ τ φ

theorem place_finrank_of_ring_hom_lem (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have h_step_12338 : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := by
    intro g
    have h : ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ := by
      show τ (g (σ x⁻¹)) = _
      rw [map_inv₀, map_inv₀, map_inv₀]
    rw [h, norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  have h := finrank_ring_hom_lem σ τ (fun φ => Real.posLog ‖φ x⁻¹‖)
  rw [finsum_eq_sum_of_fintype]
  simp only [h_step_12338]
  rw [h, place_ring_hom_eq_lem (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end AuxNs2209


section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lt_lem_807 {K : Type} [Field K] [NumberField K] (v : aux_sym_7730 K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < aux_sym_61 v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (aux_iff_lem_208 v (Nat.cast_ne_zero.2 hq)).1 h1

private theorem aux_eq_lem_4661 {P P' : aux_sym_7730 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

theorem prime_mem_lem_3 (P : aux_sym_7730 F) : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal := by
  haveI := P.isPrime
  exact prime_of_ideal_lem_2 P.asIdeal (Ideal.absNorm P.asIdeal)
    (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)) (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
theorem place_finrank_iff_lem (h_step_29835 : galoisNumberFieldFinrankDef_4) (σ : F →ₐ[ℚ] L) (w : aux_sym_7730 L) (q : ℕ) (hw : Over w q)
    (P : aux_sym_7730 F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (aux_sym_7136 w q (g (σ x))) 0 * Real.log q := by
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have ho := aux_lt_lem_807 P hw.1.ne_zero hq
  have h_step_9467 : (0 : ℝ) < aux_sym_61 P (q : F) := by exact_mod_cast ho
  have h_step_18509 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      aux_sym_7136 w q (g (σ x)) = (aux_sym_61 P x : ℝ) / aux_sym_61 P (q : F) := by
    intro g hg
    obtain ⟨e, he, h_step_26621⟩ :=
      ne_zero_of_number_field_ring_hom_lem_4 P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 := h_step_26621 x hx
    have h2 := h_step_26621 (q : F) aux_sym_2439
    have hx' : ((g : L →+* L).comp (σ : F →+* L)) x = g (σ x) := rfl
    have hq' : ((g : L →+* L).comp (σ : F →+* L)) (q : F) = (q : L) := map_natCast _ q
    rw [hx'] at h1
    rw [hq'] at h2
    have aux_sym_7719 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold aux_sym_7136
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ aux_sym_7719]
  have h_step_20760 := h_step_29835 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_step_20760
  have hm : max ((aux_sym_61 P x : ℝ) / aux_sym_61 P (q : F)) 0 * aux_sym_61 P (q : F) = max (aux_sym_61 P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ h_step_9467.le, div_mul_cancel₀ _ h_step_9467.ne', zero_mul]
  rw [place_ideal_lem_8 P hx, Finset.sum_congr rfl fun g hg => by rw [h_step_18509 g hg], Finset.sum_const,
    nsmul_eq_mul]
  linear_combination (-(max ((aux_sym_61 P x : ℝ) / aux_sym_61 P (q : F)) 0)) * h_step_20760 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

theorem sum_le_of_finset_lem_89 {α β γ : Type} [DecidableEq γ] [Fintype β] [DecidableEq β] (T : Finset α)
    (S : α → Finset β) (aux_sym_9275 : α → γ) (H : γ → β → ℝ) (Q : Finset γ) (hH : ∀ q g, 0 ≤ H q g)
    (hQ : ∀ v ∈ T, aux_sym_9275 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → aux_sym_9275 v₁ = aux_sym_9275 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (aux_sym_9275 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  have h_step_3544 : Set.InjOn (fun p : (Σ _ : α, β) => (aux_sym_9275 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hq, hg⟩ := h
    subst hg
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    have := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    subst this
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

theorem alg_hom_log_lem (σ : F →ₐ[ℚ] L) (w : Nat.Primes → aux_sym_7730 L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (aux_sym_7136 (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have h_step_4927 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      have := congrArg FinitePlace.maximalIdeal h
      simpa only [FinitePlace.maximalIdeal_mk] using this
    haveI : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := by rw [h']; exact (hw q₂).2
    exact Subtype.ext (eq_of_ideal_prime_lem_5 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  have h_step_10272 : ∀ g : L ≃ₐ[ℚ] L, (Function.mulSupport fun v : FinitePlace L => v (g (σ x))).Finite :=
    fun g => FinitePlace.hasFiniteMulSupport (hgx g)
  refine (Set.finite_iUnion fun g => Set.Finite.preimage h_step_4927.injOn (h_step_10272 g)).subset ?_
  intro q hq
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  show FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have h_step_18509 : 0 < aux_sym_7136 (w q) q (g (σ x)) := by
    by_contra hle
    push_neg at hle
    apply hg
    rw [max_eq_right hle, zero_mul]
  have h_step_1349 : (0 : ℝ) < aux_sym_61 (w q) ((q : ℕ) : L) := by
    exact_mod_cast aux_lt_lem_807 (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < aux_sym_61 (w q) (g (σ x)) := by
    unfold aux_sym_7136 at h_step_18509
    exact (div_pos_iff_of_pos_right h_step_1349).1 h_step_18509
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [place_ideal_eq_lem_13 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

theorem place_finrank_le_lem_4 (h_step_29835 : galoisNumberFieldFinrankDef_4) (σ : F →ₐ[ℚ] L) (w : Nat.Primes → aux_sym_7730 L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (aux_sym_7136 (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have h_step_46482 : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) = ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro v aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    intro h1
    apply aux_sym_6589
    show Real.posLog (v x⁻¹) = 0
    rw [show v x⁻¹ = 1 from h1, Real.posLog_one]
  generalize hTfin.toFinset = T at h_step_46482
  have hex : ∀ v : FinitePlace F, ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (prime_mem_lem_3 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose aux_sym_521 hqm using hex
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ, ∀ q g, max (aux_sym_7136 (w q) q (g (σ x))) 0 * Real.log q = c q g :=
    ⟨_, fun _ _ => rfl⟩
  have c0 : ∀ q g, 0 ≤ c q g := fun q g => hc q g ▸ mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (aux_sym_521 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) = Module.finrank ℚ F * ∑ g ∈ A, c (aux_sym_521 v) g := fun v => by
    have h := place_finrank_iff_lem h_step_29835 σ (w (aux_sym_521 v)) (aux_sym_521 v) (hw (aux_sym_521 v)) (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    simp only [hc] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have h_step_4286 := alg_hom_log_lem σ w hw hx
  simp only [hc] at h_step_4286 ⊢
  rw [h_step_46482, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := h_step_4286.toFinset ∪ T.image aux_sym_521)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (h_step_4286.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sum_le_of_finset_lem_89 T A aux_sym_521 c _ c0 (fun v aux_sym_6589 => Finset.mem_union_right _ (Finset.mem_image_of_mem _ aux_sym_6589)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    aux_eq_lem_4661 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem aux_lem_29673 : galoisNumberFieldRingHomDef_5 := by
  intro h_step_29835 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := place_finrank_le_lem_4 h_step_29835 σ w hw hx
  have hinf := place_finrank_of_ring_hom_lem σ τ x
  unfold aux_sym_4157.ht numberFieldRingHomAlgHomDef_2
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end aux_sym_5167.aux_sym_10678.AuxNs6472
