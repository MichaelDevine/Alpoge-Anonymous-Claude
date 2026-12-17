module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

namespace AuxNs3269

open AuxNs3019 aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section AuxNs6470

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem aux_eq_zero_lem_684 : aux_sym_7900 v (1 : K) = 0 := by
  simp [aux_sym_7900]

theorem aux_eq_lem_4329 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_7900 v (a * b) = aux_sym_7900 v a + aux_sym_7900 v b := by
  rw [aux_sym_7900, aux_sym_7900, aux_sym_7900, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem sum_prod_eq_of_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    aux_sym_7900 v (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_7900 v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_684]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      aux_eq_lem_4329 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem aux_eq_zero_lem_367 {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    aux_sym_7900 v (x ^ n) = 0 := by
  simp [aux_sym_7900, map_pow, hx]

end AuxNs6470

theorem of_number_field_lem_8 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, aux_sym_7900 w' (algebraMap F K x) = e * aux_sym_7900 w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have aux_sym_5060 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ aux_sym_5060,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [aux_sym_7900, aux_sym_7900, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem eq_of_alg_hom_lem_199 (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : auxDef_4766 W) : aux_sym_5431 W (σ * τ) T = aux_sym_5431 W σ (aux_sym_5431 W τ T) := by
  simp only [aux_sym_5431]
  rw [Affine.Point.map_map]
  rfl

theorem aux_sym_2009 (W : WeierstrassCurve F) (T : auxDef_4766 W) : aux_sym_5431 W 1 T = T := by
  cases T <;> rfl

theorem eq_zero_of_weierstrass_zmod_lem {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem eq_zero_of_weierstrass_alg_hom_lem_2 (h_step_208 : matrixZmodPrimeDef_21) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : weierstrassDef_14 W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W (σ ^ p) T = T) :
    ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, aux_sym_5952, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = aux_sym_5431 W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (aux_sym_5431 W σ (e a))
      (by rw [← map_nsmul, eq_zero_of_weierstrass_zmod_lem, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have aux_sym_1264 : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let h_step_48308 := (AddMonoidHom.mk' φ aux_sym_1264).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' h_step_48308)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have aux_sym_7047 : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (aux_sym_7047 _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := aux_sym_7047 _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have h_step_25556 : ∀ k a, e (φ^[k] a) = aux_sym_5431 W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [aux_sym_2009]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← eq_of_alg_hom_lem_199, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := aux_sym_7047 _ _ fun a => by
    rw [(h_step_25556 p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(h_step_25556 p a).1, hσ _ (eq_zero_of_weierstrass_zmod_lem e a)])
  have hg1 := h_step_208 p hp2 J g aux_sym_5952 hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem finrank_of_weierstrass_galois_lem (h_step_208 : matrixZmodPrimeDef_21) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : weierstrassDef_14 W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have h_step_28580 : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have aux_sym_5406 : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, h_step_28580, ih, pow_succ, AlgEquiv.mul_apply]
  have h_step_11501 : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [aux_sym_5406 p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (eq_zero_of_weierstrass_alg_hom_lem_2 h_step_208 hp2 hN σ ((hfix _).1 h_step_11501))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← h_step_28580]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem alg_hom_eq_lem_247 : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem aux_lem_9771 (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem aux_lem_28551 (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (weierstrassFinsetProdDef (W.baseChange K) p P) =
      weierstrassFinsetProdDef (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← alg_hom_eq_lem_247 (K := K), map_b₂]
  have h_step_11590 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← alg_hom_eq_lem_247 (K := K), map_b₄]
  have h_step_44475 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← alg_hom_eq_lem_247 (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← alg_hom_eq_lem_247 (K := K), map_Δ]
  simp only [weierstrassFinsetProdDef, aux_sym_6085, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, aux_lem_9771, hb₂, h_step_11590, h_step_44475, hΔ]

end Transfer

theorem eq_of_weierstrass_galois_lem_2 {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T)
    (T : auxDef_4766 W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [aux_sym_5431, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end AuxNs3269

open AuxNs3019 aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve AuxNs3269
open scoped Classical

theorem aux_lem_31024 : AuxNs3269 := by
  intro h_step_36402 h_step_39657 h_step_41530 h_step_208 F _ _ W p hΔ hp h_step_44895 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, aux_sym_8200⟩ := h_step_39657 F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := h_step_41530 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have h_step_22107 := finrank_of_weierstrass_galois_lem h_step_208 (by omega) hN L hfix
  obtain ⟨w', E, hE, h_step_26621⟩ := of_number_field_lem_8 (K := L) w
  have h_step_4308 : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have h_step_43532 : ¬ p ∣ E := fun h => h_step_22107 (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    eq_of_weierstrass_galois_lem_2 L (fun σ hσ => (hfix σ).1 hσ) (e v) (eq_zero_of_weierstrass_zmod_lem e v)
  have h_step_39509 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_316 : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := by
    simp only [aux_sym_4971, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have h_step_46384 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v aux_sym_6589
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (eq_zero_of_weierstrass_zmod_lem e v) fun h0 => aux_sym_6589 (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with h_step_38171
  have hr0 : ∀ v ∈ S, weierstrassFinsetProdDef (W.baseChange L) p (P v) ≠ 0 := fun v aux_sym_6589 =>
    (h_step_36402 L (W.baseChange L) p (P v) h_step_39509 hp hp3
      (by convert h_step_46384 v (Finset.ne_of_mem_erase aux_sym_6589))).1
  have h_step_50866 : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, weierstrassFinsetProdDef (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← aux_sym_8200]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [aux_lem_28551 W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, aux_sym_7900 w' (weierstrassFinsetProdDef (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (aux_sym_7900 w') h_step_50866
    rw [aux_eq_lem_4329 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), sum_prod_eq_of_finset_lem_10 _ _ _ hr0, h_step_26621,
      aux_eq_zero_lem_367 w hwp, mul_zero, zero_add, aux_eq_zero_lem_684] at h
    exact h
  have h_step_16824 : aux_sym_7900 w' (aux_sym_4971 (W.baseChange L)) = E * aux_sym_7900 w (aux_sym_4971 W) := by rw [h_step_316, h_step_26621]
  have hneg : E * aux_sym_7900 w (aux_sym_4971 W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero h_step_4308) hj
  by_contra h_step_37121
  have aux_sym_3246 : ∀ v ∈ S, aux_sym_7900 w' (weierstrassFinsetProdDef (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * aux_sym_7900 w (aux_sym_4971 W)) := by
    intro v aux_sym_6589
    have hloc := ((h_step_36402 L (W.baseChange L) p (P v) h_step_39509 hp hp3
      (by convert h_step_46384 v (Finset.ne_of_mem_erase aux_sym_6589))).2 w').2 (by rw [h_step_16824]; exact hneg)
    rw [h_step_16824] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply h_step_37121
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * aux_sym_7900 w (aux_sym_4971 W)) :=
        ⟨-aux_sym_7900 w' (weierstrassFinsetProdDef (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) h_step_43532
        · exact h2
  have hle := Finset.sum_le_sum aux_sym_3246
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [h_step_38171]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast h_step_44895
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end aux_sym_5167.AuxNs105.aux_sym_66
