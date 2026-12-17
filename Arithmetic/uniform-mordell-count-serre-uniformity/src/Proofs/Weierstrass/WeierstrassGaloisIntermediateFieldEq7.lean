module
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom2
public import Proofs.NumberField.NumberFieldIdealAlgHomEq

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField Matrix
open scoped Classical

namespace AuxNs6322

theorem eq_of_alg_hom_lem_199 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : auxDef_4766 W) :
    aux_sym_5431 W (σ * τ) T = aux_sym_5431 W σ (aux_sym_5431 W τ T) := by
  simp only [aux_sym_5431]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem eq_zero_of_zmod_lem_5 {V : Type*} [AddCommGroup V] {p : ℕ} (e : (Fin 2 → ZMod p) →+ V)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have h : p • a = 0 := by
    ext i
    simp
  rw [h, map_zero]

theorem eq_of_weierstrass_galois_lem {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F))
    (hL : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ∈ L.fixingSubgroup →
      ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T)
    (T : auxDef_4766 (W.baseChange L)) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (hT : p • T = 0) : aux_sym_5431 (W.baseChange L) σ T = T := by
  have : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  have : IsAlgClosure L (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
  let h_step_32496 : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F := (φ.symm.trans σ).trans φ
  have hτ : h_step_32496.restrictScalars F ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact h_step_32496.commutes ⟨x, hx⟩
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W.baseChange L)
    (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F)
  have key : Φ (aux_sym_5431 _ σ T) = aux_sym_5431 W (h_step_32496.restrictScalars F) (Φ T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      simp only [Φ, aux_sym_5431, WeierstrassCurve.Affine.Point.map_some]
      congr 1 <;> simp [h_step_32496]
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W.baseChange L)
    (f := (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F))
  change Φ _ = Φ T
  rw [key]
  have h := map_nsmul Φ p T
  rw [hT, map_zero] at h
  exact hL _ hτ (Φ T) h.symm

theorem eq_of_matrix_zmod_lem_4 {p : ℕ} {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, v ᵥ* A = v ᵥ* B) : A = B := by
  ext i j
  simpa using congrFun (h (Pi.single i 1)) j

theorem eq_of_matrix_det_lem_66 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (h_step_10895 : matrixDetZmodDef_3)
    {V : Type*} [AddCommGroup V] (e₁ e₂ : (Fin 2 → ZMod p) →+ V)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (h₁₂ : ∀ b, ∃ a, e₂ b = e₁ a) (h₂₁ : ∀ a, ∃ b, e₁ a = e₂ b)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (aux_sym_5952 : AuxNs6298 J) (f : V →+ V) (s : ℤˣ)
    (hf : ∀ a b, f (e₁ a) = e₁ b → f (e₁ (a ᵥ* J)) = (s : ℤ) • e₁ (b ᵥ* J))
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : ∀ b, f (e₂ b) = e₂ (b ᵥ* g)) (aux_sym_6395 : g.det = 1)
    (h_step_32201 : ∀ a, f (f (f (e₁ a))) = e₁ a) (a : Fin 2 → ZMod p) : f (e₁ a) = e₁ a := by
  choose h_step_33259 h_step_2156 using h₁₂
  let χ₀ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' h_step_33259 (fun b b' => h₁ (by rw [map_add, ← h_step_2156, ← h_step_2156, ← h_step_2156, map_add]))
  have hχ₀ : ∀ b, e₂ b = e₁ (χ₀ b) := h_step_2156
  have hbij : Function.Bijective (χ₀.toZModLinearMap p) := by
    refine ⟨fun b b' h => h₂ ?_, fun a => ?_⟩
    · rw [hχ₀, hχ₀]
      exact congrArg e₁ h
    · obtain ⟨b, hb⟩ := h₂₁ a
      exact ⟨b, h₁ (by rw [hb]; exact (hχ₀ b).symm)⟩
  let χ := LinearEquiv.ofBijective (χ₀.toZModLinearMap p) hbij
  have hχ : ∀ b, e₂ b = e₁ (χ b) := hχ₀
  let m : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    χ.toLinearMap ∘ₗ Matrix.toLin' gᵀ ∘ₗ χ.symm.toLinearMap
  let M := (LinearMap.toMatrix' m)ᵀ
  have hmM : ∀ a, a ᵥ* M = m a := fun a => by
    simp only [M, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hM : ∀ a, f (e₁ a) = e₁ (a ᵥ* M) := by
    intro a
    have h1 : e₁ a = e₂ (χ.symm a) := by rw [hχ, LinearEquiv.apply_symm_apply]
    rw [h1, hg, hχ, hmM]
    simp [m, Matrix.mulVec_transpose]
  have h_step_32960 : M.det = 1 := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    simp only [m]
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_transpose, aux_sym_6395]
  have h_step_2586 : M ^ 3 = 1 := by
    refine eq_of_matrix_zmod_lem_4 fun v => h₁ ?_
    rw [Matrix.vecMul_one, pow_three', ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM, ← hM,
      ← hM, h_step_32201]
  have hcomm : M * J = J * M ∨ M * J = -(J * M) := by
    have key : ∀ v, v ᵥ* (J * M) = (s : ℤ) • v ᵥ* (M * J) := by
      intro v
      apply h₁
      rw [map_zsmul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM]
      exact hf v _ (hM v)
    rcases Int.units_eq_one_or s with rfl | rfl
    · left
      exact (eq_of_matrix_zmod_lem_4 fun v => by simpa using key v).symm
    · right
      refine eq_of_matrix_zmod_lem_4 fun v => ?_
      have := key v
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at this
      rw [Matrix.vecMul_neg, this, neg_neg]
  have h1 := h_step_10895 p hp3 J M aux_sym_5952 h_step_32960 hcomm h_step_2586
  rw [hM, h1, Matrix.vecMul_one]

theorem zmod_complex_of_prime_lem_3 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

theorem eq_of_ideal_prime_lem_2 {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) {p : ℕ}
    [hp : Fact p.Prime] (hpP : (p : R) ∉ P) {ζ : R} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (h : ζ ^ k - ζ ∈ P) : ζ ^ k = ζ := by
  by_contra aux_sym_8036
  have h_step_35904 : ζ ^ (p - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hζ.pow_eq_one]
  have hnd : ¬ p ∣ k + (p - 1) := by
    rintro ⟨q, hq⟩
    apply aux_sym_8036
    calc ζ ^ k = ζ ^ k * (ζ ^ (p - 1) * ζ) := by rw [h_step_35904, mul_one]
      _ = ζ ^ (k + (p - 1)) * ζ := by rw [pow_add]; ring
      _ = ζ := by rw [hq, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hμ : IsPrimitiveRoot (ζ ^ (k + (p - 1))) p :=
    hζ.pow_of_coprime _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm
  have aux_sym_8200 : (p : R) = ∏ ν ∈ primitiveRoots p R, (1 - ν) := by
    have := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hμ)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at this
    simpa using this
  have hdvd : (1 - ζ ^ (k + (p - 1))) ∣ (p : R) :=
    aux_sym_8200 ▸ Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hp.out.pos).2 hμ)
  have hmem : 1 - ζ ^ (k + (p - 1)) ∈ P := by
    have h2 : 1 - ζ ^ (k + (p - 1)) = -(ζ ^ (p - 1) * (ζ ^ k - ζ)) := by
      rw [pow_add, mul_sub, mul_comm (ζ ^ (p - 1)) ζ, mul_comm ζ, h_step_35904]
      ring
    rw [h2]
    exact P.neg_mem_iff.mpr (P.mul_mem_left _ h)
  exact hpP (P.mem_of_dvd hdvd hmem)

theorem eq_of_matrix_det_lem_88 {p : ℕ} {t : ZMod p} {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6395 : g.det = 1)
    (h : ∀ a : Fin 2 → ZMod p, ![a 0, t * a 1] ᵥ* g = a) : t = 1 := by
  have h0 := congrFun (h ![1, 0]) 0
  have h1 := congrFun (h ![1, 0]) 1
  have h2 := congrFun (h ![0, 1]) 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  rw [Matrix.det_fin_two] at aux_sym_6395
  linear_combination (-t) * aux_sym_6395 + h2 + (t * g 1 1) * h0 - (t * g 1 0) * h1

theorem of_number_field_lem_22 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hw : w.valuation F (6 * p : F) = 1) : (p : 𝓞 F) ∉ w.asIdeal := by
  intro hmem
  have h1 : w.valuation F (algebraMap (𝓞 F) F p) < 1 := (w.valuation_lt_one_iff_mem _).2 hmem
  have aux_sym_10106 : w.valuation F (algebraMap (𝓞 F) F 6) ≤ 1 := w.valuation_le_one _
  simp only [map_natCast, map_ofNat] at h1 aux_sym_10106
  rw [map_mul] at hw
  have : w.valuation F 6 * w.valuation F p < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' aux_sym_10106) h1
  exact this.ne hw

theorem of_prime_lem_127 {p : ℕ} (hp : p.Prime) (h_step_44895 : 20 ≤ p) (hp3 : p % 3 = 1) :
    ∃ n, auxDef_9115 p n 17 10 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h_step_21241 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_step_16774 : p % 3 = 2 ∧ 17 = 1 ∧ 10 = 2 ∨ p % 3 = 1 ∧ 17 = 17 ∧ 10 = 10 := Or.inr ⟨hp3, rfl, rfl⟩
  rcases h_step_21241 with h | h | h | h
  · exact ⟨7, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_step_16774⟩
  · exact ⟨13, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_step_16774⟩
  · exact ⟨19, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_step_16774⟩
  · exact ⟨1, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_step_16774⟩

theorem aux_sym_5045 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (ι : AlgebraicClosure F →+* ℂ) :
    ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
  intro h
  have h2 : ι (algebraMap F _ (W.c₄ ^ 3 - W.c₆ ^ 2)) = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
  rw [← W.c_relation, map_eq_zero, map_eq_zero] at h2
  exact hΔ ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end AuxNs6322


open AuxNs6322 in
theorem aux_lem_10068 : AuxNs6322 := by
  intro hD h_step_41530 h_step_10895 h_step_8321 h_step_54171 h_step_32577 hMod F _ _ W p hΔ hp h_step_44895 hN hp3 w hw hj
  have h_step_34820 : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, h_step_53480, h_step_50327, h_step_56172⟩ := h_step_41530 F W p hΔ (by omega)
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨n, hn⟩ := of_prime_lem_127 hp h_step_44895 hp3
  obtain ⟨κ, hκ⟩ := h_step_54171 n hn.1
  obtain ⟨ρ, hρ⟩ := h_step_32577 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure F →+* ℂ) := inferInstance
  obtain ⟨τ, μ, -, aux_sym_3024, -⟩ := hMod _ _ (aux_sym_5045 W hΔ ι)
  obtain ⟨e₂, h_step_4978, ζ, he₂, -, h_step_15654, hact⟩ := h_step_8321 F W p n 17 10 κ ρ ι τ μ hΔ h_step_44895 hn hκ hρ aux_sym_3024
  obtain ⟨e₁, J, he₁, aux_sym_5952, hnorm⟩ := hN
  have hζ : IsPrimitiveRoot ζ p := by
    have hc := zmod_complex_of_prime_lem_3 p
    rw [← h_step_15654] at hc
    exact (IsPrimitiveRoot.map_iff_of_injective ι.injective).mp hc
  have h_step_10267 : ∀ σ ∈ L.fixingSubgroup, σ ζ = ζ := by
    intro σ hσ
    obtain ⟨t, g, h_step_25150, h_step_44511, -⟩ := hact σ
    have aux_sym_8846 : ∀ a, ![a 0, t * a 1] ᵥ* g.1 = a := fun a =>
      he₂.1 (by rw [← h_step_44511]; exact (h_step_56172 σ).1 hσ _ (eq_zero_of_zmod_lem_5 e₂ a))
    rw [h_step_25150, eq_of_matrix_det_lem_88 g.2 aux_sym_8846, ZMod.val_one, pow_one]
  have h_step_50794 : ζ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ => h_step_10267 σ.1 σ.2
  have h_step_5779 : IsPrimitiveRoot (⟨ζ, h_step_50794⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
  have := w.isMaximal
  obtain ⟨⟨P, hP, h_step_5868⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  let w' : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P⟩
  have h_step_31812 : w'.asIdeal.under (𝓞 F) = w.asIdeal := h_step_5868.over.symm
  have hpP : ((p : ℕ) : 𝓞 L) ∉ w'.asIdeal := fun hmem =>
    of_number_field_lem_22 w p hw (h_step_31812 ▸ Ideal.mem_comap.mpr (by simpa using hmem))
  let G := L ≃ₐ[F] L
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal w'.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal G] at hcard
  have h_step_9279 : ¬ 3 ∣ w'.asIdeal.ramificationIdx (𝓞 F) := by
    intro h3
    rw [← hcard] at h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hx3 : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
      (E := AlgebraicClosure F) x.1
    obtain ⟨t, g, h_step_25150, h_step_44511, -⟩ := hact σ
    have hz : x.1 • h_step_5779.toInteger - h_step_5779.toInteger ∈ w'.asIdeal := Ideal.mem_inertia.mp x.2 _
    have hzt : x.1 • h_step_5779.toInteger = h_step_5779.toInteger ^ t.val := by
      apply RingOfIntegers.coe_injective
      apply Subtype.val_injective
      rw [← hσ]
      change ((AlgEquiv.restrictNormalHom L σ (⟨ζ, h_step_50794⟩ : L) : L) : AlgebraicClosure F) = _
      rw [AlgEquiv.restrictNormalHom_apply]
      exact h_step_25150
    rw [hzt] at hz
    have ht : t = 1 := by
      have h := eq_of_ideal_prime_lem_2 w'.asIdeal hpP h_step_5779.toInteger_isPrimitiveRoot t.val hz
      have h' := h_step_5779.toInteger_isPrimitiveRoot.pow_inj (ZMod.val_lt t) hp.one_lt
        (h.trans (pow_one _).symm)
      exact ZMod.val_injective p (by rw [h', ZMod.val_one])
    subst ht
    have hg : ∀ b, aux_sym_5431 W σ (e₂ b) = e₂ (b ᵥ* g.1) := fun b => by
      rw [h_step_44511]
      congr 2
      ext i
      fin_cases i <;> simp
    have h_step_36236 : σ ^ 3 ∈ L.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, hσ, ← hx3,
        pow_orderOf_eq_one]
    have h_step_32201 : ∀ a, aux_sym_5431 W σ (aux_sym_5431 W σ (aux_sym_5431 W σ (e₁ a))) = e₁ a := fun a => by
      rw [← eq_of_alg_hom_lem_199, ← eq_of_alg_hom_lem_199, ← pow_three']
      exact (h_step_56172 _).1 h_step_36236 _ (eq_zero_of_zmod_lem_5 e₁ a)
    obtain ⟨s, hs⟩ := hnorm σ
    have hfix := eq_of_matrix_det_lem_66 hp3 h_step_10895 e₁ e₂ he₁.1 he₂.1
      (fun b => by obtain ⟨a, ha⟩ := he₁.2 _ (eq_zero_of_zmod_lem_5 e₂ b); exact ⟨a, ha.symm⟩)
      (fun a => by obtain ⟨b, hb⟩ := he₂.2 _ (eq_zero_of_zmod_lem_5 e₁ a); exact ⟨b, hb.symm⟩)
      J aux_sym_5952 (aux_sym_5431 W σ) s hs g.1 hg g.2 h_step_32201
    have h_step_29290 : σ ∈ L.fixingSubgroup := (h_step_56172 σ).2 fun T hT => by
      obtain ⟨a, rfl⟩ := he₁.2 T hT
      exact hfix a
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, hσ] at h_step_29290
    rw [h_step_29290, orderOf_one] at hx3
    exact absurd hx3 (by norm_num)
  have h_step_53634 : w'.asIdeal.LiesOver w.asIdeal := h_step_5868
  have h_step_39509 : (W.baseChange L).Δ = algebraMap F L W.Δ := by simp [WeierstrassCurve.baseChange]
  have h_step_316 : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := by
    simp [aux_sym_4971, WeierstrassCurve.baseChange, map_div₀]
  have h_step_33581 : w'.valuation L (6 * p : L) = 1 := by
    have h := HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L w w'
      (6 * p : F)
    rw [hw, one_pow, map_mul, map_natCast, map_ofNat] at h
    exact h.symm
  have h3 := hD L (W.baseChange L) p (by rw [h_step_39509]; exact (map_ne_zero _).2 hΔ) hp (by omega)
    (eq_of_weierstrass_galois_lem W p L fun σ hσ => (h_step_56172 σ).1 hσ) w' h_step_33581
    (by rw [h_step_316, AuxNs4981.aux_sym_1832 w w' _ h_step_31812]; exact mul_nonneg (by positivity) hj)
  rw [h_step_39509, AuxNs4981.aux_sym_1832 w w' _ h_step_31812] at h3
  exact (Int.prime_three.dvd_or_dvd h3).resolve_left fun h => h_step_9279 (Int.natCast_dvd_natCast.mp h)

end aux_sym_5167.AuxNs105.aux_sym_66
