module
public import Proofs.MatrixLinear.MatrixLinearNs88SubmoduleAbsMem
public import Proofs.MatrixLinear.PolynomialRingsNs260SubmoduleMemIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.MatrixLinearNs88

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem matrix_linear_mem_of_ideal_lem_28 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have det_exists_lem_30 : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, h_step_hyp_19682⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ det_exists_lem_30
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h_step_hyp_19682
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at matrix_linear_eq_zero_lem_1192

theorem matrix_linear_mem_of_ideal_lem_12 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem submodule_mem_of_ideal_lem_4 {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ artin_galois_eq_lem_7100 B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ artin_galois_eq_lem_7100 B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (artin_galois_eq_lem_7100 B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule := by
  have key : ∀ c, ∃ x : artin_galois_eq_lem_7100 B y c, ((x : K) - e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := matrix_linear_mem_of_ideal_lem_28 𝔪 n (⟨e c, he c⟩ : artin_galois_eq_lem_7100 B y c)
      ((submodule_iff_of_ideal_lem _ _ _).mp (hi c))
    exact ⟨x, (submodule_iff_of_ideal_lem _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (submodule_iff_of_ideal_lem _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : artin_galois_eq_lem_7100 B y c ≤ artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c' := le_sup_left
  have hr : artin_galois_eq_lem_7100 B y c' ≤ artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c' := le_sup_right
  let u : ↥(artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (submodule_iff_of_ideal_lem _ _ (u - u')).mpr (matrix_linear_mem_of_ideal_lem_12 𝔪 n
    ((submodule_iff_of_ideal_lem _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((submodule_iff_of_ideal_lem _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((submodule_iff_of_ideal_lem _ _ (u - u')).mp h4))

theorem matrix_linear_mem_lem_386 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ abs_exists_lem_108 B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := coeff_deg_iff_of_mvpoly_poly_lem.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem submodule_mem_of_ideal_lem_12 {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • abs_exists_lem_108 B y m) (c : ι) :
    s / y c ^ m ∈ I • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (matrix_linear_mem_lem_1736 ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem submodule_mem_of_ideal_lem_8 (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (submodule_iff_of_ideal_lem A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((submodule_iff_of_ideal_lem A I ⟨x, hxA⟩).mp hx))

theorem matrix_linear_mem_of_ideal_lem_74 {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem matrix_linear_eq_zero_of_ideal_lem_4 {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem matrix_linear_prop_of_ideal_lem_44 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, IsSubmoduleIdealExistsPred B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : artin_galois_eq_lem_7100 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ artin_galois_eq_lem_7100 B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
  classical
  let IsSubmoduleIffPred42 := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B IsSubmoduleIffPred42 :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing IsSubmoduleIffPred42 := Algebra.FiniteType.isNoetherianRing B IsSubmoduleIffPred42
  let G : Submodule B IsSubmoduleIffPred42 := (abs_exists_lem_108 B y m).comap IsSubmoduleIffPred42.val.toLinearMap
  have h_step_hyp_19572 : G.map IsSubmoduleIffPred42.val.toLinearMap = abs_exists_lem_108 B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, matrix_linear_mem_lem_386 ht⟩, ht, rfl⟩
  have h_step_hyp_47338 : G.FG := Submodule.fg_of_fg_map_injective IsSubmoduleIffPred42.val.toLinearMap Subtype.val_injective
    (h_step_hyp_19572 ▸ submodule_eq_lem_452 y m)
  obtain ⟨ν, Q, h_step_hyp_9322, h_le_hyp_5894, h_le_hyp_13352⟩ := Arithmetic2.PolynomialRingsNs260.ideal_exists_of_submodule_lem s G h_step_hyp_47338
  have : Module.Finite B (IsSubmoduleIffPred42 ⧸ Q) := Arithmetic2.PolynomialRingsNs260.matrix_linear_finite_of_ideal_lem_6 s h_step_hyp_9322
  let φ : G →ₗ[B] IsSubmoduleIffPred42 ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h_le_hyp_13352 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := Arithmetic2.PolynomialRingsNs260.submodule_mem_of_ideal_inj_lem φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', h_le_hyp_1266, h_step_hyp_49212, h_le_hyp_14976, h_le_hyp_4928⟩ := submodule_mem_of_ideal_lem_4 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (h_le_hyp_1266 c') (Subalgebra.pow_mem _ (submodule_abs_mem_lem_46 y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact submodule_mem_of_ideal_lem_8 _ _
        ((le_sup_left : artin_galois_eq_lem_7100 B y c₁ ≤ _) (Subalgebra.pow_mem _ (submodule_abs_mem_lem_46 y c c₁) m)) (h_le_hyp_4928 c₁ c₂))
  let PolynomialRingsNs512 : Ideal IsSubmoduleIffPred42 := Q ⊔ (𝔪 ^ n).map (algebraMap B IsSubmoduleIffPred42)
  have h_mem_hyp_1600 : ∀ a ∈ PolynomialRingsNs512, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := matrix_linear_mem_of_ideal_lem_74 s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (h_le_hyp_5894 hq)]; exact Ideal.zero_mem _) hsx
  let σ : IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512 →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ PolynomialRingsNs512 ((Ideal.Quotient.mkₐ B 𝔪).comp s) h_mem_hyp_1600
  have hσ : ∀ a, σ (Ideal.Quotient.mk PolynomialRingsNs512 a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B IsSubmoduleIffPred42) := by
      have : a = (a - algebraMap B IsSubmoduleIffPred42 (s a)) + algebraMap B IsSubmoduleIffPred42 (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup h_step_hyp_9322 (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have h_le_hyp_4022 : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512)), z = 0 := fun z hz =>
    matrix_linear_eq_zero_of_ideal_lem_4 (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : IsSubmoduleIffPred42 := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have h_step_hyp_55530 : IsUnit (IsSubmoduleIffPred42.val y₀) := (hy c₀).isUnit
  have coeff_ne_zero_of_val_lem : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h_step_hyp_4202 : IsUnit (Ideal.Quotient.mkₐ B PolynomialRingsNs512 y₀) := by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.Quotient.exists_inv coeff_ne_zero_of_val_lem
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk PolynomialRingsNs512 y₀ * algebraMap B (IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, core_arithmetic_eq_lem_15176, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk PolynomialRingsNs512 y₀ * algebraMap B (IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let artinGaloisDef_710 : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ h_step_hyp_55530
  have h_step_hyp_55852 : ∀ a : IsSubmoduleIffPred42, artinGaloisDef_710 (algebraMap IsSubmoduleIffPred42 S a) = a := fun a => IsLocalization.Away.lift_eq y₀ h_step_hyp_55530 a
  have hfK : Function.Injective artinGaloisDef_710 := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (artinGaloisDef_710 : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change artinGaloisDef_710 (algebraMap IsSubmoduleIffPred42 S a) = artinGaloisDef_710 (algebraMap IsSubmoduleIffPred42 S a') at h
    rw [h_step_hyp_55852, h_step_hyp_55852] at h
    rw [Subtype.ext h]
  have h_step_hyp_56622 : artinGaloisDef_710 (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg artinGaloisDef_710 (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, h_step_hyp_55852] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : artin_galois_eq_lem_7100 B y c₀ ≤ artinGaloisDef_710.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap IsSubmoduleIffPred42 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change artinGaloisDef_710 (algebraMap IsSubmoduleIffPred42 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, h_step_hyp_55852, h_step_hyp_56622, div_eq_mul_inv])
  let h_witt_hyp_12 : S →ₐ[B] IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512 := IsLocalization.Away.liftAlgHom y₀ h_step_hyp_4202
  have h_step_hyp_48576 : ∀ a : IsSubmoduleIffPred42, h_witt_hyp_12 (algebraMap IsSubmoduleIffPred42 S a) = Ideal.Quotient.mk PolynomialRingsNs512 a := fun a =>
    IsLocalization.Away.lift_eq y₀ h_step_hyp_4202 a
  let ρ : artin_galois_eq_lem_7100 B y c₀ →ₐ[B] IsSubmoduleIffPred42 ⧸ PolynomialRingsNs512 :=
    h_witt_hyp_12.comp ((AlgEquiv.ofInjective artinGaloisDef_710 hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : artin_galois_eq_lem_7100 B y c₀) (a : IsSubmoduleIffPred42) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk PolynomialRingsNs512 y₀ ^ k = Ideal.Quotient.mk PolynomialRingsNs512 a := by
    intro t a k h
    have hfz : artinGaloisDef_710 ((AlgEquiv.ofInjective artinGaloisDef_710 hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective artinGaloisDef_710 hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective artinGaloisDef_710 hfK).symm (Subalgebra.inclusion hle t) * algebraMap IsSubmoduleIffPred42 S y₀ ^ k =
        algebraMap IsSubmoduleIffPred42 S a := hfK (by rw [map_mul, map_pow, h_step_hyp_55852, h_step_hyp_55852, hfz]; exact h)
    have h3 := congrArg h_witt_hyp_12 h2
    rw [map_mul, map_pow, h_step_hyp_48576, h_step_hyp_48576] at h3
    exact h3
  have hP2 : ∀ t : artin_galois_eq_lem_7100 B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ coeff_ne_zero_of_val_lem (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx h_step_hyp_20140 =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, h_step_hyp_20140]
    | mul x x' hx hx' ihx h_step_hyp_20140 =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, h_step_hyp_20140]
  let E : artin_galois_eq_lem_7100 B y c₀ := ⟨e' c₀, h_le_hyp_1266 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact h_le_hyp_4022 _ (matrix_linear_mem_of_ideal_lem_74 ρ _ ((submodule_iff_of_ideal_lem _ _ (E * E - E)).mp (h_le_hyp_14976 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact matrix_linear_eq_zero_of_ideal_lem_4 (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (matrix_linear_mem_of_ideal_lem_74 ψ 𝔪 ((submodule_iff_of_ideal_lem _ _ (E - ⟨e c₀, he c₀⟩)).mp (h_step_hyp_49212 c₀)))
  have h_mem_hyp_4268 : b ∈ IsSubmoduleIffPred42 := matrix_linear_mem_lem_386 hb
  let T : artin_galois_eq_lem_7100 B y c₀ := ⟨b / y c₀ ^ m, matrix_linear_mem_lem_1736 hb c₀⟩
  let polynomialRingsDef_896 : artin_galois_eq_lem_7100 B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (submodule_abs_mem_lem_46 y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - polynomialRingsDef_896 ∈ (𝔪 ^ n).map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)) :=
      (submodule_iff_of_ideal_lem _ _ (T - polynomialRingsDef_896)).mp (hbt c₀)
    have h2 := h_le_hyp_4022 _ (matrix_linear_mem_of_ideal_lem_74 ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk PolynomialRingsNs512 ⟨b, h_mem_hyp_4268⟩ = 0 := by
    rw [← hρ T ⟨b, h_mem_hyp_4268⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have h_ideal_mem_hyp_48 : (⟨b, h_mem_hyp_4268⟩ : IsSubmoduleIffPred42) ∈ PolynomialRingsNs512 := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, h_mem_hyp_4268⟩ : IsSubmoduleIffPred42) ∈ G := hb
  have h_step_hyp_20040 : φ ⟨⟨b, h_mem_hyp_4268⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (IsSubmoduleIffPred42 ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, h_ideal_hyp_46⟩ := Submodule.mem_sup.mp h_ideal_mem_hyp_48
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B IsSubmoduleIffPred42) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, h_mem_hyp_4268⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, h_mem_hyp_4268⟩ : IsSubmoduleIffPred42) = Ideal.Quotient.mk Q x
      rw [← h_ideal_hyp_46, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have artin_galois_exists_lem_376 : b ∈ 𝔪 • abs_exists_lem_108 B y m := by
    have h1 := Submodule.mem_map_of_mem (f := IsSubmoduleIffPred42.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ h_step_hyp_20040)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (submodule_mem_of_ideal_lem_12 𝔪 artin_galois_exists_lem_376 c) hbc) (h_step_hyp_49212 c)

end Arithmetic2.MatrixLinearNs88
