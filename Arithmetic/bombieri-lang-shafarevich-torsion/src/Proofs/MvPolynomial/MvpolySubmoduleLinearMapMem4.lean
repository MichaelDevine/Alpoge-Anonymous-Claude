module
public import Proofs.MvPolynomial.MvpolySubmoduleIdealMem3
public import Proofs.Polynomial.PolySubmoduleLinearMapMem2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs256

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem alg_hom_mem_of_ideal_lem_2 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have aux_sym_5181 : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', aux_sym_7719, h_step_17430⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ aux_sym_5181
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h_step_17430
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at aux_sym_7719

theorem alg_hom_mem_of_ideal_lem {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem mem_of_ideal_lem_18 {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ aux_sym_7565 B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ aux_sym_7565 B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (aux_sym_7565 B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule := by
  have key : ∀ c, ∃ x : aux_sym_7565 B y c, ((x : K) - e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (aux_sym_7565 B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := alg_hom_mem_of_ideal_lem_2 𝔪 n (⟨e c, he c⟩ : aux_sym_7565 B y c)
      ((alg_hom_iff_of_ideal_subalgebra_lem _ _ _).mp (hi c))
    exact ⟨x, (alg_hom_iff_of_ideal_subalgebra_lem _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (alg_hom_iff_of_ideal_subalgebra_lem _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : aux_sym_7565 B y c ≤ aux_sym_7565 B y c ⊔ aux_sym_7565 B y c' := le_sup_left
  have hr : aux_sym_7565 B y c' ≤ aux_sym_7565 B y c ⊔ aux_sym_7565 B y c' := le_sup_right
  let u : ↥(aux_sym_7565 B y c ⊔ aux_sym_7565 B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(aux_sym_7565 B y c ⊔ aux_sym_7565 B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (alg_hom_iff_of_ideal_subalgebra_lem _ _ (u - u')).mpr (alg_hom_mem_of_ideal_lem 𝔪 n
    ((alg_hom_iff_of_ideal_subalgebra_lem _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((alg_hom_iff_of_ideal_subalgebra_lem _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((alg_hom_iff_of_ideal_subalgebra_lem _ _ (u - u')).mp h4))

theorem aux_mem_lem_396 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ aux_sym_2433 B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := aux_iff_lem_1640.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem mem_of_ideal_lem_57 {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • aux_sym_2433 B y m) (c : ι) :
    s / y c ^ m ∈ I • (aux_sym_7565 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (aux_mem_lem_1704 ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mem_of_ideal_subalgebra_lem_3 (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (alg_hom_iff_of_ideal_subalgebra_lem A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((alg_hom_iff_of_ideal_subalgebra_lem A I ⟨x, hxA⟩).mp hx))

theorem alg_hom_mem_of_ideal_lem_7 {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem eq_zero_of_ideal_alg_hom_lem {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem mem_of_ideal_alg_hom_lem_6 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, idealDef_79 B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : aux_sym_7565 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ aux_sym_7565 B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule := by
  classical
  let aux_sym_7019 := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B aux_sym_7019 :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing aux_sym_7019 := Algebra.FiniteType.isNoetherianRing B aux_sym_7019
  let G : Submodule B aux_sym_7019 := (aux_sym_2433 B y m).comap aux_sym_7019.val.toLinearMap
  have h_step_17327 : G.map aux_sym_7019.val.toLinearMap = aux_sym_2433 B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, aux_mem_lem_396 ht⟩, ht, rfl⟩
  have h_step_41846 : G.FG := Submodule.fg_of_fg_map_injective aux_sym_7019.val.toLinearMap Subtype.val_injective
    (h_step_17327 ▸ aux_lem_32076 y m)
  obtain ⟨ν, Q, h_step_8187, h_step_21208, h_step_48140⟩ := aux_sym_5167.AuxStruct51.ideal_ring_hom_eq_zero_of_submodule_lem s G h_step_41846
  have : Module.Finite B (aux_sym_7019 ⧸ Q) := aux_sym_5167.AuxStruct51.of_ideal_ring_hom_lem_16 s h_step_8187
  let φ : G →ₗ[B] aux_sym_7019 ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h_step_48140 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := aux_sym_5167.AuxStruct51.submodule_mem_of_linear_map_ideal_lem φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', h_step_4642, h_step_43535, h_step_54394, h_step_17756⟩ := mem_of_ideal_lem_18 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (h_step_4642 c') (Subalgebra.pow_mem _ (aux_mem_lem_2352 y c c') m))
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
      exact mem_of_ideal_subalgebra_lem_3 _ _
        ((le_sup_left : aux_sym_7565 B y c₁ ≤ _) (Subalgebra.pow_mem _ (aux_mem_lem_2352 y c c₁) m)) (h_step_17756 c₁ c₂))
  let aux_sym_2157 : Ideal aux_sym_7019 := Q ⊔ (𝔪 ^ n).map (algebraMap B aux_sym_7019)
  have h_step_19999 : ∀ a ∈ aux_sym_2157, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := alg_hom_mem_of_ideal_lem_7 s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (h_step_21208 hq)]; exact Ideal.zero_mem _) hsx
  let σ : aux_sym_7019 ⧸ aux_sym_2157 →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ aux_sym_2157 ((Ideal.Quotient.mkₐ B 𝔪).comp s) h_step_19999
  have hσ : ∀ a, σ (Ideal.Quotient.mk aux_sym_2157 a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B aux_sym_7019) := by
      have : a = (a - algebraMap B aux_sym_7019 (s a)) + algebraMap B aux_sym_7019 (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup h_step_8187 (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have h_step_14704 : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (aux_sym_7019 ⧸ aux_sym_2157)), z = 0 := fun z hz =>
    eq_zero_of_ideal_alg_hom_lem (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : aux_sym_7019 := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have h_step_49167 : IsUnit (aux_sym_7019.val y₀) := (hy c₀).isUnit
  have aux_sym_8036 : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h_step_3701 : IsUnit (Ideal.Quotient.mkₐ B aux_sym_2157 y₀) := by
    obtain ⟨v, aux_sym_6589⟩ := Ideal.Quotient.exists_inv aux_sym_8036
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk aux_sym_2157 y₀ * algebraMap B (aux_sym_7019 ⧸ aux_sym_2157) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, aux_sym_6589, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk aux_sym_2157 y₀ * algebraMap B (aux_sym_7019 ⧸ aux_sym_2157) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let aux_sym_4889 : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ h_step_49167
  have h_step_49470 : ∀ a : aux_sym_7019, aux_sym_4889 (algebraMap aux_sym_7019 S a) = a := fun a => IsLocalization.Away.lift_eq y₀ h_step_49167 a
  have hfK : Function.Injective aux_sym_4889 := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (aux_sym_4889 : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change aux_sym_4889 (algebraMap aux_sym_7019 S a) = aux_sym_4889 (algebraMap aux_sym_7019 S a') at h
    rw [h_step_49470, h_step_49470] at h
    rw [Subtype.ext h]
  have h_step_50123 : aux_sym_4889 (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg aux_sym_4889 (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, h_step_49470] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : aux_sym_7565 B y c₀ ≤ aux_sym_4889.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap aux_sym_7019 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change aux_sym_4889 (algebraMap aux_sym_7019 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, h_step_49470, h_step_50123, div_eq_mul_inv])
  let h_step_36315 : S →ₐ[B] aux_sym_7019 ⧸ aux_sym_2157 := IsLocalization.Away.liftAlgHom y₀ h_step_3701
  have h_step_42992 : ∀ a : aux_sym_7019, h_step_36315 (algebraMap aux_sym_7019 S a) = Ideal.Quotient.mk aux_sym_2157 a := fun a =>
    IsLocalization.Away.lift_eq y₀ h_step_3701 a
  let ρ : aux_sym_7565 B y c₀ →ₐ[B] aux_sym_7019 ⧸ aux_sym_2157 :=
    h_step_36315.comp ((AlgEquiv.ofInjective aux_sym_4889 hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : aux_sym_7565 B y c₀) (a : aux_sym_7019) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk aux_sym_2157 y₀ ^ k = Ideal.Quotient.mk aux_sym_2157 a := by
    intro t a k h
    have hfz : aux_sym_4889 ((AlgEquiv.ofInjective aux_sym_4889 hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective aux_sym_4889 hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective aux_sym_4889 hfK).symm (Subalgebra.inclusion hle t) * algebraMap aux_sym_7019 S y₀ ^ k =
        algebraMap aux_sym_7019 S a := hfK (by rw [map_mul, map_pow, h_step_49470, h_step_49470, hfz]; exact h)
    have h3 := congrArg h_step_36315 h2
    rw [map_mul, map_pow, h_step_42992, h_step_42992] at h3
    exact h3
  have hP2 : ∀ t : aux_sym_7565 B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ aux_sym_8036 (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx h_step_17818 =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, h_step_17818]
    | mul x x' hx hx' ihx h_step_17818 =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, h_step_17818]
  let E : aux_sym_7565 B y c₀ := ⟨e' c₀, h_step_4642 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact h_step_14704 _ (alg_hom_mem_of_ideal_lem_7 ρ _ ((alg_hom_iff_of_ideal_subalgebra_lem _ _ (E * E - E)).mp (h_step_54394 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact eq_zero_of_ideal_alg_hom_lem (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (alg_hom_mem_of_ideal_lem_7 ψ 𝔪 ((alg_hom_iff_of_ideal_subalgebra_lem _ _ (E - ⟨e c₀, he c₀⟩)).mp (h_step_43535 c₀)))
  have h_step_54959 : b ∈ aux_sym_7019 := aux_mem_lem_396 hb
  let T : aux_sym_7565 B y c₀ := ⟨b / y c₀ ^ m, aux_mem_lem_1704 hb c₀⟩
  let aux_sym_7788 : aux_sym_7565 B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (aux_mem_lem_2352 y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - aux_sym_7788 ∈ (𝔪 ^ n).map (algebraMap B (aux_sym_7565 B y c₀)) :=
      (alg_hom_iff_of_ideal_subalgebra_lem _ _ (T - aux_sym_7788)).mp (hbt c₀)
    have h2 := h_step_14704 _ (alg_hom_mem_of_ideal_lem_7 ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk aux_sym_2157 ⟨b, h_step_54959⟩ = 0 := by
    rw [← hρ T ⟨b, h_step_54959⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have h_step_39553 : (⟨b, h_step_54959⟩ : aux_sym_7019) ∈ aux_sym_2157 := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, h_step_54959⟩ : aux_sym_7019) ∈ G := hb
  have h_step_17733 : φ ⟨⟨b, h_step_54959⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (aux_sym_7019 ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, h_step_14307⟩ := Submodule.mem_sup.mp h_step_39553
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B aux_sym_7019) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, h_step_54959⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, h_step_54959⟩ : aux_sym_7019) = Ideal.Quotient.mk Q x
      rw [← h_step_14307, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have aux_sym_4348 : b ∈ 𝔪 • aux_sym_2433 B y m := by
    have h1 := Submodule.mem_map_of_mem (f := aux_sym_7019.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ h_step_17733)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (mem_of_ideal_lem_57 𝔪 aux_sym_4348 c) hbc) (h_step_43535 c)

end aux_sym_5167.AuxNs256
