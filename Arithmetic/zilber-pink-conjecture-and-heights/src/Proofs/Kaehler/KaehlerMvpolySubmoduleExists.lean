module
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapMem4
public import Proofs.MvPolynomial.MvpolyPolyIdealEqZero2
public import Proofs.Submodule.SubmoduleLinearMapIdealIff
public import Proofs.Derivation.DerivationKaehlerSubmoduleMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs256

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem ideal_alg_hom_exists_lem {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) [𝔪.IsMaximal]
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) : ∃ ψ : aux_sym_7565 B y c₀ →ₐ[B] B ⧸ 𝔪,
      ∀ a, ψ ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
        Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let u : Algebra.adjoin B (Set.range y) := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  let aux_sym_7712 : ι → Algebra.adjoin B (Set.range y) := fun a => ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  have hθ : ∀ x : Submonoid.powers u, IsUnit ((Algebra.adjoin B (Set.range y)).val (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c₀]
  have hχ : ∀ x : Submonoid.powers u, IsUnit (((Ideal.Quotient.mkₐ B 𝔪).comp s) (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr ?_)
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  let θ : Localization.Away u →ₐ[B] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →ₐ[B] B ⧸ 𝔪 := IsLocalization.liftAlgHom hχ
  have h_step_33198 : ∀ (a : Algebra.adjoin B (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin B (Set.range y)) : K) := by
    intro a v
    have aux_sym_6589 : ((v : Algebra.adjoin B (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff aux_sym_6589]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin B (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) x
    rw [h_step_33198, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · have : a = 0 := Subtype.ext hx
      simp [this]
    · exact absurd hx (hθ v).ne_zero
  have h_step_2607 : ∀ a, θ (IsLocalization.mk' (Localization.Away u) (aux_sym_7712 a) u₁) = y a / y c₀ := fun a => by
    rw [h_step_33198]
  have hle : aux_sym_7565 B y c₀ ≤ θ.range := by
    rw [aux_sym_7565, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, h_step_2607 a⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)), fun a => ?_⟩
  have he : e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩) =
      IsLocalization.mk' (Localization.Away u) (aux_sym_7712 a) u₁ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion, AlgEquiv.ofInjective_apply, e]
    rw [h_step_2607]
  show χ (e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩)) * _ = _
  rw [he]
  have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
    (g := (((Ideal.Quotient.mkₐ B 𝔪).comp s : _ →ₐ[B] B ⧸ 𝔪) : _ →+* B ⧸ 𝔪)) hχ (aux_sym_7712 a)
    (χ (IsLocalization.mk' (Localization.Away u) (aux_sym_7712 a) u₁)) u₁).1 rfl
  simpa [mul_comm] using this.symm

theorem ring_hom_alg_hom_iff_of_ideal_lem {A : Type*} [CommRing A] [Algebra B A] [IsNoetherianRing B]
    [Algebra.FiniteType B A] [Algebra.Smooth B A] (𝔪 : Ideal B) [𝔪.IsMaximal] (f : A) :
    ∃ e : A, e * e - e ∈ 𝔪.map (algebraMap B A) ∧
      (∀ a, a * f ∈ 𝔪.map (algebraMap B A) ↔ a * e - a ∈ 𝔪.map (algebraMap B A)) ∧
      ∀ ψ : A →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, f ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B A)) → ψ e = 1 := by
  let := Ideal.Quotient.field 𝔪
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  have : Algebra.Smooth (B ⧸ 𝔪) (A ⧸ 𝔪.map (algebraMap B A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).symm
  obtain ⟨ē, h_step_22069, h_step_35436⟩ := aux_sym_5167.AuxStruct51.iff_of_ideal_localization_lem
    (fun q _ => aux_sym_5167.AuxStruct51.localization_of_ideal_lem (k := B ⧸ 𝔪) q)
    (Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective ē
  refine ⟨e, ?_, fun a => ?_, fun ψ hψ => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h_step_22069.eq, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
      sub_eq_zero]
    exact h_step_35436 _
  · have aux_sym_5181 : ∀ a ∈ 𝔪.map (algebraMap B A), ψ a = 0 := by
      intro a ha
      have hle : 𝔪.map (algebraMap B A) ≤ RingHom.ker ψ := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact hle ha
    let ψ' : A ⧸ 𝔪.map (algebraMap B A) →+* B ⧸ 𝔪 := Ideal.Quotient.lift _ ψ.toRingHom aux_sym_5181
    have hf : ∀ ν : ℕ, Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f ∈ RingHom.ker ψ' ^ ν := by
      intro ν
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔪.map (algebraMap B A))) (hψ ν)
      rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_pow] at h1
      refine Ideal.pow_right_mono ?_ ν h1
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [ψ', RingHom.mem_ker] using hx
    have : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime ψ'
    have := aux_sym_5167.AuxStruct51.mem_of_ideal_lem_71 (RingHom.ker ψ') h_step_22069 h_step_35436 hf
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm

theorem mem_of_ideal_lem_30 {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) {m : ℕ} {b : K} {c c' : ι}
    {e e' : K} (aux_sym_7719 : e' ∈ aux_sym_7565 B y c')
    (h_step_35436 : ∀ a ∈ aux_sym_7565 B y c, a * (b / y c ^ m) ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule ↔
      a * e - a ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule)
    (hz : e' * (b / y c' ^ m) ∈ 𝔪 • (aux_sym_7565 B y c').toSubmodule) :
    e' * e - e' ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule := by
  obtain ⟨t, ht⟩ : ∃ t, t = y c' / y c := ⟨_, rfl⟩
  have htc : t ∈ aux_sym_7565 B y c := ht ▸ aux_mem_lem_2352 y c' c
  have hl : aux_sym_7565 B y c ≤ aux_sym_7565 B y c ⊔ aux_sym_7565 B y c' := le_sup_left
  have hr : aux_sym_7565 B y c' ≤ aux_sym_7565 B y c ⊔ aux_sym_7565 B y c' := le_sup_right
  have h1 : e' * (b / y c ^ m) ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule := by
    have : e' * (b / y c ^ m) = t ^ m * (e' * (b / y c' ^ m)) := by
      rw [ht, div_pow]
      field_simp [hy c, hy c']
    rw [this]
    exact mem_of_ideal_subalgebra_lem_3 _ 𝔪 (hl (pow_mem htc m)) (Submodule.smul_mono le_rfl hr hz)
  obtain ⟨N, hN⟩ := aux_mem_lem_407 hy (hr aux_sym_7719)
  rw [← ht] at hN
  have h2 := mem_of_ideal_subalgebra_lem_3 _ 𝔪 (hl (pow_mem htc N)) h1
  obtain ⟨N', hN'⟩ := mem_of_ideal_lem_65 hy 𝔪 h2
  rw [← ht] at hN'
  have h3 := (h_step_35436 _ (mul_mem (pow_mem htc N') hN)).1 (by
    rwa [show t ^ N' * (t ^ N * e') * (b / y c ^ m) = t ^ N' * (t ^ N * (e' * (b / y c ^ m))) by ring])
  have h4 : (y c / y c') ^ (N' + N) ∈ aux_sym_7565 B y c ⊔ aux_sym_7565 B y c' :=
    hr (pow_mem (aux_mem_lem_2352 y c c') _)
  have h5 := mem_of_ideal_subalgebra_lem_3 _ 𝔪 h4 (Submodule.smul_mono le_rfl hl h3)
  have hinv : (y c / y c') ^ (N' + N) * t ^ (N' + N) = 1 := by
    rw [ht, ← mul_pow, div_mul_div_cancel₀ (hy c'), div_self (hy c), one_pow]
  convert h5 using 1
  linear_combination (-(e' * e - e')) * hinv

theorem mem_of_ideal_ring_hom_lem_6 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (aux_sym_4595 : ∀ c, Algebra.Smooth B (aux_sym_7565 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, idealDef_79 B y (𝔪 ^ n) m) (hi : idealDef_75 B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : aux_sym_7565 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, aux_mem_lem_2352 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    {b : K} (hb : b ∈ aux_sym_2433 B y m)
    (h : ∀ n : ℕ, (⟨b / y c₀ ^ m, aux_mem_lem_1704 hb c₀⟩ : aux_sym_7565 B y c₀) ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B _)) :
    b ∈ 𝔪 • aux_sym_2433 B y m := by
  classical
  have hG : ∀ c, ∃ e : aux_sym_7565 B y c, e * e - e ∈ 𝔪.map (algebraMap B (aux_sym_7565 B y c)) ∧
      (∀ a, a * ⟨b / y c ^ m, aux_mem_lem_1704 hb c⟩ ∈ 𝔪.map (algebraMap B (aux_sym_7565 B y c)) ↔
        a * e - a ∈ 𝔪.map (algebraMap B (aux_sym_7565 B y c))) ∧
      ∀ ψ : aux_sym_7565 B y c →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, (⟨b / y c ^ m, aux_mem_lem_1704 hb c⟩ : aux_sym_7565 B y c) ∈
        RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B (aux_sym_7565 B y c))) → ψ e = 1 := fun c => by
    have := aux_sym_4595 c
    exact ring_hom_alg_hom_iff_of_ideal_lem 𝔪 _
  choose e he1 aux_sym_5187 h_step_9279 using hG
  have h_step_20862 : ∀ c, ∀ a ∈ aux_sym_7565 B y c, a * (b / y c ^ m) ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule ↔
      a * e c - a ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule := by
    intro c a ha
    have := aux_sym_5187 c ⟨a, ha⟩
    rw [← alg_hom_iff_of_ideal_subalgebra_lem, ← alg_hom_iff_of_ideal_subalgebra_lem] at this
    simpa using this
  have h_step_5236 : ∀ c, (e c : K) * e c - e c ∈ 𝔪 • (aux_sym_7565 B y c).toSubmodule := fun c => by
    simpa using (alg_hom_iff_of_ideal_subalgebra_lem _ 𝔪 _).2 (he1 c)
  have aux_sym_3171 : ∀ c c', (e c' : K) * e c - e c' ∈ 𝔪 • (aux_sym_7565 B y c ⊔ aux_sym_7565 B y c').toSubmodule :=
    fun c c' => mem_of_ideal_lem_30 hy 𝔪 (e c').2 (h_step_20862 c) ((h_step_20862 c' _ (e c').2).2 (h_step_5236 c'))
  have hE := mem_of_ideal_alg_hom_lem_6 hy 𝔪 hs s c₀ ψ h₀ hψ (fun c => 1 - (e c : K))
    (fun c => sub_mem (one_mem _) (e c).2)
    (fun c => by
      convert h_step_5236 c using 1
      ring)
    (fun c c' => by
      have h1 := aux_sym_3171 c c'
      have h2 := aux_sym_3171 c' c
      rw [sup_comm] at h2
      convert sub_mem h2 h1 using 1
      ring)
    (by
      have : (⟨1 - (e c₀ : K), sub_mem (one_mem _) (e c₀).2⟩ : aux_sym_7565 B y c₀) = 1 - e c₀ := rfl
      rw [this, map_sub, map_one, h_step_9279 c₀ ψ h, sub_self])
  refine hi b hb fun c => ?_
  have := (h_step_20862 c 1 (one_mem _)).2 (by
    convert neg_mem (hE c) using 1
    ring)
  simpa using this

theorem kaehler_alg_hom_eq_zero_of_submodule_lem {A : Type*} [CommRing A] [Algebra B A] (𝔪 : Ideal B) {ω : Ω[A⁄B]}
    (hω : ω ∈ 𝔪 • (⊤ : Submodule B Ω[A⁄B])) :
    KaehlerDifferential.map B (B ⧸ 𝔪) A (A ⧸ 𝔪.map (algebraMap B A)) ω = 0 := by
  refine Submodule.smul_induction_on hω (fun x hx ω _ => ?_) (fun ω₁ ω₂ h₁ h₂ => by
    rw [map_add, h₁, h₂, add_zero])
  rw [← algebraMap_smul A x ω, map_smul,
    ← algebraMap_smul (A ⧸ 𝔪.map (algebraMap B A)) (algebraMap B A x),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), zero_smul]

theorem mem_of_kaehler_submodule_lem [Algebra ℚ B] [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (aux_sym_4595 : ∀ c, Algebra.Smooth B (aux_sym_7565 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, idealDef_79 B y (𝔪 ^ n) m) (hi : idealDef_75 B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) {b : K} (hb : b ∈ aux_sym_2433 B y m)
    (h : KaehlerDifferential.D B (aux_sym_7565 B y c₀) ⟨b / y c₀ ^ m, aux_mem_lem_1704 hb c₀⟩ ∈
      𝔪 • (⊤ : Submodule B Ω[aux_sym_7565 B y c₀⁄B])) :
    ∃ r : B, b - r • y c₀ ^ m ∈ 𝔪 • aux_sym_2433 B y m := by
  classical
  let := Ideal.Quotient.field 𝔪
  have : CharZero (B ⧸ 𝔪) := algebraRat.charZero _
  obtain ⟨ψ, hψ⟩ := ideal_alg_hom_exists_lem hy 𝔪 s c₀ h₀
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ ⟨b / y c₀ ^ m, aux_mem_lem_1704 hb c₀⟩)
  refine ⟨r, ?_⟩
  have hb' : b - r • y c₀ ^ m ∈ aux_sym_2433 B y m := sub_mem hb (Submodule.smul_mem _ r (aux_mem_lem_235 y c₀ m))
  refine mem_of_ideal_ring_hom_lem_6 hy aux_sym_4595 𝔪 hs hi s c₀ ψ h₀ hψ hb' fun n => ?_
  have : Algebra.Smooth B (aux_sym_7565 B y c₀) := aux_sym_4595 c₀
  have : Algebra.Smooth (B ⧸ 𝔪) (aux_sym_7565 B y c₀ ⧸ 𝔪.map (algebraMap B (aux_sym_7565 B y c₀))) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (aux_sym_7565 B y c₀) 𝔪).symm
  have aux_sym_5181 : ∀ a ∈ 𝔪.map (algebraMap B (aux_sym_7565 B y c₀)), ψ a = 0 := by
    intro a ha
    have hle : 𝔪.map (algebraMap B (aux_sym_7565 B y c₀)) ≤ RingHom.ker ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact hle ha
  let ψ' : aux_sym_7565 B y c₀ ⧸ 𝔪.map (algebraMap B (aux_sym_7565 B y c₀)) →ₐ[B ⧸ 𝔪] B ⧸ 𝔪 :=
    AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Ideal.Quotient.liftₐ (𝔪.map (algebraMap B (aux_sym_7565 B y c₀))) ψ aux_sym_5181)
  have hψ' : ∀ a, ψ' (Ideal.Quotient.mk _ a) = ψ a := fun a => rfl
  have hD : KaehlerDifferential.D (B ⧸ 𝔪) (aux_sym_7565 B y c₀ ⧸ 𝔪.map (algebraMap B (aux_sym_7565 B y c₀)))
      (Ideal.Quotient.mk _ ⟨b / y c₀ ^ m, aux_mem_lem_1704 hb c₀⟩) = 0 := by
    rw [← kaehler_alg_hom_eq_zero_of_submodule_lem 𝔪 h, KaehlerDifferential.map_D]
    rfl
  have hE := aux_sym_5167.AuxStruct51.ring_hom_alg_hom_mem_of_kaehler_lem ψ' hD n
  rw [hψ', ← hr, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_sub] at hE
  have hle : RingHom.ker ψ' ^ n ≤ (RingHom.ker ψ ^ n).map (Ideal.Quotient.mk (𝔪.map (algebraMap B (aux_sym_7565 B y c₀)))) := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono (fun q hq => ?_) n
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.mem_map_of_mem _ (by rwa [RingHom.mem_ker, ← hψ'])
  have hmem := hle hE
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hmem
  convert hmem using 1
  apply Subtype.ext
  have hc : y c₀ ^ m ≠ 0 := pow_ne_zero _ (hy c₀)
  simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Algebra.smul_def]
  field_simp

end aux_sym_5167.AuxNs256
