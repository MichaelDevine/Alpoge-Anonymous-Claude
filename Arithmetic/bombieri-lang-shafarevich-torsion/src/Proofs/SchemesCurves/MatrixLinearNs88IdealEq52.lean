module
public import Proofs.MatrixLinear.MatrixLinearNs88MatrixLinearMem
public import Proofs.SchemesCurves.PolynomialRingsNs260SchemesCurvesEq
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearIff
public import Proofs.SchemesCurves.PolynomialRingsNs260EulerSchemesCurvesMem

@[expose] public section

noncomputable section

namespace Arithmetic2.MatrixLinearNs88

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem ideal_eq_lem_52 {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) [𝔪.IsMaximal]
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) : ∃ ψ : artin_galois_eq_lem_7100 B y c₀ →ₐ[B] B ⧸ 𝔪,
      ∀ a, ψ ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
        Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let u : Algebra.adjoin B (Set.range y) := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  let wittSubspaceDef_750 : ι → Algebra.adjoin B (Set.range y) := fun a => ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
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
  have h_step_hyp_37600 : ∀ (a : Algebra.adjoin B (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin B (Set.range y)) : K) := by
    intro a v
    have core_arithmetic_eq_lem_15176 : ((v : Algebra.adjoin B (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff core_arithmetic_eq_lem_15176]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin B (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) x
    rw [h_step_hyp_37600, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · have : a = 0 := Subtype.ext hx
      simp [this]
    · exact absurd hx (hθ v).ne_zero
  have h_step_hyp_3008 : ∀ a, θ (IsLocalization.mk' (Localization.Away u) (wittSubspaceDef_750 a) u₁) = y a / y c₀ := fun a => by
    rw [h_step_hyp_37600]
  have hle : artin_galois_eq_lem_7100 B y c₀ ≤ θ.range := by
    rw [artin_galois_eq_lem_7100, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, h_step_hyp_3008 a⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)), fun a => ?_⟩
  have he : e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩) =
      IsLocalization.mk' (Localization.Away u) (wittSubspaceDef_750 a) u₁ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion, AlgEquiv.ofInjective_apply, e]
    rw [h_step_hyp_3008]
  show χ (e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩)) * _ = _
  rw [he]
  have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
    (g := (((Ideal.Quotient.mkₐ B 𝔪).comp s : _ →ₐ[B] B ⧸ 𝔪) : _ →+* B ⧸ 𝔪)) hχ (wittSubspaceDef_750 a)
    (χ (IsLocalization.mk' (Localization.Away u) (wittSubspaceDef_750 a) u₁)) u₁).1 rfl
  simpa [mul_comm] using this.symm

theorem schemes_curves_mem_of_ideal_lem_78 {A : Type*} [CommRing A] [Algebra B A] [IsNoetherianRing B]
    [Algebra.FiniteType B A] [Algebra.Smooth B A] (𝔪 : Ideal B) [𝔪.IsMaximal] (f : A) :
    ∃ e : A, e * e - e ∈ 𝔪.map (algebraMap B A) ∧
      (∀ a, a * f ∈ 𝔪.map (algebraMap B A) ↔ a * e - a ∈ 𝔪.map (algebraMap B A)) ∧
      ∀ ψ : A →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, f ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B A)) → ψ e = 1 := by
  let := Ideal.Quotient.field 𝔪
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  have : Algebra.Smooth (B ⧸ 𝔪) (A ⧸ 𝔪.map (algebraMap B A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).symm
  obtain ⟨ē, h_step_hyp_24926, h_submodule_eq_hyp_12⟩ := Arithmetic2.PolynomialRingsNs260.matrix_linear_iff_of_ideal_prime_lem
    (fun q _ => Arithmetic2.PolynomialRingsNs260.prime_prop_of_ideal_lem_4 (k := B ⧸ 𝔪) q)
    (Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective ē
  refine ⟨e, ?_, fun a => ?_, fun ψ hψ => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h_step_hyp_24926.eq, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
      sub_eq_zero]
    exact h_submodule_eq_hyp_12 _
  · have det_exists_lem_30 : ∀ a ∈ 𝔪.map (algebraMap B A), ψ a = 0 := by
      intro a ha
      have hle : 𝔪.map (algebraMap B A) ≤ RingHom.ker ψ := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact hle ha
    let ψ' : A ⧸ 𝔪.map (algebraMap B A) →+* B ⧸ 𝔪 := Ideal.Quotient.lift _ ψ.toRingHom det_exists_lem_30
    have hf : ∀ ν : ℕ, Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f ∈ RingHom.ker ψ' ^ ν := by
      intro ν
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔪.map (algebraMap B A))) (hψ ν)
      rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_pow] at h1
      refine Ideal.pow_right_mono ?_ ν h1
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [ψ', RingHom.mem_ker] using hx
    have : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime ψ'
    have := Arithmetic2.PolynomialRingsNs260.matrix_linear_mem_of_ideal_prime_lem_12 (RingHom.ker ψ') h_step_hyp_24926 h_submodule_eq_hyp_12 hf
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm

theorem submodule_mem_of_ideal_lem_6 {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) {m : ℕ} {b : K} {c c' : ι}
    {e e' : K} (matrix_linear_eq_zero_lem_1192 : e' ∈ artin_galois_eq_lem_7100 B y c')
    (h_submodule_eq_hyp_12 : ∀ a ∈ artin_galois_eq_lem_7100 B y c, a * (b / y c ^ m) ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule ↔
      a * e - a ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule)
    (hz : e' * (b / y c' ^ m) ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c').toSubmodule) :
    e' * e - e' ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule := by
  obtain ⟨t, ht⟩ : ∃ t, t = y c' / y c := ⟨_, rfl⟩
  have htc : t ∈ artin_galois_eq_lem_7100 B y c := ht ▸ submodule_abs_mem_lem_46 y c' c
  have hl : artin_galois_eq_lem_7100 B y c ≤ artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c' := le_sup_left
  have hr : artin_galois_eq_lem_7100 B y c' ≤ artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c' := le_sup_right
  have h1 : e' * (b / y c ^ m) ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule := by
    have : e' * (b / y c ^ m) = t ^ m * (e' * (b / y c' ^ m)) := by
      rw [ht, div_pow]
      field_simp [hy c, hy c']
    rw [this]
    exact submodule_mem_of_ideal_lem_8 _ 𝔪 (hl (pow_mem htc m)) (Submodule.smul_mono le_rfl hr hz)
  obtain ⟨N, hN⟩ := matrix_linear_mem_lem_390 hy (hr matrix_linear_eq_zero_lem_1192)
  rw [← ht] at hN
  have h2 := submodule_mem_of_ideal_lem_8 _ 𝔪 (hl (pow_mem htc N)) h1
  obtain ⟨N', hN'⟩ := submodule_mem_of_ideal_lem_16 hy 𝔪 h2
  rw [← ht] at hN'
  have h3 := (h_submodule_eq_hyp_12 _ (mul_mem (pow_mem htc N') hN)).1 (by
    rwa [show t ^ N' * (t ^ N * e') * (b / y c ^ m) = t ^ N' * (t ^ N * (e' * (b / y c ^ m))) by ring])
  have h4 : (y c / y c') ^ (N' + N) ∈ artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c' :=
    hr (pow_mem (submodule_abs_mem_lem_46 y c c') _)
  have h5 := submodule_mem_of_ideal_lem_8 _ 𝔪 h4 (Submodule.smul_mono le_rfl hl h3)
  have hinv : (y c / y c') ^ (N' + N) * t ^ (N' + N) = 1 := by
    rw [ht, ← mul_pow, div_mul_div_cancel₀ (hy c'), div_self (hy c), one_pow]
  convert h5 using 1
  linear_combination (-(e' * e - e')) * hinv

theorem schemes_curves_prop_of_ideal_lem_120 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, IsSubmoduleIdealExistsPred B y (𝔪 ^ n) m) (hi : IsIdealSubmoduleIdealMemPred B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : artin_galois_eq_lem_7100 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, submodule_abs_mem_lem_46 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    {b : K} (hb : b ∈ abs_exists_lem_108 B y m)
    (h : ∀ n : ℕ, (⟨b / y c₀ ^ m, matrix_linear_mem_lem_1736 hb c₀⟩ : artin_galois_eq_lem_7100 B y c₀) ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B _)) :
    b ∈ 𝔪 • abs_exists_lem_108 B y m := by
  classical
  have hG : ∀ c, ∃ e : artin_galois_eq_lem_7100 B y c, e * e - e ∈ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c)) ∧
      (∀ a, a * ⟨b / y c ^ m, matrix_linear_mem_lem_1736 hb c⟩ ∈ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c)) ↔
        a * e - a ∈ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c))) ∧
      ∀ ψ : artin_galois_eq_lem_7100 B y c →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, (⟨b / y c ^ m, matrix_linear_mem_lem_1736 hb c⟩ : artin_galois_eq_lem_7100 B y c) ∈
        RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c))) → ψ e = 1 := fun c => by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 c
    exact schemes_curves_mem_of_ideal_lem_78 𝔪 _
  choose e he1 matrix_linear_eq_lem_6442 h_eq_hyp_1590 using hG
  have h_mem_hyp_1678 : ∀ c, ∀ a ∈ artin_galois_eq_lem_7100 B y c, a * (b / y c ^ m) ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule ↔
      a * e c - a ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule := by
    intro c a ha
    have := matrix_linear_eq_lem_6442 c ⟨a, ha⟩
    rw [← submodule_iff_of_ideal_lem, ← submodule_iff_of_ideal_lem] at this
    simpa using this
  have h_step_hyp_5986 : ∀ c, (e c : K) * e c - e c ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c).toSubmodule := fun c => by
    simpa using (submodule_iff_of_ideal_lem _ 𝔪 _).2 (he1 c)
  have val_fld_1804 : ∀ c c', (e c' : K) * e c - e c' ∈ 𝔪 • (artin_galois_eq_lem_7100 B y c ⊔ artin_galois_eq_lem_7100 B y c').toSubmodule :=
    fun c c' => submodule_mem_of_ideal_lem_6 hy 𝔪 (e c').2 (h_mem_hyp_1678 c) ((h_mem_hyp_1678 c' _ (e c').2).2 (h_step_hyp_5986 c'))
  have hE := matrix_linear_prop_of_ideal_lem_44 hy 𝔪 hs s c₀ ψ h₀ hψ (fun c => 1 - (e c : K))
    (fun c => sub_mem (one_mem _) (e c).2)
    (fun c => by
      convert h_step_hyp_5986 c using 1
      ring)
    (fun c c' => by
      have h1 := val_fld_1804 c c'
      have h2 := val_fld_1804 c' c
      rw [sup_comm] at h2
      convert sub_mem h2 h1 using 1
      ring)
    (by
      have : (⟨1 - (e c₀ : K), sub_mem (one_mem _) (e c₀).2⟩ : artin_galois_eq_lem_7100 B y c₀) = 1 - e c₀ := rfl
      rw [this, map_sub, map_one, h_eq_hyp_1590 c₀ ψ h, sub_self])
  refine hi b hb fun c => ?_
  have := (h_mem_hyp_1678 c 1 (one_mem _)).2 (by
    convert neg_mem (hE c) using 1
    ring)
  simpa using this

theorem schemes_curves_eq_zero_of_ideal_submodule_lem {A : Type*} [CommRing A] [Algebra B A] (𝔪 : Ideal B) {ω : Ω[A⁄B]}
    (hω : ω ∈ 𝔪 • (⊤ : Submodule B Ω[A⁄B])) :
    KaehlerDifferential.map B (B ⧸ 𝔪) A (A ⧸ 𝔪.map (algebraMap B A)) ω = 0 := by
  refine Submodule.smul_induction_on hω (fun x hx ω _ => ?_) (fun ω₁ ω₂ h₁ h₂ => by
    rw [map_add, h₁, h₂, add_zero])
  rw [← algebraMap_smul A x ω, map_smul,
    ← algebraMap_smul (A ⧸ 𝔪.map (algebraMap B A)) (algebraMap B A x),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), zero_smul]

theorem schemes_curves_prop_of_ideal_submodule_lem_2 [Algebra ℚ B] [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, IsSubmoduleIdealExistsPred B y (𝔪 ^ n) m) (hi : IsIdealSubmoduleIdealMemPred B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) {b : K} (hb : b ∈ abs_exists_lem_108 B y m)
    (h : KaehlerDifferential.D B (artin_galois_eq_lem_7100 B y c₀) ⟨b / y c₀ ^ m, matrix_linear_mem_lem_1736 hb c₀⟩ ∈
      𝔪 • (⊤ : Submodule B Ω[artin_galois_eq_lem_7100 B y c₀⁄B])) :
    ∃ r : B, b - r • y c₀ ^ m ∈ 𝔪 • abs_exists_lem_108 B y m := by
  classical
  let := Ideal.Quotient.field 𝔪
  have : CharZero (B ⧸ 𝔪) := algebraRat.charZero _
  obtain ⟨ψ, hψ⟩ := ideal_eq_lem_52 hy 𝔪 s c₀ h₀
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ ⟨b / y c₀ ^ m, matrix_linear_mem_lem_1736 hb c₀⟩)
  refine ⟨r, ?_⟩
  have hb' : b - r • y c₀ ^ m ∈ abs_exists_lem_108 B y m := sub_mem hb (Submodule.smul_mem _ r (submodule_mem_lem_34 y c₀ m))
  refine schemes_curves_prop_of_ideal_lem_120 hy polynomial_rings_eq_of_mvpoly_poly_lem_560 𝔪 hs hi s c₀ ψ h₀ hψ hb' fun n => ?_
  have : Algebra.Smooth B (artin_galois_eq_lem_7100 B y c₀) := polynomial_rings_eq_of_mvpoly_poly_lem_560 c₀
  have : Algebra.Smooth (B ⧸ 𝔪) (artin_galois_eq_lem_7100 B y c₀ ⧸ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀))) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (artin_galois_eq_lem_7100 B y c₀) 𝔪).symm
  have det_exists_lem_30 : ∀ a ∈ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)), ψ a = 0 := by
    intro a ha
    have hle : 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)) ≤ RingHom.ker ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact hle ha
  let ψ' : artin_galois_eq_lem_7100 B y c₀ ⧸ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)) →ₐ[B ⧸ 𝔪] B ⧸ 𝔪 :=
    AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Ideal.Quotient.liftₐ (𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀))) ψ det_exists_lem_30)
  have hψ' : ∀ a, ψ' (Ideal.Quotient.mk _ a) = ψ a := fun a => rfl
  have hD : KaehlerDifferential.D (B ⧸ 𝔪) (artin_galois_eq_lem_7100 B y c₀ ⧸ 𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)))
      (Ideal.Quotient.mk _ ⟨b / y c₀ ^ m, matrix_linear_mem_lem_1736 hb c₀⟩) = 0 := by
    rw [← schemes_curves_eq_zero_of_ideal_submodule_lem 𝔪 h, KaehlerDifferential.map_D]
    rfl
  have hE := Arithmetic2.PolynomialRingsNs260.schemes_curves_mem_lem_162 ψ' hD n
  rw [hψ', ← hr, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_sub] at hE
  have hle : RingHom.ker ψ' ^ n ≤ (RingHom.ker ψ ^ n).map (Ideal.Quotient.mk (𝔪.map (algebraMap B (artin_galois_eq_lem_7100 B y c₀)))) := by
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

end Arithmetic2.MatrixLinearNs88
