import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5929

open IsLocalRing

theorem eq_zero_of_ideal_lem_5 {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.FormallyUnramified k R] (Q : Ideal R) [Q.IsPrime] {x : R} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x = 0 := by
  have := Algebra.FormallyUnramified.finite_of_free k (Localization.AtPrime Q)
  have hF : IsField (Localization.AtPrime Q) :=
    have := IsArtinianRing.of_finite k (Localization.AtPrime Q)
    have := Algebra.FormallyUnramified.isReduced_of_field k (Localization.AtPrime Q)
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  have h0 : algebraMap R (Localization.AtPrime Q) x = 0 := by
    have hm : algebraMap R (Localization.AtPrime Q) x ∈
        maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [isField_iff_maximalIdeal_eq.mp hF] at hm
    simpa using hm
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp h0
  exact ⟨m, hm, hm'⟩

theorem aux_decl_178 {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (J : Ideal B) [Algebra.FormallyUnramified O (B ⧸ J)]
    (Q : Ideal B) [Q.IsPrime] {x : B} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
  by_cases hI : J ⊔ (maximalIdeal O).map (algebraMap O B) ≤ Q
  · let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
    let S := B ⧸ J
    let R := S ⧸ (maximalIdeal O).map (algebraMap O S)
    let φ : B →+* R := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)
    have hφ : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have aux_sym_5181 : ∀ y, φ y = 0 ↔ y ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
      intro y
      show Ideal.Quotient.mk _ (Ideal.Quotient.mk J y) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : (maximalIdeal O).map (algebraMap O S) =
          ((maximalIdeal O).map (algebraMap O B)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_map]; rfl
      rw [this, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    have hk : RingHom.ker φ ≤ Q := fun y hy => hI ((aux_sym_5181 y).mp hy)
    have : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hk
    have : Algebra.FiniteType O R := Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ O _).comp (Ideal.Quotient.mkₐ O J))
      ((Ideal.Quotient.mkₐ_surjective O _).comp (Ideal.Quotient.mkₐ_surjective O J))
    have : Algebra.FiniteType (O ⧸ maximalIdeal O) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType O _ R
    obtain ⟨t', ht', h0⟩ := eq_zero_of_ideal_lem_5 (k := O ⧸ maximalIdeal O) (Q.map φ)
      (Ideal.mem_map_of_mem φ hx)
    obtain ⟨t, rfl⟩ := hφ t'
    refine ⟨t, fun h => ht' (Ideal.mem_map_of_mem φ h), (aux_sym_5181 _).mp ?_⟩
    rw [map_mul, h0]
  · obtain ⟨t, h_step_16759, h_step_19783⟩ := Set.not_subset.mp hI
    exact ⟨t, h_step_19783, Ideal.mul_mem_right x _ h_step_16759⟩

theorem aux_eq_lem_2765 {K : Type} [Field K] {P : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ P)
    (h2 : x⁻¹ ∈ P) : P.valuation x = 1 := by
  have a1 := (P.valuation_le_one_iff x).mpr h1
  have a2 := (P.valuation_le_one_iff x⁻¹).mpr h2
  refine le_antisymm a1 (not_lt.mp fun h => ?_)
  have e : P.valuation x * P.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h3 : P.valuation x * P.valuation x⁻¹ ≤ P.valuation x :=
    mul_le_of_le_one_right zero_le a2
  rw [e] at h3
  exact absurd h (not_lt.mpr h3)

theorem aux_sym_6165 {K : Type} [Field K] {P : ValuationSubring K} {x y : K} (hx : x ∈ P)
    (hy : P.valuation y < 1) : P.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((P.valuation_le_one_iff x).mpr hx)) hy

theorem alg_hom_eq_lem_199 (M : AuxNs400) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0) :
    P.valuation (algebraMap M.O M.K e) = 1 := by
  have aux_sym_7719 : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  refine aux_eq_lem_2765 ((map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr aux_sym_7719) (hP _) ?_
  rw [← map_inv₀]; exact hP _

def idealSubalgebraDef_4 {M : AuxNs400} (P : ValuationSubring M.K) (A : Subalgebra M.O M.K)
    (h_step_14678 : (A : Set M.K) ⊆ P) : Ideal A where
  carrier := {x | P.valuation x.1 < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    show P.valuation (x.1 + y.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show P.valuation (c.1 * x.1) < 1
    exact aux_sym_6165 (h_step_14678 c.2) hx

def idealSubalgebraDef_2 {M : AuxNs400} {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : aux_decl_578 Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) : Ideal B where
  carrier := {x | Q.valuation (Γ.ρ ⟨x.1, hA.le (hBA x.2)⟩) < 1}
  zero_mem' := by
    show Q.valuation (Γ.ρ 0) < 1
    simp
  add_mem' {x y} hx hy := by
    show Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ + ⟨y.1, hA.le (hBA y.2)⟩)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Q.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show Q.valuation (Γ.ρ (⟨c.1, hA.le (hBA c.2)⟩ * ⟨x.1, hA.le (hBA x.2)⟩)) < 1
    rw [map_mul]
    have : Γ.ρ ⟨c.1, hA.le (hBA c.2)⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]; exact ⟨_, hBA c.2, rfl⟩
    exact aux_sym_6165 this hx

theorem le_of_subalgebra_lem_5 {M : AuxNs400} {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : aux_decl_578 Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Q.valuation (Γ.ρ f) ≤ 1 := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact (Q.valuation_le_one_iff _).mpr this

instance h_step_21354 {M : AuxNs400} {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) :
    (idealSubalgebraDef_2 hA B hBA).IsPrime where
  ne_top' h := by
    have : (1 : B) ∈ idealSubalgebraDef_2 hA B hBA := h ▸ Submodule.mem_top
    change Q.valuation (Γ.ρ 1) < 1 at this
    simp at this
  mem_or_mem' {x y} h := by
    change Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ * ⟨y.1, hA.le (hBA y.2)⟩)) < 1 at h
    rw [map_mul, map_mul] at h
    by_contra hc
    push Not at hc
    have hx := le_antisymm (le_of_subalgebra_lem_5 hA _ (hBA x.2)) (not_lt.mp hc.1)
    have hy := le_antisymm (le_of_subalgebra_lem_5 hA _ (hBA y.2)) (not_lt.mp hc.2)
    change Q.valuation (Γ.ρ ⟨x.1, _⟩) = 1 at hx
    change Q.valuation (Γ.ρ ⟨y.1, _⟩) = 1 at hy
    rw [hx, hy, one_mul] at h
    exact lt_irrefl _ h

theorem aux_mem_lem_2128 {M : AuxNs400} {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : aux_decl_578 Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Γ.ρ f ∈ Q := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact this

theorem aux_lem_287 (M : AuxNs400) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0)
    {x : M.K} (hx : e • x ∈ P) : x ∈ P := by
  have aux_sym_7719 : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  have h1 : (algebraMap M.O M.K e)⁻¹ ∈ P := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]; exact hP _
  have h2 : algebraMap M.O M.K e ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr aux_sym_7719
  have : x = (algebraMap M.O M.K e)⁻¹ * (e • x) := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [this]; exact P.mul_mem _ _ h1 hx

theorem aux_lem_13 (b : AuxStruct230) {M : AuxNs400} {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.aux_sym_10633) (h_step_54585 : c.1 ≤ A)
    (hloc : ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1)
    (J : Ideal c.1) (h_step_8379 : Algebra.FormallyUnramified M.O (c.1 ⧸ J)) {ϖ : M.O}
    (hm : maximalIdeal M.O = Ideal.span {ϖ}) (f : Γ.V) (hfA : f.1 ∈ A)
    (hf : Q.valuation (Γ.ρ f) < 1) :
    ∃ a ∈ A, ∃ u ∈ A, ∃ j ∈ J, f.1 = ϖ • a + u * (j : M.K) := by
  have hft : Algebra.FiniteType M.O c.1 :=
    (b.aux_sym_10571 M.O M.K c.1 c.2 (M.atlas.aux_sym_7565 c hc)).2.2.1
  obtain ⟨s, hs, hs0, h_step_32981, aux_sym_9274⟩ := hloc f.1 hfA
  have hx : (⟨s * f.1, aux_sym_9274⟩ : c.1) ∈ idealSubalgebraDef_2 hA c.1 h_step_54585 := by
    show Q.valuation (Γ.ρ ⟨s * f.1, hA.le (h_step_54585 aux_sym_9274)⟩) < 1
    have : (⟨s * f.1, hA.le (h_step_54585 aux_sym_9274)⟩ : Γ.V) = ⟨s, hA.le (h_step_54585 hs)⟩ * f := rfl
    rw [this, map_mul]
    exact aux_sym_6165 (aux_mem_lem_2128 hA _ (h_step_54585 hs)) hf
  obtain ⟨t, h_step_19783, htx⟩ := aux_decl_178 (O := M.O) J (idealSubalgebraDef_2 hA c.1 h_step_54585) hx
  rw [hm, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at htx
  obtain ⟨y, hy, z, hz, hyz⟩ := htx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have aux_sym_799 : Q.valuation (Γ.ρ ⟨t.1, hA.le (h_step_54585 t.2)⟩) = 1 :=
    le_antisymm (le_of_subalgebra_lem_5 hA _ (h_step_54585 t.2)) (not_lt.mp h_step_19783)
  have h_step_7440 : t.1⁻¹ ∈ A := hA.unit _ (h_step_54585 t.2) aux_sym_799
  have aux_sym_9449 : t.1 ≠ 0 := by
    intro h
    have : (⟨t.1, hA.le (h_step_54585 t.2)⟩ : Γ.V) = 0 := Subtype.ext h
    rw [this, map_zero, map_zero] at aux_sym_799
    exact zero_ne_one aux_sym_799
  refine ⟨(t.1⁻¹ * s⁻¹) * a.1, A.mul_mem (A.mul_mem h_step_7440 h_step_32981) (h_step_54585 a.2), t.1⁻¹ * s⁻¹,
    A.mul_mem h_step_7440 h_step_32981, y, hy, ?_⟩
  have e := congrArg Subtype.val hyz
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at e
  rw [Algebra.smul_def]
  field_simp
  linear_combination -e

theorem aux_decl_21 (b : AuxStruct230) : auxDef_6555 := by
  intro M Γ Q A T hA hT h_step_13802 P hP h_step_14678
  obtain ⟨c, hc, h_step_54585, hloc⟩ := hA.aux_sym_7565
  obtain ⟨J, aux_sym_5952, h_step_8379⟩ := hT c hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h_step_47700 : ϖ ≠ 0 := hϖ.ne_zero
  have hJP : ∀ P' ∈ T, (A : Set M.K) ⊆ P' → ∀ j ∈ J, P'.valuation (j : M.K) < 1 :=
    fun P' hP' h_step_2618 j hj => aux_sym_5952 j hj P' hP' (fun x hx => h_step_2618 (h_step_54585 hx))
  have h_step_48118 : ∀ P₁ ∈ T, ∀ h_step_32554 : (A : Set M.K) ⊆ P₁,
      idealSubalgebraDef_4 P₁ A h_step_32554 ≤ J.map (Subalgebra.inclusion h_step_54585) := by
    intro P₁ hP₁ h_step_32554
    have h_step_16721 : IsNoetherianRing A := hA.noetherian
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span {algebraMap M.O A ϖ}) (IsNoetherian.noetherian _) ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
      intro y
      set z : A := algebraMap M.O A ϖ * y + 1
      have hz : (⟨z.1, hA.le z.2⟩ : Γ.V) = ⟨algebraMap M.O M.K ϖ, Γ.base ϖ⟩ *
          ⟨y.1, hA.le y.2⟩ + 1 := rfl
      have hres : residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).mpr (hm ▸ Ideal.mem_span_singleton_self ϖ)
      have hρ : Γ.ρ ⟨z.1, hA.le z.2⟩ = 1 := by
        rw [hz, map_add, map_mul, Γ.const, hres, map_zero, zero_mul, zero_add, map_one]
      have aux_sym_6589 : Q.valuation (Γ.ρ ⟨z.1, hA.le z.2⟩) = 1 := by rw [hρ, map_one]
      have hinv : z.1⁻¹ ∈ A := hA.unit _ z.2 aux_sym_6589
      have h_step_18726 : z.1 ≠ 0 := by
        intro h
        have : (⟨z.1, hA.le z.2⟩ : Γ.V) = 0 := Subtype.ext h
        rw [this, map_zero] at hρ
        exact zero_ne_one hρ
      exact (Units.mkOfMulEqOne z ⟨z.1⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h_step_18726))).isUnit
    · intro x hx
      have hx' : P₁.valuation x.1 < 1 := hx
      have hxQ : Q.valuation (Γ.ρ ⟨x.1, hA.le x.2⟩) < 1 := by
        refine lt_of_le_of_ne (le_of_subalgebra_lem_5 hA _ x.2) fun h1 => ?_
        have hinv : x.1⁻¹ ∈ A := hA.unit _ x.2 h1
        have hx0 : x.1 ≠ 0 := by
          intro h
          have : (⟨x.1, hA.le x.2⟩ : Γ.V) = 0 := Subtype.ext h
          rw [this, map_zero, map_zero] at h1
          exact zero_ne_one h1
        rw [aux_eq_lem_2765 hx0 (h_step_32554 x.2) (h_step_32554 hinv)] at hx'
        exact lt_irrefl _ hx'
      obtain ⟨a, ha, u, hu, j, hj, he⟩ :=
        aux_lem_13 b hA hc h_step_54585 hloc J h_step_8379 hm ⟨x.1, hA.le x.2⟩ x.2 hxQ
      have hva : P₁.valuation a < 1 := by
        have h1 : ϖ • a = x.1 - u * (j : M.K) := by
          change x.1 = _ at he
          rw [he, add_sub_cancel_right]
        have h2 : P₁.valuation (ϖ • a) < 1 := by
          rw [h1]
          exact lt_of_le_of_lt (P₁.valuation.map_sub _ _)
            (max_lt hx' (aux_sym_6165 (h_step_32554 hu) (hJP P₁ hP₁ h_step_32554 j hj)))
        rwa [Algebra.smul_def, map_mul, alg_hom_eq_lem_199 M (h_step_13802 P₁ hP₁).1 h_step_47700, one_mul] at h2
      have hxe : x = (⟨u, hu⟩ : A) * Subalgebra.inclusion h_step_54585 j +
          algebraMap M.O A ϖ • (⟨a, ha⟩ : A) := by
        apply Subtype.ext
        change x.1 = _ at he
        rw [he]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, smul_eq_mul, Subalgebra.coe_algebraMap,
          Subalgebra.coe_inclusion, Algebra.smul_def]
        ring
      rw [hxe]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj))
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
          (show P₁.valuation a < 1 from hva))
  have h_step_44515 : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ →
      ∀ x ∈ A, P₁.valuation x < 1 → P₂.valuation x < 1 := by
    intro P₁ hP₁ h_step_32554 P₂ hP₂ h_step_7349 x hx hx1
    have h := h_step_48118 P₁ hP₁ h_step_32554 (show (⟨x, hx⟩ : A) ∈ idealSubalgebraDef_4 P₁ A h_step_32554 from hx1)
    have hle : J.map (Subalgebra.inclusion h_step_54585) ≤ idealSubalgebraDef_4 P₂ A h_step_7349 :=
      Ideal.map_le_iff_le_comap.mpr fun j hj => hJP P₂ hP₂ h_step_7349 j hj
    exact hle h
  have hle : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ → P₁ ≤ P₂ := by
    intro P₁ hP₁ h_step_32554 P₂ hP₂ h_step_7349 f hf
    obtain ⟨h_step_43811, -, hAF⟩ := b.aux_sym_7071 M c hc
    have hsub : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P₁ := by
      intro x hx
      obtain ⟨e, he0, hex⟩ := (hAF x).mp hx
      exact aux_lem_287 M (h_step_13802 P₁ hP₁).1 he0 (h_step_32554 (h_step_54585 hex))
    obtain ⟨s, hs, hs1, aux_sym_9274⟩ := ((b.aux_sym_4512 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring
      h_step_43811.fld_1644 h_step_43811.fraction).2.2 P₁ hsub).1 f hf
    obtain ⟨e, he0, aux_sym_2136⟩ := (hAF s).mp hs
    obtain ⟨e', h_step_30069, h_step_5498⟩ := (hAF (s * f)).mp aux_sym_9274
    have hu : e' • e • s ∈ c.1 := c.1.smul_mem aux_sym_2136 e'
    have hw : e • e' • (s * f) ∈ c.1 := c.1.smul_mem h_step_5498 e
    have hu1 : P₁.valuation (e' • e • s) = 1 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, alg_hom_eq_lem_199 M (h_step_13802 P₁ hP₁).1 h_step_30069,
        alg_hom_eq_lem_199 M (h_step_13802 P₁ hP₁).1 he0, hs1, one_mul, one_mul]
    have hu2 : P₂.valuation (e' • e • s) = 1 := by
      refine le_antisymm ((P₂.valuation_le_one_iff _).mpr (h_step_7349 (h_step_54585 hu))) (not_lt.mp fun h => ?_)
      have := h_step_44515 P₂ hP₂ h_step_7349 P₁ hP₁ h_step_32554 _ (h_step_54585 hu) h
      rw [hu1] at this
      exact lt_irrefl _ this
    have hu0 : e' • e • s ≠ 0 := by
      intro h; rw [h, map_zero] at hu2; exact zero_ne_one hu2
    have hinv : (e' • e • s)⁻¹ ∈ P₂ := by
      refine (P₂.valuation_le_one_iff _).mp ?_
      rw [map_inv₀, hu2, inv_one]
    have hfe : f = (e • e' • (s * f)) * (e' • e • s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu0]
      simp only [Algebra.smul_def]
      ring
    rw [hfe]
    exact P₂.mul_mem _ _ (h_step_7349 (h_step_54585 hw)) hinv
  refine ⟨fun P' hP' h_step_2618 => le_antisymm (hle P' hP' h_step_2618 P hP h_step_14678) (hle P hP h_step_14678 P' hP' h_step_2618),
    ?_⟩
  intro f hfA hf
  obtain ⟨a, ha, u, hu, j, hj, he⟩ := aux_lem_13 b hA hc h_step_54585 hloc J h_step_8379 hm f hfA hf
  refine ⟨ϖ, hm ▸ Ideal.mem_span_singleton_self ϖ, a, ha, ?_⟩
  rw [he, add_sub_cancel_left]
  exact aux_sym_6165 (h_step_14678 hu) (hJP P hP h_step_14678 j hj)

end AuxNs5929

theorem AuxNs5929 : auxDef_5991 := by
  intro b
  exact AuxNs5929.aux_decl_21 b

end aux_sym_5167.AuxNs2369
