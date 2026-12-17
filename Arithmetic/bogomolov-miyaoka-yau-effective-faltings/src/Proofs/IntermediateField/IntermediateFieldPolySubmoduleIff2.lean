import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6184

open IsLocalRing Polynomial IntermediateField

variable {M : AuxNs400} (Γ : aux_sym_2892 M)

theorem aux_iff_lem_238 (hC : ringHomDef_60) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.aux_sym_1139).1 f

theorem alg_hom_iff_lem_24 (hC : ringHomDef_60) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← aux_iff_lem_238 Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.auxDef_206 Γ.L).injective,
    residue_eq_zero_iff]

theorem alg_hom_iff_lem_51 (hC : ringHomDef_60) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (alg_hom_iff_lem_24 Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have aux_sym_8036 : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ aux_sym_8036, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section AuxStruct121

variable {C : Subalgebra M.O M.K} (h_step_35719 : (C : Set M.K) ⊆ Γ.V)

def aux_sym_362 : C →+* Γ.V where
  toFun c := ⟨c.1, h_step_35719 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def aux_decl_50 : Ideal C := (maximalIdeal Γ.V).comap (aux_sym_362 Γ h_step_35719)

instance : (aux_decl_50 Γ h_step_35719).IsPrime := Ideal.comap_isPrime _ _

theorem aux_iff_lem_1073 (c : C) : c ∈ aux_decl_50 Γ h_step_35719 ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (aux_sym_362 Γ h_step_35719 c)

theorem aux_iff_lem_335 (hC : ringHomDef_60) (c : C) :
    Γ.ρ (aux_sym_362 Γ h_step_35719 c) = 0 ↔ c ∈ aux_decl_50 Γ h_step_35719 := by
  rw [aux_iff_lem_238 Γ hC, aux_iff_lem_1073]
  rfl

theorem aeval_eq_of_poly_lem_41 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (aux_sym_362 Γ h_step_35719 (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (aux_sym_362 Γ h_step_35719)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem aux_lem_29791 (hC : ringHomDef_60) (s : (aux_decl_50 Γ h_step_35719).primeCompl) :
    IsUnit ((Γ.ρ.comp (aux_sym_362 Γ h_step_35719)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((aux_iff_lem_335 Γ h_step_35719 hC s).1 h)

def aux_sym_27 (hC : ringHomDef_60) : Localization.AtPrime (aux_decl_50 Γ h_step_35719) →+* Γ.L :=
  IsLocalization.lift (M := (aux_decl_50 Γ h_step_35719).primeCompl) (aux_lem_29791 Γ h_step_35719 hC)

theorem localization_lem_8 (hC : ringHomDef_60) (c : C) (s : (aux_decl_50 Γ h_step_35719).primeCompl) :
    Γ.ρ (aux_sym_362 Γ h_step_35719 c) =
      Γ.ρ (aux_sym_362 Γ h_step_35719 s) * aux_sym_27 Γ h_step_35719 hC (IsLocalization.mk' _ c s) := by
  unfold aux_sym_27
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (aux_decl_50 Γ h_step_35719))
    (aux_lem_29791 Γ h_step_35719 hC) c _ s).1 rfl

theorem aux_lem_7395 (hC : ringHomDef_60) : IsLocalHom (aux_sym_27 Γ h_step_35719 hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (aux_decl_50 Γ h_step_35719).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := localization_lem_8 Γ h_step_35719 hC c s
  rw [(aux_iff_lem_335 Γ h_step_35719 hC c).2 hc] at h
  have hs : Γ.ρ (aux_sym_362 Γ h_step_35719 s) ≠ 0 := fun h0 => s.2 ((aux_iff_lem_335 Γ h_step_35719 hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def aux_sym_81 (hC : ringHomDef_60) : (aux_decl_50 Γ h_step_35719).ResidueField →+* Γ.L :=
  haveI := aux_lem_7395 Γ h_step_35719 hC
  IsLocalRing.ResidueField.lift (aux_sym_27 Γ h_step_35719 hC)

theorem eq_of_localization_lem_3 (hC : ringHomDef_60) (x : Localization.AtPrime (aux_decl_50 Γ h_step_35719)) :
    aux_sym_81 Γ h_step_35719 hC (residue _ x) = aux_sym_27 Γ h_step_35719 hC x := by
  have := aux_lem_7395 Γ h_step_35719 hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem aux_surjective_lem_26 (hC : ringHomDef_60)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (aux_sym_81 Γ h_step_35719 hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.aux_sym_1139 y
  obtain ⟨s, hs, aux_sym_6589, aux_sym_9274⟩ := hloc f.1 f.2
  have aux_sym_2720 : (⟨s, hs⟩ : C) ∈ (aux_decl_50 Γ h_step_35719).primeCompl := by
    show ¬ _ ∈ aux_decl_50 Γ h_step_35719
    rw [aux_iff_lem_1073]
    simp [aux_sym_6589]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, aux_sym_9274⟩ : C) ⟨⟨s, hs⟩, aux_sym_2720⟩), ?_⟩
  rw [eq_of_localization_lem_3]
  have h := localization_lem_8 Γ h_step_35719 hC ⟨s * f.1, aux_sym_9274⟩ ⟨⟨s, hs⟩, aux_sym_2720⟩
  have h2 : aux_sym_362 Γ h_step_35719 ⟨s * f.1, aux_sym_9274⟩ = aux_sym_362 Γ h_step_35719 ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (aux_sym_362 Γ h_step_35719 ⟨s, hs⟩) ≠ 0 := fun h0 => aux_sym_2720 ((aux_iff_lem_335 Γ h_step_35719 hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end AuxStruct121


section Finite

variable {C : Subalgebra M.O M.K} (h_step_35719 : (C : Set M.K) ⊆ Γ.V)

theorem aeval_mem_of_poly_lem_14 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (aux_sym_362 Γ h_step_35719 (aeval (⟨w, hw⟩ : C) g)) ∈ M.auxDef_206⟮Γ.ρ z⟯ := by
  rw [aeval_eq_of_poly_lem_41 Γ h_step_35719 hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.auxDef_206 _ (aeval_mem_adjoin_singleton M.auxDef_206 _)

set_option maxHeartbeats 800000 in
include h_step_35719 in
theorem aux_lem_200 (hC : ringHomDef_60) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.auxDef_206⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := aux_decl_50 Γ h_step_35719
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have aux_sym_10215 : ∀ g : M.O[X], aux_sym_81 Γ h_step_35719 hC (algebraMap M.O[X] q.ResidueField g) ∈ M.auxDef_206⟮Γ.ρ z⟯ := by
    intro g
    change aux_sym_81 Γ h_step_35719 hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [eq_of_localization_lem_3]
    unfold aux_sym_27
    rw [IsLocalization.lift_eq]
    exact aeval_mem_of_poly_lem_14 Γ h_step_35719 hw z hz g
  have hg' : ∀ g : M.O[X], aux_sym_81 Γ h_step_35719 hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.auxDef_206⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact aux_sym_10215 g
  have hbase : ∀ a : p'.ResidueField,
      aux_sym_81 Γ h_step_35719 hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.auxDef_206⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (aux_sym_81 Γ h_step_35719 hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := aux_surjective_lem_26 Γ h_step_35719 hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : aux_sym_81 Γ h_step_35719 hC (a • x) =
        aux_sym_81 Γ h_step_35719 hC (algebraMap p'.ResidueField q.ResidueField a) * aux_sym_81 Γ h_step_35719 hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.auxDef_206⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (h_step_35719 : (C : Set M.K) ⊆ Γ.V)

include h_step_35719 in
theorem aux_sym_59 (hC : ringHomDef_60) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.auxDef_206 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← aux_iff_lem_1073 Γ h_step_35719, ← aux_iff_lem_335 Γ h_step_35719 hC, aeval_eq_of_poly_lem_41 Γ h_step_35719 hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include h_step_35719 in
theorem ideal_localization_of_poly_lem (hC : ringHomDef_60) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.auxDef_206 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (aux_decl_50 Γ h_step_35719)) =
      Ideal.span {algebraMap C (Localization.AtPrime (aux_decl_50 Γ h_step_35719)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := aux_decl_50 Γ h_step_35719
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← aux_sym_59 Γ h_step_35719 hC hw z hz ht hπ g, ← aux_iff_lem_1073 Γ h_step_35719]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (h_step_35719 : (C : Set M.K) ⊆ Γ.V)

theorem aux_eq_lem_14686 (s : (aux_decl_50 Γ h_step_35719).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_step_35719 (s : C).2))
    (not_lt.1 fun h => s.2 ((aux_iff_lem_1073 Γ h_step_35719 _).2 h))

theorem alg_hom_lem_90 (s : (aux_decl_50 Γ h_step_35719).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := aux_eq_lem_14686 Γ h_step_35719 s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def aux_sym_240 : Localization.AtPrime (aux_decl_50 Γ h_step_35719) →+* M.K :=
  IsLocalization.lift (M := (aux_decl_50 Γ h_step_35719).primeCompl) (alg_hom_lem_90 Γ h_step_35719)

theorem localization_eq_lem_5 (c : C) (s : (aux_decl_50 Γ h_step_35719).primeCompl) :
    aux_sym_240 Γ h_step_35719 (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold aux_sym_240
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (aux_decl_50 Γ h_step_35719))
    (alg_hom_lem_90 Γ h_step_35719) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem alg_hom_eq_lem_124 (c : C) : aux_sym_240 Γ h_step_35719 (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem le_of_localization_lem (x : Localization.AtPrime (aux_decl_50 Γ h_step_35719)) : Γ.V.valuation (aux_sym_240 Γ h_step_35719 x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (aux_decl_50 Γ h_step_35719).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (localization_eq_lem_5 Γ h_step_35719 c s)
  rw [map_mul, aux_eq_lem_14686, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (h_step_35719 c.2)

theorem lt_of_localization_lem (x : Localization.AtPrime (aux_decl_50 Γ h_step_35719)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (aux_sym_240 Γ h_step_35719 x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (aux_decl_50 Γ h_step_35719).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (localization_eq_lem_5 Γ h_step_35719 c s)
  rw [map_mul, aux_eq_lem_14686, mul_one] at h
  rw [h]
  exact (aux_iff_lem_1073 Γ h_step_35719 c).1 (not_not.1 hx)

theorem eq_of_localization_lem [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (aux_decl_50 Γ h_step_35719))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, aux_sym_240 Γ h_step_35719 x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have aux_sym_989 : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (aux_decl_50 Γ h_step_35719)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (aux_sym_240 Γ h_step_35719) hc
    rw [map_mul, alg_hom_eq_lem_124, alg_hom_eq_lem_124] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact aux_sym_989 (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : aux_sym_240 Γ h_step_35719 c ≠ 0 := by
      rintro h
      exact aux_sym_989 (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (aux_decl_50 Γ h_step_35719))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := lt_of_localization_lem Γ h_step_35719 c hu
      have aux_sym_8200 : (algebraMap C M.K a / algebraMap C M.K b) * aux_sym_240 Γ h_step_35719 c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation aux_sym_8200
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (aux_sym_240 Γ h_step_35719) hc
    rw [map_mul, alg_hom_eq_lem_124, alg_hom_eq_lem_124] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem alg_hom_ne_zero_lem_36 {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem aux_lem_53 (hC : ringHomDef_60) (h_step_12645 : subalgebraDef_19) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.aux_sym_10633) (h_step_5169 : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.auxDef_206 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.aux_sym_7565 c hc
  have h_step_16721 : IsNoetherianRing c.1 := (h_step_12645 M.O M.K c.1 c.2 (M.atlas.aux_sym_7565 c hc)).1
  let D := Localization.AtPrime (aux_decl_50 Γ h_step_5169)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (aux_decl_50 Γ h_step_5169).primeCompl D h_step_16721
  have hmax := ideal_localization_of_poly_lem Γ h_step_5169 hC hw het z hz ht hπ
  have aux_sym_9449 : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (aux_decl_50 Γ h_step_5169))
      (h.trans (map_zero _).symm)
    exact alg_hom_ne_zero_lem_36 hπ.ne_zero (congrArg Subtype.val h')
  have aux_sym_6672 : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact aux_sym_9449
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D aux_sym_6672).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := eq_of_localization_lem Γ h_step_5169 (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (aux_decl_50 Γ h_step_5169).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, aux_eq_lem_14686 Γ h_step_5169 s, ?_⟩
    dsimp only
    rw [mul_comm, localization_eq_lem_5]
    exact c'.2
  · let ψ : D →+* Γ.V := (aux_sym_240 Γ h_step_5169).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (le_of_localization_lem Γ h_step_5169 x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : aux_sym_240 Γ h_step_5169 x * aux_sym_240 Γ h_step_5169 ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_localization_lem Γ h_step_5169 _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨aux_sym_240 Γ h_step_5169 y, (Γ.V.valuation_le_one_iff _).1 (le_of_localization_lem Γ h_step_5169 y), ?_⟩
    rw [map_mul, alg_hom_eq_lem_124, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem aux_sym_99 (z y : Γ.V) (ht : Transcendental M.auxDef_206 (Γ.ρ z))
    (h1 : FiniteDimensional M.auxDef_206⟮Γ.ρ y⟯ Γ.L) : Transcendental M.auxDef_206 (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.auxDef_206 M.auxDef_206⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.auxDef_206 Γ.L := Module.Finite.trans M.auxDef_206⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end AuxNs6184

theorem AuxNs6184 : auxDef_946 := by
  intro h_step_12645 _ hC M Γ
  obtain ⟨c, hc, h_step_5169, z, hz, ht⟩ := Γ.aux_sym_7162
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, h_step_16721, hmax⟩ := AuxNs6184.aux_lem_53 Γ hC h_step_12645 hc h_step_5169 z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.aux_sym_7565 c hc
  have h_step_23770 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (AuxNs6184.alg_hom_iff_lem_24 Γ hC π).2 h_step_23770
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have h_step_47700 : ϖ ≠ 0 := fun h => AuxNs6184.alg_hom_ne_zero_lem_36 hπ.ne_zero (congrArg Subtype.val h)
  have h_step_25696 : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have h_step_8051 : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, h_step_25696, Ideal.span_singleton_eq_bot]
    exact h_step_47700
  have h_step_14422 : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V h_step_8051).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 h_step_25696
  have aux_sym_5406 : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨h_step_14422, ⟨Γ.ρ z, ht, AuxNs6184.aux_lem_200 Γ h_step_5169 hC hw het hloc z hz⟩, fun f => ?_,
    AuxNs6184.alg_hom_iff_lem_51 Γ hC, fun c' hc' h_step_44355 => ?_⟩
  · by_cases aux_sym_706 : f = 0
    · exact ⟨0, by simp [aux_sym_706]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := aux_sym_5406 ⟨f, h⟩ fun h0 => aux_sym_706 (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := aux_sym_5406 ⟨f⁻¹, h⟩ fun h0 => aux_sym_706 (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', h_step_47661⟩ := M.atlas.aux_sym_7565 c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc h_step_44355 h_step_5169
    have h_step_28353 : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, aux_sym_799, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, h_step_32841⟩ := hsep _ htf
      obtain ⟨s2, aux_sym_4074, aux_sym_3543, h_step_22014⟩ := hsep _ aux_sym_799
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 h_step_22014, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, aux_sym_3543, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem aux_sym_4074 h_step_32841
    refine ⟨h_step_28353, fun y hy => ?_⟩
    exact AuxNs6184.aux_sym_99 Γ z y ht (AuxNs6184.aux_lem_200 Γ h_step_44355 hC hw' h_step_47661 h_step_28353 y hy)

end aux_sym_5167.AuxNs2369
