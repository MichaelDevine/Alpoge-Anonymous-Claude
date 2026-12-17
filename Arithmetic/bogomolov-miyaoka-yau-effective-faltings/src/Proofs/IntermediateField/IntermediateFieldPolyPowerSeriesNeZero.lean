import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs4114

open aux_sym_7962 IntermediateField
open scoped LaurentSeries

theorem coeff_ne_zero_of_laurent_lem {R : Type} [Zero R] {x : HahnSeries ℤ R} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

theorem coeff_iff_of_laurent_lem_2 {R : Type} [Zero R] (x : HahnSeries ℤ R) :
    0 ≤ x.order ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hlt
    exact coeff_ne_zero_of_laurent_lem hx (h _ hlt)

theorem eq_of_laurent_lem_23 {F : Type} [Field F] {x : F⸨X⸩} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

section
variable (k k' : Type) [Field k] [Field k'] [Algebra k k']

def laurentRingHomDef_6 : k⸨X⸩ →ₐ[k] k'⸨X⸩ where
  toFun x := x.map (algebraMap k k')
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    have := congrArg (fun s : k'⸨X⸩ => s.coeff n)
      (HahnSeries.map_mul (Γ := ℤ) ((algebraMap k k' : k →+* k') : k →ₙ+* k')
        (x := x) (y := y))
    exact this
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp
  commutes' a := by
    ext n
    have h1 : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply']
      simp
    have h2 : (algebraMap k k'⸨X⸩ a) = HahnSeries.C (algebraMap k k' a) := by
      rw [HahnSeries.algebraMap_apply']
      simp [PowerSeries.algebraMap_apply]
    rw [h1, h2, HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem laurent_alg_hom_eq_lem_13 (a : k) :
    algebraMap k k'⸨X⸩ a = HahnSeries.C (algebraMap k k' a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem alg_hom_coeff_eq_of_laurent_lem_3 (x : k⸨X⸩) (n : ℤ) :
    (laurentRingHomDef_6 k k' x).coeff n = algebraMap k k' (x.coeff n) := rfl

theorem eq_of_laurent_lem_18 (x : k⸨X⸩) : (laurentRingHomDef_6 k k' x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : laurentRingHomDef_6 k k' x ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_laurent_lem hx
    have := congrArg (fun s : k'⸨X⸩ => s.coeff x.order) h
    simpa [alg_hom_coeff_eq_of_laurent_lem_3] using this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [alg_hom_coeff_eq_of_laurent_lem_3]
    simpa using coeff_ne_zero_of_laurent_lem hx
  · by_contra hlt
    push Not at hlt
    have := coeff_ne_zero_of_laurent_lem hx'
    rw [alg_hom_coeff_eq_of_laurent_lem_3, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at this
    exact this rfl

def auxDef_734 : k' →ₐ[k] k'⸨X⸩ where
  toRingHom := algebraMap k' k'⸨X⸩
  commutes' a := by
    change algebraMap k' k'⸨X⸩ (algebraMap k k' a) = algebraMap k k'⸨X⸩ a
    rw [laurent_alg_hom_eq_lem_13 k' k', laurent_alg_hom_eq_lem_13 k k']
    simp

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K'] [Algebra.IsPushout k K k' K']

def lift (j : K →ₐ[k] k⸨X⸩) : K' →ₐ[k'] k'⸨X⸩ :=
  { (Algebra.pushoutDesc K' ((laurentRingHomDef_6 k k').comp j) (auxDef_734 k k')
      (fun _ _ => mul_comm _ _)).toRingHom with
    commutes' := fun a => by
      have := Algebra.pushoutDesc_right K' ((laurentRingHomDef_6 k k').comp j) (auxDef_734 k k')
        (fun _ _ => mul_comm _ _) a
      convert this using 1
      rfl }

theorem alg_hom_eq_lem_6 (j : K →ₐ[k] k⸨X⸩) (f : K) :
    lift (K' := K') j (algebraMap K K' f) = laurentRingHomDef_6 k k' (j f) :=
  Algebra.pushoutDesc_left K' ((laurentRingHomDef_6 k k').comp j) (auxDef_734 k k') _ f

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem le_of_laurent_alg_hom_lem_8 (j : K →ₐ[k] k⸨X⸩) (J : K' →ₐ[k'] k'⸨X⸩)
    (aux_sym_5952 : ∀ f, J (algebraMap K K' f) = laurentRingHomDef_6 k k' (j f)) {ι : Type}
    (b : Module.Basis ι k k') (s : Finset ι) (c : ι → K)
    (h : 0 ≤ (J (∑ i ∈ s, algebraMap K K' (c i) * algebraMap k' K' (b i))).order) :
    ∀ i ∈ s, 0 ≤ (j (c i)).order := by
  rw [coeff_iff_of_laurent_lem_2] at h
  have key : ∀ n < 0, ∀ i ∈ s, (j (c i)).coeff n = 0 := by
    intro n hn
    have h1 := h n hn
    have h2 : ∑ i ∈ s, (j (c i)).coeff n • b i = 0 := by
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aux_sym_5952, AlgHom.commutes, laurent_alg_hom_eq_lem_13 k' k', HahnSeries.C_apply,
        HahnSeries.coeff_mul_single_zero, alg_hom_coeff_eq_of_laurent_lem_3, Algebra.smul_def]
      simp
    exact linearIndependent_iff'.mp b.linearIndependent s _ h2
  intro i hi
  rw [coeff_iff_of_laurent_lem_2]
  exact fun n hn => key n hn i hi

theorem aux_iff_lem_47 [Algebra.IsPushout k K k' K'] [Algebra.IsAlgebraic k k'] (j : K →ₐ[k] k⸨X⸩)
    (J : K' →ₐ[k'] k'⸨X⸩) (aux_sym_5952 : ∀ f, J (algebraMap K K' f) = laurentRingHomDef_6 k k' (j f)) (z : K)
    (hz : (j z).order = 1) (W : ValuationSubring K')
    (hW : ∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) (f : K') :
    f ∈ W ↔ 0 ≤ (J f).order := by
  have hk : ∀ a : k, algebraMap k K' a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply k K K', hW, AlgHom.commutes]
    rw [laurent_alg_hom_eq_lem_13 k k, HahnSeries.order_C]
  have hk' : ∀ a : k', algebraMap k' K' a ∈ W := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := k) a
    let φ : k →+* W :=
      { toFun := fun c => ⟨algebraMap k K' c, hk c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    have hcomp : (algebraMap W K').comp φ = algebraMap k K' := by
      ext c
      rfl
    have hint : IsIntegral W (algebraMap k' K' a) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hpa, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  have hle : ∀ f, 0 ≤ (J f).order → f ∈ W := by
    intro f hf
    let b := Module.Basis.ofVectorSpace k k'
    let B := (Algebra.IsPushout.out (R := k) (S := K) (R' := k') (S' := K')).basis b
    have hB : ∀ i, B i = algebraMap k' K' (b i) := fun i => by
      rw [IsBaseChange.basis_apply]
      rfl
    have hf' : f = ∑ i ∈ (B.repr f).support,
        algebraMap K K' (B.repr f i) * algebraMap k' K' (b i) := by
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Algebra.smul_def, hB]
    rw [hf'] at hf ⊢
    have hc := le_of_laurent_alg_hom_lem_8 j J aux_sym_5952 b _ _ hf
    exact sum_mem fun i hi => mul_mem ((hW _).2 (hc i hi)) (hk' _)
  refine ⟨fun h_step_44254 => ?_, hle f⟩
  by_contra hneg
  push Not at hneg
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hneg
  have h_step_15536 : (J (algebraMap K K' z)).order = 1 := by
    rw [aux_sym_5952, eq_of_laurent_lem_18, hz]
  have h_step_18726 : J (algebraMap K K' z) ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at h_step_15536
    exact absurd h_step_15536 (by norm_num)
  have h_step_32219 : j z ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hz
    exact absurd hz (by norm_num)
  have h_step_49881 : J f ≠ 0 := (map_ne_zero J).2 aux_sym_706
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (J f).order = -(n : ℤ) := ⟨(-(J f).order).toNat, by omega⟩
  have hg0 : J (f * algebraMap K K' z ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero h_step_49881 (pow_ne_zero _ h_step_18726)
  have hg : (J (f * algebraMap K K' z ^ n)).order = 0 := by
    rw [map_mul, map_pow, HahnSeries.order_mul h_step_49881 (pow_ne_zero _ h_step_18726), HahnSeries.order_pow,
      h_step_15536, hn]
    simp
  have hgi : (f * algebraMap K K' z ^ n)⁻¹ ∈ W :=
    hle _ (by rw [map_inv₀, eq_of_laurent_lem_23 hg0, hg, neg_zero])
  have hmem : algebraMap K K' (z ^ n)⁻¹ ∈ W := by
    have : algebraMap K K' (z ^ n)⁻¹ = f * (f * algebraMap K K' z ^ n)⁻¹ := by
      rw [map_inv₀, map_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ aux_sym_706, one_mul]
    rw [this]
    exact mul_mem h_step_44254 hgi
  rw [hW, map_inv₀, map_pow, eq_of_laurent_lem_23 (pow_ne_zero _ h_step_32219), HahnSeries.order_pow, hz] at hmem
  simp at hmem
  omega

end

theorem aux_iff_lem_455 (hG : AuxStruct184) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (hK : auxDef_3164 k K) (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : Field.laurentAlgHomDef_5 j φ)
    (h_step_44134 : (j φ).order < 0) (hφt : Transcendental k φ) (f : K) :
    Field.laurentAlgHomDef_5 j f ↔ f ∈ aux_sym_354 k φ := by
  have hfin : FiniteDimensional k⟮φ⟯ K := (hG.aux_sym_6575 k K hK.1).1 φ hφt
  obtain ⟨-, h_step_37933, h_step_43002, -, -⟩ := hG.closure k K φ hφt hfin
  have h_step_33362 := (hG.aux_sym_2939 k K hK.1 φ hφt).2.1
  have hφc : φ ∈ aux_sym_354 k φ := by
    show IsIntegral _ φ
    exact isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ}))
  constructor
  · intro hf
    let A : Subring K := (aux_sym_354 k φ).toSubring
    have : IsDedekindDomain A := h_step_37933
    have : IsFractionRing A K := by
      refine IsFractionRing.of_field A K fun x => ?_
      obtain ⟨c, hc, hc0, hcx⟩ := h_step_43002 x
      have h_step_54585 : c ∈ aux_sym_354 k φ := by
        show IsIntegral _ c
        exact isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {φ}))
      refine ⟨⟨c * x, hcx⟩, ⟨c, h_step_54585⟩, ?_⟩
      exact (mul_div_cancel_left₀ x hc0).symm
    refine (hG.aux_sym_4512 K A ‹_› ‹_›).1 A le_rfl f fun W hW => ?_
    exact hf W (fun a => hW (Subalgebra.algebraMap_mem (aux_sym_354 k φ) a)) ⟨φ, hW hφc, h_step_44134⟩
  · intro hf P hP hy
    exact (h_step_33362 P hP).2 (hφ P hP hy) hf

theorem aux_decl_21 : auxDef_540 := by
  intro hG h_step_20001 k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hgen j hz
  obtain ⟨h_step_27571, hK', aux_sym_9549⟩ := hG.aux_sym_8123 k K k' K' hK halg hgen
  have := h_step_27571
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  obtain ⟨z, hz⟩ := hz
  let J : K' →ₐ[k'] k'⸨X⸩ := lift j
  have aux_sym_5952 : ∀ f, J (algebraMap K K' f) = laurentRingHomDef_6 k k' (j f) := alg_hom_eq_lem_6 j
  have hW : ∀ W : ValuationSubring K', (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) →
      ∀ f, f ∈ W ↔ 0 ≤ (J f).order := fun W hW f => aux_iff_lem_47 j J aux_sym_5952 z hz W hW f
  have h_step_18697 : auxDef_11259 k K _ := ((hG.aux_sym_3531 k K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨φ, hφ, h_step_44134⟩ := hG.aux_sym_4383 k K _ j h_step_18697 ⟨z, hz⟩
  have hPL := (hG.aux_sym_2113 k K _ j h_step_18697 ⟨z, hz⟩).2
  have hφt : Transcendental k φ := by
    intro h_step_24762
    obtain ⟨c, hc⟩ := hK.2 φ h_step_24762
    rw [← hc, AlgHom.commutes, laurent_alg_hom_eq_lem_13 k k, HahnSeries.order_C] at h_step_44134
    exact lt_irrefl _ h_step_44134
  have hφ' : Field.laurentAlgHomDef_5 J (algebraMap K K' φ) := by
    intro P hP hy
    obtain ⟨y, h_step_49800, hy⟩ := hy
    have hQ : ∀ a : k, algebraMap k K a ∈ P.comap (algebraMap K K') := fun a => by
      show algebraMap K K' (algebraMap k K a) ∈ P
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
      exact hP _
    by_cases hex : ∃ y ∈ P.comap (algebraMap K K'), (j y).order < 0
    · exact hφ _ hQ hex
    · push Not at hex
      have hQW : ∀ f, algebraMap K K' f ∈ P ↔ 0 ≤ (j f).order := fun f =>
        ⟨fun h => hex f h, fun h => hPL _ hQ hex f h⟩
      exact absurd ((hW P hQW y).1 h_step_49800) (not_le.2 hy)
  have h_step_18638 : (J (algebraMap K K' φ)).order < 0 := by
    rw [aux_sym_5952, eq_of_laurent_lem_18]
    exact h_step_44134
  have h_step_9956 : {f | Field.laurentAlgHomDef_5 J f} = (aux_sym_354 k' (algebraMap K K' φ) : Set K') :=
    Set.ext fun f => aux_iff_lem_455 hG hK' J hφ' h_step_18638 (aux_sym_9549 φ hφt).1 f
  have h_step_10179 : {f | Field.laurentAlgHomDef_5 j f} = (aux_sym_354 k φ : Set K) :=
    Set.ext fun f => aux_iff_lem_455 hG hK j hφ h_step_44134 hφt f
  have aux_sym_446 := h_step_20001 k K k' K' hK halg hgen φ hφt
  refine ⟨J, fun f => aux_sym_5952 f, ?_, hW⟩
  show Algebra.adjoin k' (J '' {f | Field.laurentAlgHomDef_5 J f}) = Algebra.adjoin k'
    ((fun y : k⸨X⸩ => y.map (algebraMap k k')) ''
      (Algebra.adjoin k (j '' {f | Field.laurentAlgHomDef_5 j f})))
  rw [h_step_9956, h_step_10179, aux_sym_446]
  have e1 : Algebra.adjoin k (j '' (aux_sym_354 k φ : Set K)) = (aux_sym_354 k φ).map j := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  have e2 : ∀ T : Set K', Algebra.adjoin k' (J '' (Algebra.adjoin k' T : Set K')) =
      Algebra.adjoin k' (J '' T) := fun T => by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq, AlgHom.map_adjoin]
  rw [e1, e2, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ => aux_sym_5952 x

end AuxNs4114

theorem AuxNs4114 : auxDef_540 := by
  exact AuxNs4114.aux_decl_21

end aux_sym_5167.AuxNs2369
