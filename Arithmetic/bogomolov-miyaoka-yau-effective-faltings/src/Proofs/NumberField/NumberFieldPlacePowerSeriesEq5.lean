import Proofs.NumberField.NumberFieldPlaceLaurent8
import Proofs.NumberField.NumberFieldPlaceLaurent7
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.NumberField.NumberFieldIdealAlgHomExists
import Proofs.PowerSeries.PowerSeriesLaurentSubmoduleEq3

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open aux_sym_7962 aux_sym_7962.AuxNs3968 aux_sym_7962.AuxNs3968.BaseChange aux_sym_7962.AuxNs5246 aux_sym_7962.AuxNs5246.PowerSeriesLaurentNs

variable {F : Type} [Field F]

private theorem laurent_alg_hom_eq_lem_18 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

theorem eq_of_laurent_lem_20 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem alg_hom_eq_of_laurent_subalgebra_lem {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E R : Type} [Field E]
    [CommRing R] [Algebra F E] [Algebra F R] [Algebra E R] [IsScalarTower F E R] (κ : A →ₐ[F] R) :
    ∃ κ' : aux_sym_383 A E →ₐ[E] R, ∀ a : A, κ' ⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩ = κ a := by
  set ψ : TensorProduct F E A →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) κ fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (auxDef_4792 A E) (aux_injective_lem_26 hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm ⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = auxDef_4792 A E (1 ⊗ₜ a)
    rw [aux_eq_lem_12668, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E R) κ (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = κ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem sum_eq_of_laurent_finset_lem_4 {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have aux_sym_8976 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk aux_sym_8036
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) aux_sym_8036
      rw [HahnSeries.coeff_smul, aux_sym_8976 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have aux_sym_8036 : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (htop ▸ aux_sym_8036) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, aux_sym_8976 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem laurent_alg_hom_exists_of_subalgebra_lem_2 {g n n' : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n' → A →ₐ[F] E'} {χ' : Fin n → aux_sym_383 A E →ₐ[E] E}
    (hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩) = algebraMap E' L (χ k a))
    {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsDivisorDisc2 g χ v ι μ) :
    ∃ ι' : aux_sym_383 A E →ₐ[E] L⸨X⸩, IsMarkedDisc2 g χ' w ι' (algebraMap E' L μ) := by
  classical
  choose τ hχ using hχ
  let ρ := aux_sym_367 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, laurent_alg_hom_eq_lem_18, laurent_alg_hom_eq_lem_18, eq_of_laurent_ring_hom_lem_2, HahnSeries.map_C,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := laurent_alg_hom_eq_of_subalgebra_lem_5 hA (E := E) κ
  obtain ⟨P, e, he, h_step_26873⟩ := aux_lem_4888 E hA
  let φ : A → aux_sym_383 A E := fun a => ⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩
  have hsum : ∀ d : A →₀ E', ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c • ι' a) =
      ρ (d.sum fun a c => c • ι a) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c • ι' a) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, eq_of_laurent_ring_hom_lem_2, aux_eq_lem_256]
    rfl
  have aux_sym_1515 : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * χ (τ i) a) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a, map_mul]
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases aux_sym_706 : f = 0
    · subst aux_sym_706
      simp
    obtain ⟨l, h_step_26212, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (h_step_26873 f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => h_step_26212 hk
    have h_step_17229 : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply aux_sym_706
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' h_step_17229
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem h_step_17229
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho⟩ := ne_zero_of_laurent_lem_4 (he k (hsupp k hk)).2
      have hlc : (e k).leadingCoeff = 1 := by
        rw [HahnSeries.leadingCoeff_eq, ho]
        exact (he k (hsupp k hk)).2.1
      obtain ⟨h_step_35943, h_step_10146⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, eq_of_laurent_ring_hom_lem_2]
      obtain ⟨hm1, aux_sym_3668⟩ := eq_of_laurent_lem_20 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have h_step_48970 : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, aux_sym_3668, h_step_10146]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, h_step_35943]; exact ho, h_step_48970⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, h_step_48970]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      have hm := alg_hom_of_laurent_lem_2 E (he k (hsupp k hk)).2
      obtain ⟨h0, ho⟩ := ne_zero_of_laurent_lem_4 hm
      refine ⟨h0, ho, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, ho]
      exact hm.1
    have h_step_36914 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ aux_sym_383 A E := fun k hk =>
      alg_hom_mem_of_laurent_subalgebra_lem_2 E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (aux_sym_383 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [h_step_36914, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h_step_358 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, laurent_alg_hom_eq_lem_11, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have h_step_27666 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    have h_step_6791 := sum_eq_of_laurent_finset_lem_4 l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) h_step_27666 hk₀ hmax
    have h_step_38745 := sum_eq_of_laurent_finset_lem_4 l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (h_step_27666 k hk)) hk₀ hmax
    rw [h_step_358, h_step_36914]
    refine ⟨h_step_38745.1.trans h_step_6791.1.symm, ?_⟩
    rw [h_step_38745.2, h_step_6791.2, h_step_6791.1, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨d, aux_sym_1305, rfl, ho, hlc, aux_sym_6589, h_step_30749⟩ := hι.2.2 k hk
    obtain ⟨hm1, aux_sym_3668⟩ := eq_of_laurent_lem_20 (algebraMap E' L) (d.sum fun a c => c • ι a)
    refine ⟨(d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ, _, rfl, ?_, ?_, fun m => ?_, fun i => ?_⟩
    · rw [hsum, eq_of_laurent_ring_hom_lem_2, hm1, ho]
    · rw [hsum, eq_of_laurent_ring_hom_lem_2, aux_sym_3668, hlc, map_one]
    · rw [hsum, eq_of_laurent_ring_hom_lem_2, HahnSeries.map_coeff]
      exact (hvw _).2 (aux_sym_6589 m)
    · rw [aux_sym_1515]
      exact (hvw _).2 (h_step_30749 (τ i))

section
variable {R L : Type} [CommRing R] [Algebra F R] [Field L] [Algebra F L] {I : Ideal R} [Module.Finite F (R ⧸ I)]

theorem aux_lem_451 {ι : Type} [Fintype ι] {χ : ι → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0) :
    Fintype.card ι ≤ finrank F (R ⧸ I) := by
  refine le_trans ?_ (card_algHom_le_finrank F (R ⧸ I) L)
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun i => Ideal.Quotient.liftₐ I (χ i) (h0 i)) fun i k h => hχ ?_
  ext a
  exact congrArg (fun φ => φ (Ideal.Quotient.mk I a)) h

theorem aux_lem_28745 {χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0)
    {ψ : R →ₐ[F] L} (hψ : ∀ a ∈ I, ψ a = 0) : ∃ k, ψ = χ k := by
  by_contra h
  have h' : ∀ k, ψ ≠ χ k := fun k e => h ⟨k, e⟩
  have := aux_lem_451 (I := I) (χ := fun o : Option (Fin (finrank F (R ⧸ I))) => o.elim ψ χ) (by
    rintro (_ | i) (_ | k) e
    exacts [rfl, (h' k e).elim, (h' i e.symm).elim, congrArg some (hχ e)]) (by
    rintro (_ | i)
    exacts [hψ, h0 i])
  simp at this

omit [Module.Finite F (R ⧸ I)] in
theorem alg_hom_injective_lem_2 (M : Type) [Field M] [Algebra F M] [Algebra L M] [IsScalarTower F L M] :
    Function.Injective fun χ : R →ₐ[F] L => (IsScalarTower.toAlgHom F L M).comp χ := fun _ _ h =>
  AlgHom.ext fun a => (algebraMap L M).injective (congrArg (fun φ => φ a) h)

end

variable {E : Type} [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩}

def up (h : A' = aux_sym_383 A E) : A →+* A' :=
  ((aux_sym_367 (algebraMap F E)).comp A.val.toRingHom).codRestrict A' fun a => h.ge (alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2)

theorem aux_eq_lem_6792 (h : A' = aux_sym_383 A E) (a : A) : (up h a).1 = a.1.map (algebraMap F E) := rfl

section
variable {L : Type} [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

def aux_decl_44 (h : A' = aux_sym_383 A E) (χ : A' →ₐ[E] L) : A →ₐ[F] L :=
  ⟨(χ : A' →+* L).comp (up h), fun r => by
    have : up h (algebraMap F A r) = algebraMap E A' (algebraMap F E r) := Subtype.ext (by
      rw [aux_eq_lem_6792, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_18, laurent_alg_hom_eq_lem_18,
        HahnSeries.map_C]
      rfl)
    change χ (up h (algebraMap F A r)) = _
    rw [this, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]⟩

theorem aux_eq_lem_4436 (h : A' = aux_sym_383 A E) (χ : A' →ₐ[E] L) (a : A) : aux_decl_44 h χ a = χ (up h a) := rfl

theorem aux_injective_lem_165 (h : A' = aux_sym_383 A E) : Function.Injective (aux_decl_44 (L := L) h) := fun _ _ e =>
  AlgHom.ext_of_eq_adjoin h (by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg (fun φ => φ ⟨a, ha⟩) e)

theorem aux_surjective_lem_19 (hA : ∀ f ∈ A, f.order ≤ 0) (h : A' = aux_sym_383 A E) : Function.Surjective (aux_decl_44 (L := L) h) := by
  subst h
  intro ψ
  obtain ⟨χ, hχ⟩ := alg_hom_eq_of_laurent_subalgebra_lem hA (E := E) ψ
  exact ⟨χ, AlgHom.ext hχ⟩

end

theorem finrank_of_number_field_ideal_lem (aux_sym_7738 : AuxNs5246.AuxNs2209) [NumberField F] [NumberField E] {g n : ℕ} {I : Ideal A}
    [Module.Finite F (A ⧸ I)] (e : A' = aux_sym_383 A E) {χ' : Fin n → A' →ₐ[E] E} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (h0 : ∀ i, ∀ a ∈ I, χ' i (up e a) = 0) (hle : DivisorHeightLe2 g I h) : MarkedHeightLe2 g χ' (finrank F E * h) := by
  subst e
  obtain ⟨E', _, _, _, χ, μ, ν, hinj, hI, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := AuxNs3093.of_number_field_lem_71 F E E'
  have hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩) = algebraMap E' L (χ k a) := fun i => by
    obtain ⟨k, hk⟩ := aux_lem_28745 (I := I) ((alg_hom_injective_lem_2 L).comp hinj) (fun k a ha => by simp [hI k a ha])
      (ψ := (IsScalarTower.toAlgHom F E L).comp (aux_decl_44 rfl (χ' i))) fun a ha => by simp [aux_eq_lem_4436, h0 i a ha]
    exact ⟨k, fun a => congrArg (fun φ => φ a) hk⟩
  obtain ⟨hinf, r, hr, h_step_36914⟩ := aux_sym_7738 E' L
  obtain ⟨h_step_30417, aux_sym_4074⟩ := h_step_36914 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, h_step_30417, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact laurent_alg_hom_exists_of_subalgebra_lem_2 hA hχ (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact laurent_alg_hom_exists_of_subalgebra_lem_2 hA hχ (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, aux_sym_4074]
    linear_combination hd + h * hrank

end aux_sym_5167.AuxNs2369.aux_sym_126
