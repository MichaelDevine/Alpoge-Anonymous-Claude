import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs2697

open IsLocalRing

lemma aux_lt_lem_185 {K : Type} [Field K] {W P : ValuationSubring K} (h : W ≤ P) {y : K}
    (hy : P.valuation y < 1) : W.valuation y < 1 :=
  (W.mem_nonunits_iff).1 ((ValuationSubring.nonunits_le_nonunits.2 h) ((P.mem_nonunits_iff).2 hy))

lemma aux_lem_18117 {L : Type} [Field L] (R : LocalSubring L) {x : L}
    (hx : ¬ IsIntegral R.toSubring x) :
    ∃ V : ValuationSubring L, R ≤ V.toLocalSubring ∧ x ∉ V := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact (hx isIntegral_zero).elim
  let := invertibleOfNonzero hx0
  let B := Algebra.adjoin R.toSubring {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  have : (maximalIdeal R.toSubring).map (algebraMap _ B) + .span {xinv} ≠ ⊤ := fun eq ↦ hx <|
    have ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top _ _
      (maximalIdeal.isMaximal R.toSubring).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
  have ⟨V, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ this
  refine ⟨V, ⟨fun r hr ↦ hV.1 (B.algebraMap_mem ⟨r, hr⟩),
    ((local_hom_TFAE _).out 4 1).mp fun r hr ↦ ?_⟩, (V.inv_mem_nonunits_iff.mp <|
      hV.2 ⟨_, le_add_self (α := Ideal B) (Ideal.subset_span rfl), rfl⟩).resolve_left hx0⟩
  rw [← V.image_maximalIdeal] at hV
  obtain ⟨⟨r, _⟩, hr, rfl⟩ := hV.2 ⟨_, le_self_add (α := Ideal B) (Ideal.mem_map_of_mem _ hr), rfl⟩
  exact hr

lemma aux_lem_5575 (hC : ringHomDef_60) (M : AuxNs400) (P : ValuationSubring M.K) (h_step_50015 : Over M.F P)
    (x : M.K) (hxP : x ∈ P) (hx : ∀ W : ValuationSubring M.K, W ≤ P → localRingAlgHomDef_2 M.O W → x ∈ W) :
    ∃ p : Polynomial M.O, p.Monic ∧ P.valuation (Polynomial.aeval x p) < 1 := by
  have h_step_27215 : ∀ c : M.O, algebraMap M.O M.K c ∈ P := fun c => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact h_step_50015 _
  let ι : M.O →+* P := (algebraMap M.O M.K).codRestrict P h_step_27215
  let ψ : M.O →+* ResidueField P := (residue P).comp ι
  let R : LocalSubring (ResidueField P) := LocalSubring.range ψ
  have h_step_33794 : ∀ y, y ∈ R.toSubring ↔ y ∈ Set.range ψ := fun y => by
    rw [LocalSubring.range_toSubring]; exact Iff.rfl
  let x' : P := ⟨x, hxP⟩
  by_cases hint : IsIntegral R.toSubring (residue P x')
  · obtain ⟨p', hm, he⟩ := hint
    let f : M.O →+* R.toSubring := ψ.codRestrict R.toSubring (fun c => (h_step_33794 _).2 ⟨c, rfl⟩)
    have hl : p' ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := (h_step_33794 _).1 (p'.coeff n).2
      exact ⟨c, Subtype.ext hc⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
    refine ⟨q, hqm, ?_⟩
    have h1 : Polynomial.eval₂ ψ (residue P x') q = 0 := by
      rw [← he, ← hq, Polynomial.eval₂_map]; rfl
    have h2 : Polynomial.eval₂ ι x' q ∈ maximalIdeal P := by
      rw [← residue_eq_zero_iff, Polynomial.hom_eval₂]; exact h1
    have h3 : ((Polynomial.eval₂ ι x' q : P) : M.K) = Polynomial.aeval x q := by
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ q ι P.subtype x'
    rw [← h3]; exact (P.valuation_lt_one_iff _).1 h2
  · exfalso
    obtain ⟨V, h_step_23143, hxV⟩ := aux_lem_18117 R hint
    obtain ⟨-, W, h_step_18222, hW⟩ := hC M.K (ResidueField P) P (residue P) V residue_surjective
    obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 h_step_23143
    have h_step_29165 : ∀ c : M.O, ψ c ∈ V := fun c => hle ((h_step_33794 _).2 ⟨c, rfl⟩)
    have hψ : ∀ a ∈ maximalIdeal M.O, V.valuation (ψ a) < 1 := by
      intro a ha
      let y : R.toSubring := ⟨ψ a, (h_step_33794 _).2 ⟨a, rfl⟩⟩
      have hy : ¬ IsUnit y := by
        rintro ⟨u, hu⟩
        obtain ⟨b, hb⟩ := (h_step_33794 _).1 (↑u⁻¹ : R.toSubring).2
        have h0 : (y : ResidueField P) * ((↑u⁻¹ : R.toSubring) : ResidueField P) = 1 := by
          rw [← hu]; exact congrArg Subtype.val u.mul_inv
        have h1 : ψ (a * b) = 1 := by
          rw [map_mul, hb]; exact h0
        have hu' : IsUnit (1 - a * b) := by
          by_contra hn
          have h2 : a * b ∈ maximalIdeal M.O := Ideal.mul_mem_right _ _ ha
          have h3 := add_mem ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)) h2
          rw [sub_add_cancel] at h3
          exact (maximalIdeal.isMaximal M.O).ne_top ((Ideal.eq_top_iff_one _).2 h3)
        have := hu'.map ψ
        rw [map_sub, map_one, h1, sub_self] at this
        exact not_isUnit_zero this
      by_contra aux_sym_1561
      have hmem : ψ a ∈ V := h_step_29165 a
      have hv1 : V.valuation (ψ a) = 1 :=
        le_antisymm ((V.valuation_le_one_iff _).2 hmem) (not_lt.1 aux_sym_1561)
      have aux_sym_8036 : ψ a ≠ 0 := fun h0 => by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
      have hinv : (ψ a)⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hv1, inv_one]
      exact hy (hloc.map_nonunit y (IsUnit.of_mul_eq_one (a := Subring.inclusion hle y) ⟨_, hinv⟩
        (Subtype.ext (mul_inv_cancel₀ aux_sym_8036))))
    have h_step_16311 : localRingAlgHomDef_2 M.O W := by
      refine ⟨fun c => (hW (ι c)).1.2 (h_step_29165 c), fun a ha => ?_⟩
      have hmem : algebraMap M.O M.K a ∈ W := (hW (ι a)).1.2 (h_step_29165 a)
      exact lt_of_le_of_ne ((W.valuation_le_one_iff _).2 hmem)
        fun h => (hψ a ha).ne ((hW (ι a)).2.1 h)
    exact hxV ((hW x').1.1 (hx W h_step_18222 h_step_16311))

def aux_sym_8606 (M : AuxNs400) (T : Set (ValuationSubring M.K)) (x : M.K) : Prop :=
  ∀ P ∈ T, ∀ W : ValuationSubring M.K, W ≤ P → localRingAlgHomDef_2 M.O W → x ∈ W

section
variable (M : AuxNs400) (A : Subalgebra M.F M.K)

def q (P : ValuationSubring M.K) (h : ∀ a ∈ A, a ∈ P) : Ideal A :=
  (maximalIdeal P).comap ((A.val.toRingHom).codRestrict P fun a => h a.1 a.2)

lemma aux_iff_lem_1246 (P : ValuationSubring M.K) (h : ∀ a ∈ A, a ∈ P) (a : A) :
    a ∈ q M A P h ↔ P.valuation a.1 < 1 :=
  Ideal.mem_comap.trans (P.valuation_lt_one_iff _)

instance h_step_38631 (P : ValuationSubring M.K) (h : ∀ a ∈ A, a ∈ P) : (q M A P h).IsPrime := by
  unfold q; infer_instance

lemma aux_ne_lem_44 (hfr : IsFractionRing A M.K) (P : ValuationSubring M.K) (h : ∀ a ∈ A, a ∈ P)
    (hP : P ≠ ⊤) : q M A P h ≠ ⊥ := by
  intro hq
  apply hP
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hvb : P.valuation b.1 = 1 := by
    refine le_antisymm ((P.valuation_le_one_iff _).2 (h _ b.2)) (not_lt.1 fun hlt => aux_sym_989 ?_)
    have : b ∈ q M A P h := (aux_iff_lem_1246 M A P h b).2 hlt
    rw [hq] at this
    exact (Submodule.mem_bot _).1 this
  rw [← P.valuation_le_one_iff, map_div₀]
  change P.valuation a.1 / P.valuation b.1 ≤ 1
  rw [hvb, div_one]
  exact (P.valuation_le_one_iff _).2 (h _ a.2)

variable (T : Set (ValuationSubring M.K)) (hA : ∀ P ∈ T, ∀ a ∈ A, a ∈ P)

def J : Ideal A := ⨅ i : T, q M A i.1 (hA i.1 i.2)

lemma aux_iff_lem_456 (a : A) : a ∈ J M A T hA ↔ ∀ P ∈ T, P.valuation a.1 < 1 := by
  simp only [J, Submodule.mem_iInf, aux_iff_lem_1246]
  exact ⟨fun h P hP => h ⟨P, hP⟩, fun h i => h i.1 i.2⟩

lemma aux_lem_2014 : (J M A T hA).IsRadical := by
  rintro a ⟨n, hn⟩
  simp only [J, Submodule.mem_iInf] at hn ⊢
  exact fun i => (h_step_38631 M A _ _).mem_of_pow_mem n (hn i)

lemma aeval_eq_lem_38 (a : A) (p : Polynomial M.O) :
    ((Polynomial.aeval a p : A) : M.K) = Polynomial.aeval a.1 p :=
  (Polynomial.aeval_algHom_apply (A.val.restrictScalars M.O) a p).symm

lemma of_ideal_lem_100 (a : A) (h : IsIntegral M.O (Ideal.Quotient.mk (J M A T hA) a)) :
    aux_sym_8606 M T a.1 := by
  obtain ⟨p, aux_sym_6094, hp⟩ := h
  replace aux_sym_6094 : p.Monic := aux_sym_6094
  have h1 : Polynomial.aeval a p ∈ J M A T hA := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk M.O,
      ← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Polynomial.aeval_def]
    exact hp
  intro P hP W h_step_18222 hW
  have hy := aux_lt_lem_185 h_step_18222 ((aux_iff_lem_456 M A T hA _).1 h1 P hP)
  rw [aeval_eq_lem_38] at hy
  have h_step_4077 : Polynomial.aeval a.1 p ∈ W := (W.valuation_le_one_iff _).1 hy.le
  let g : M.O →+* W := (algebraMap M.O M.K).codRestrict W hW.1
  have aux_sym_8921 : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.Monic.natDegree_eq_zero aux_sym_6094] at h0
    rw [h0, map_one, map_one] at hy
    exact lt_irrefl _ hy
  have aux_sym_398 : Polynomial.aeval a.1 (p.map g) = Polynomial.aeval a.1 p := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]; rfl
  have hint : IsIntegral W a.1 := by
    refine IsIntegral.of_aeval_monic (Polynomial.Monic.map g aux_sym_6094)
      (by rwa [Polynomial.Monic.natDegree_map aux_sym_6094]) ?_
    have : Polynomial.aeval a.1 p = algebraMap W M.K ⟨_, h_step_4077⟩ := rfl
    rw [aux_sym_398, this]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hz]
  exact z.2

lemma ideal_lem_37 (hC : ringHomDef_60) (hT : T.Finite) (h_step_50015 : ∀ P ∈ T, Over M.F P) (a : A)
    (h : aux_sym_8606 M T a.1) : IsIntegral M.O (Ideal.Quotient.mk (J M A T hA) a) := by
  classical
  have hex : ∀ i : T, ∃ p : Polynomial M.O, p.Monic ∧
      i.1.valuation (Polynomial.aeval a.1 p) < 1 :=
    fun i => aux_lem_5575 hC M i.1 (h_step_50015 i.1 i.2) a.1 (hA i.1 i.2 a a.2) (h i.1 i.2)
  choose p aux_sym_6094 h_step_40064 using hex
  have := hT.fintype
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ fun i _ => aux_sym_6094 i, ?_⟩
  rw [← Polynomial.aeval_def, ← Ideal.Quotient.mkₐ_eq_mk M.O, Polynomial.aeval_algHom_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  simp only [J, Submodule.mem_iInf]
  intro j
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine Ideal.mul_mem_right _ _ ((aux_iff_lem_1246 M A _ _ _).2 ?_)
  rw [aeval_eq_lem_38]
  exact h_step_40064 j

end

lemma aux_decl_21 (hBf : AuxStruct230) (h_step_48981 : auxDef_6337) (h_step_13802 : auxDef_5617) (h_step_21574 : auxDef_10529)
    (h_step_34371 : subalgebraDef_6) (M : AuxNs400) (Γ : aux_sym_2892 M) (P₀ : ValuationSubring M.K)
    (T : Set (ValuationSubring M.K)) (B : Subalgebra M.O M.K) (hB : SubalgebraStruct Γ P₀ T B) :
    idealSubalgebraDef_8 B T := by
  classical
  let A : Subalgebra M.F M.K := Algebra.adjoin M.F (B : Set M.K)
  have h_step_50015 : ∀ P ∈ T, Over M.F P := fun P hP => (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have h_step_35973 : ∀ P ∈ T, ∀ b ∈ B, b ∈ P := fun P hP b hb =>
    ((hB.mem b).1 hb).2 P (fun h => hB.off (h ▸ hP)) (h_step_50015 P hP)
  have hA : ∀ P ∈ T, ∀ a ∈ A, a ∈ P := by
    intro P hP
    let Ps : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := h_step_50015 P hP }
    have : A ≤ Ps := Algebra.adjoin_le fun b hb => h_step_35973 P hP b hb
    exact fun a ha => this ha
  have hAB : ∀ b ∈ B, b ∈ A := fun b hb => Algebra.subset_adjoin hb
  have h_step_38904 : ∀ b ∈ B, aux_sym_8606 M T b := by
    intro b hb P hP W h_step_18222 hW
    obtain ⟨Q, A', hg, hd⟩ := h_step_48981 M Γ W hW
    exact hd.1 (((h_step_13802 M Γ P₀ T B hB P hP W h_step_18222 hW).2 Q A' hg hd).1 hb)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_step_23770 : π ∈ maximalIdeal M.O := (mem_maximalIdeal _).2 hπ.not_isUnit
  have aux_sym_5293 : algebraMap M.O M.F π ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap M.O M.F), (IsFractionRing.injective M.O M.F).eq_iff]
    exact hπ.ne_zero
  have hinv : algebraMap M.F M.K (algebraMap M.O M.F π)⁻¹ * algebraMap M.O M.K π = 1 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, inv_mul_cancel₀ aux_sym_5293, map_one]
  have h_step_16278 : ∀ (r : M.O) (x : A), ((r • x : A) : M.K) = algebraMap M.O M.K r * x := fun r x => by
    rw [← Algebra.smul_def]; rfl
  have hsF : ∀ (r : M.F) (x : A), ((r • x : A) : M.K) = algebraMap M.F M.K r * x := fun r x => by
    rw [← Algebra.smul_def]; rfl
  have aux_sym_2075 : ∀ d : A, (∀ P ∈ T, ∀ W : ValuationSubring M.K, W ≤ P → localRingAlgHomDef_2 M.O W →
      W.valuation d.1 < 1) →
      π • ((algebraMap M.O M.F π)⁻¹ • d) = d ∧ aux_sym_8606 M T ((algebraMap M.O M.F π)⁻¹ • d).1 := by
    intro d hd
    refine ⟨Subtype.ext ?_, ?_⟩
    · rw [h_step_16278, hsF]
      linear_combination (d : M.K) * hinv
    · intro P hP W h_step_18222 hW
      obtain ⟨c, hc, y, hy, hdy⟩ := (h_step_13802 M Γ P₀ T B hB P hP W h_step_18222 hW).1 d.1 (hd P hP W h_step_18222 hW)
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hc
      obtain ⟨u, rfl⟩ := hc
      have : ((algebraMap M.O M.F π)⁻¹ • d : A).1 = algebraMap M.O M.K u * y := by
        rw [hsF, hdy, Algebra.smul_def, map_mul]
        linear_combination (algebraMap M.O M.K u * y) * hinv
      rw [this]
      exact W.mul_mem _ _ (hW.1 u) hy
  let incl : B →ₐ[M.O] A :=
    { toFun := fun b => ⟨b.1, hAB b.1 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let Q := J M A T hA
  let φ : B →ₐ[M.O] A ⧸ Q := (Ideal.Quotient.mkₐ M.O Q).comp incl
  have h_step_2030 : ∀ f : B, φ.rangeRestrict f = 0 ↔ incl f ∈ Q := fun f => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  refine ⟨RingHom.ker φ.rangeRestrict, fun f => ?_, ?_⟩
  · rw [RingHom.mem_ker, h_step_2030]
    exact aux_iff_lem_456 M A T hA (incl f)
  have hfr := hB.aux_sym_7162.fraction
  have := hB.aux_sym_7162.fld_1644
  have := hB.aux_sym_7162.finiteType
  have hmax : ∀ i : T, (q M A i.1 (hA i.1 i.2)).IsMaximal := fun i =>
    Ideal.IsPrime.isMaximal inferInstance
      (aux_ne_lem_44 M A hfr i.1 (hA i.1 i.2) (hB.place i.1 (Set.mem_insert_of_mem _ i.2)).2)
  have hfin : ∀ i : T, Module.Finite M.F (A ⧸ q M A i.1 (hA i.1 i.2)) := fun i => by
    have := hmax i
    let : Field (A ⧸ q M A i.1 (hA i.1 i.2)) := Ideal.Quotient.field _
    have : Algebra.FiniteType M.F (A ⧸ q M A i.1 (hA i.1 i.2)) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ M.F _)
        (Ideal.Quotient.mkₐ_surjective _ _)
    exact finite_of_finite_type_of_isJacobsonRing M.F _
  have := hB.finite.to_subtype
  let χ : A ⧸ Q →ₐ[M.F] ∀ i : T, A ⧸ q M A i.1 (hA i.1 i.2) :=
    Ideal.Quotient.liftₐ Q (AlgHom.pi fun i => Ideal.Quotient.mkₐ M.F _) fun a ha =>
      funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 ((Submodule.mem_iInf _).1 ha i)
  have hχ : Function.Injective χ := by
    refine (injective_iff_map_eq_zero χ).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.2 ((Submodule.mem_iInf _).2 fun i => ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hx i)
  have : FiniteDimensional M.F (A ⧸ Q) := FiniteDimensional.of_injective χ.toLinearMap hχ
  have : IsReduced (A ⧸ Q) := (Ideal.isRadical_iff_quotient_reduced _).1 (aux_lem_2014 M A T hA)
  have hint : ∀ a : A, aux_sym_8606 M T a.1 → IsIntegral M.O (Ideal.Quotient.mk Q a) :=
    ideal_lem_37 M A T hA hBf.aux_sym_6663 hB.finite h_step_50015
  have h_step_52168 : ∀ a : A, IsIntegral M.O (Ideal.Quotient.mk Q a) → aux_sym_8606 M T a.1 :=
    of_ideal_lem_100 M A T hA
  have h_step_32698 : φ.range ≤ integralClosure M.O (A ⧸ Q) := by
    rintro _ ⟨b, rfl⟩
    exact hint (incl b) (h_step_38904 b.1 b.2)
  have hlift : ∀ e ∈ integralClosure M.O (A ⧸ Q), ∃ c ∈ φ.range,
      ∃ e' ∈ integralClosure M.O (A ⧸ Q), e = c + π • e' := by
    intro e he
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
    have ha := h_step_52168 a he
    obtain ⟨b, h_step_12549, hb⟩ := h_step_21574 M Γ P₀ T B hB a.1 ha
    obtain ⟨aux_sym_4595, hg⟩ := aux_sym_2075 (a - incl ⟨b, h_step_12549⟩) hb
    refine ⟨φ ⟨b, h_step_12549⟩, ⟨⟨b, h_step_12549⟩, rfl⟩, Ideal.Quotient.mk Q _, hint _ hg, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk M.O, ← map_smul, aux_sym_4595]
    change _ = Ideal.Quotient.mkₐ M.O Q (incl ⟨b, h_step_12549⟩) + _
    rw [← map_add, add_sub_cancel]
  have hsq : ∀ e ∈ integralClosure M.O (A ⧸ Q), ∀ e' ∈ integralClosure M.O (A ⧸ Q),
      e ^ 2 = π • e' → ∃ e'' ∈ integralClosure M.O (A ⧸ Q), e = π • e'' := by
    intro e he e' aux_sym_7719 h2
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective e'
    have ha := h_step_52168 a he
    have ha' := h_step_52168 a' aux_sym_7719
    have aux_sym_5952 : a ^ 2 - π • a' ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk M.O, map_sub, map_pow,
        map_smul, Ideal.Quotient.mkₐ_eq_mk, h2, sub_self]
    have aux_sym_6589 : ∀ P ∈ T, ∀ W : ValuationSubring M.K, W ≤ P → localRingAlgHomDef_2 M.O W →
        W.valuation a.1 < 1 := by
      intro P hP W h_step_18222 hW
      have h1 := aux_lt_lem_185 h_step_18222 ((aux_iff_lem_456 M A T hA _).1 aux_sym_5952 P hP)
      have h3 : W.valuation (algebraMap M.O M.K π * a'.1) < 1 := by
        rw [map_mul]
        exact mul_lt_one_of_lt_of_le (hW.2 π h_step_23770) ((W.valuation_le_one_iff _).2 (ha' P hP W h_step_18222 hW))
      have h4 : ((a ^ 2 - π • a' : A) : M.K) + algebraMap M.O M.K π * a'.1 = a.1 ^ 2 := by
        rw [Subalgebra.coe_sub, h_step_16278, Subalgebra.coe_pow, sub_add_cancel]
      have h5 : W.valuation (a.1 ^ 2) < 1 := by
        rw [← h4]; exact W.valuation.map_add_lt h1 h3
      by_contra aux_sym_1561
      have hv1 : W.valuation a.1 = 1 :=
        le_antisymm ((W.valuation_le_one_iff _).2 (ha P hP W h_step_18222 hW)) (not_lt.1 aux_sym_1561)
      rw [map_pow, hv1, one_pow] at h5
      exact lt_irrefl _ h5
    obtain ⟨aux_sym_4595, hg⟩ := aux_sym_2075 a aux_sym_6589
    refine ⟨Ideal.Quotient.mk Q _, hint _ hg, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk M.O, ← map_smul, aux_sym_4595]
  have h_step_49859 := h_step_34371 M.O M.F M.h_step_55142 M.h_step_4349 (A ⧸ Q) φ.range π hπ h_step_32698 hlift hsq
  let e := Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective
  have := h_step_49859.1
  have := h_step_49859.2
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Algebra.FormallyUnramified.of_equiv e.symm⟩

end AuxNs2697

theorem AuxNs2697 : auxDef_5990 := fun hBf h_step_48981 h_step_13802 h_step_21574 h_step_34371 M Γ P₀ T B hB =>
  AuxNs2697.aux_decl_21 hBf h_step_48981 h_step_13802 h_step_21574 h_step_34371 M Γ P₀ T B hB

end aux_sym_5167.AuxNs2369
