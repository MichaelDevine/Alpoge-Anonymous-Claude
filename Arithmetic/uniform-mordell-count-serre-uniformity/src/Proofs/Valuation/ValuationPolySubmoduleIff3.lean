import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs2167

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_556 {W : ValuationSubring K} (hW : Over k W) (τ f : K) :
    f ∈ aux_decl_65 k W τ ↔ W.valuation f ≤ W.valuation τ := by
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (hW c)) hx).trans_eq (one_mul _)

theorem aux_lem_15670 {s : K} (hs : Transcendental k s) : s⁻¹ ∉ aux_sym_354 k s := by
  intro h
  let R := Algebra.adjoin k {s}
  let x : R := ⟨s, Algebra.self_mem_adjoin_singleton k s⟩
  have hx : ¬ IsUnit x := by
    intro hu
    have h2 : IsUnit ((Polynomial.algEquivOfTranscendental k s hs).symm x) := hu.map _
    rw [Polynomial.algEquivOfTranscendental_symm_gen] at h2
    exact Polynomial.not_isUnit_X h2
  obtain ⟨P, hP, hxP⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure R K) P (by
      intro y hy
      rw [RingHom.mem_ker] at hy
      have hy' : (y : K) = 0 := by simpa using congrArg Subtype.val hy
      have : y = 0 := Subtype.ext hy'
      rw [this]; exact P.zero_mem)
  have hxQ : algebraMap R (integralClosure R K) x ∈ Q := by
    have : x ∈ Ideal.under R Q := hQP ▸ hxP (Ideal.subset_span rfl)
    exact this
  have h1 : algebraMap R (integralClosure R K) x * ⟨s⁻¹, h⟩ = 1 := by
    apply Subtype.ext
    simp [x, hs.ne_zero]
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (h1 ▸ Q.mul_mem_right _ hxQ))

theorem aux_mem_lem_1779 {W : ValuationSubring K} (hW : Over k W) {f : K}
    (hf : IsAlgebraic k f) : f ∈ W := by
  obtain ⟨p, hp, hpf⟩ := hf.isIntegral
  let φ : k →+* W := (algebraMap k K).codRestrict W hW
  have hint : IsIntegral W f := ⟨p.map φ, hp.map φ, by
    rw [Polynomial.eval₂_map]; convert hpf; exact RingHom.ext fun _ => rfl⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem aux_exists_lem_187 {f : K} (hf : Transcendental k f) :
    ∃ W : ValuationSubring K, Over k W ∧ f ∉ W := by
  have hs : Transcendental k f⁻¹ := fun h => hf (IsAlgebraic.inv_iff.1 h)
  have hn := aux_lem_15670 hs
  rw [inv_inv] at hn
  have : IsIntegrallyClosedIn (aux_sym_354 k f⁻¹).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin k {f⁻¹}) K).toSubring K)
  obtain ⟨V, hV, h_step_6581⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (aux_sym_354 k f⁻¹).toSubring) hn
  exact ⟨V, fun c => hV ((aux_sym_354 k f⁻¹).algebraMap_mem c), h_step_6581⟩

theorem aux_lem_520 {R : Subalgebra k K} (hR : SubalgebraStruct2 R) (I : Ideal R) (hI : I ≠ ⊥) :
    Module.Finite k (R ⧸ I) := by
  have := hR.fld_1644
  have := hR.finiteType
  have : Algebra.FiniteType k (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)
  refine (Module.finite_iff_krullDimLE_zero k (R ⧸ I)).2
    (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J aux_sym_5952 => ?_)
  have hJ1 : J.IsPrime := aux_sym_5952.1.1
  exact Ring.DimensionLEOne.maximalOfPrime (fun h => hI (le_bot_iff.1 (h ▸ aux_sym_5952.1.2))) hJ1

def aux_decl_323 (R : Subalgebra k K) (W : ValuationSubring K) (h_step_28865 : (R : Set K) ⊆ W) (τ : K) :
    Ideal R where
  carrier := {r | W.valuation (r : K) ≤ W.valuation τ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at *
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul] at *
    rw [Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (h_step_28865 c.2)) hx).trans_eq (one_mul _)

theorem iff_of_subalgebra_lem_10 {R : Subalgebra k K} {W : ValuationSubring K} {h_step_28865 : (R : Set K) ⊆ W} {τ : K}
    (r : R) : r ∈ aux_decl_323 R W h_step_28865 τ ↔ W.valuation (r : K) ≤ W.valuation τ := Iff.rfl

theorem of_subalgebra_lem_33 {R : Subalgebra k K} (hR : SubalgebraStruct2 R) {W : ValuationSubring K}
    (hW : Over k W) (h_step_28865 : (R : Set K) ⊆ W)
    (hunit : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) {τ : K} (hτ : τ ≠ 0) :
    FiniteDimensional k (Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ)) := by
  have := hR.fld_1644
  have := hR.fraction
  let I := aux_decl_323 R W h_step_28865 τ
  have hI : I ≠ ⊥ := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) τ
    have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have h_step_44602 : ((b : R) : K) ≠ 0 := fun h => hb (Subtype.ext h)
    have hab' : τ * ((b : R) : K) = (a : K) := hab
    intro hbot
    have ha : a ∈ I := by
      change W.valuation (a : K) ≤ W.valuation τ
      rw [← hab', Valuation.map_mul]
      exact (mul_le_mul' le_rfl ((W.valuation_le_one_iff _).2 (h_step_28865 (b : R).2))).trans_eq
        (mul_one _)
    rw [hbot, Ideal.mem_bot] at ha
    rw [ha] at hab'
    exact hτ ((mul_eq_zero.1 hab').resolve_right h_step_44602)
  have := aux_lem_520 hR I hI
  let e : R →ₗ[k] aux_decl_65 k W 1 :=
    { toFun := fun r => ⟨r, (aux_lem_556 hW 1 r).2 (by
        rw [map_one]; exact (W.valuation_le_one_iff _).2 (h_step_28865 r.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[k] Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ) := (Submodule.mkQ _).comp e
  have aux_sym_5181 : I.restrictScalars k ≤ LinearMap.ker f := by
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (r : K) ∈ aux_decl_65 k W τ
    exact (aux_lem_556 hW τ r).2 hr
  have : Module.Finite k (R ⧸ I.restrictScalars k) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I).symm
  refine Module.Finite.of_surjective ((I.restrictScalars k).liftQ f aux_sym_5181) ?_
  intro q
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h_step_11129 : g ∈ W := (W.valuation_le_one_iff _).1 (by simpa using (aux_lem_556 hW 1 g).1 hg)
  obtain ⟨s, h_step_2664, hs1, hsg⟩ := hunit g h_step_11129
  let m := LinearMap.mulLeft k (Ideal.Quotient.mk I ⟨s, h_step_2664⟩)
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx' : (⟨s, h_step_2664⟩ * r : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hx
    rw [iff_of_subalgebra_lem_10, MulMemClass.coe_mul, Valuation.map_mul] at hx'
    rw [iff_of_subalgebra_lem_10]
    rwa [hs1, one_mul] at hx'
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) (Ideal.Quotient.mk I ⟨s * g, hsg⟩)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Submodule.Quotient.mk r, ?_⟩
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change ((r : K) - g) ∈ aux_decl_65 k W τ
  rw [aux_lem_556 hW]
  have hd : (⟨s, h_step_2664⟩ * r - ⟨s * g, hsg⟩ : R) ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul]; exact hx
  rw [iff_of_subalgebra_lem_10, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at hd
  change W.valuation (s * (r : K) - s * g) ≤ _ at hd
  rwa [← mul_sub, Valuation.map_mul, hs1, one_mul] at hd

theorem of_linear_map_lem_20 (hO : subringDef_28) {t : K} (ht : Transcendental k t)
    (hA : SubalgebraStruct2 (aux_sym_354 k t))
    (hfin : FiniteDimensional k (Quot (aux_sym_354 k t).toSubmodule
      ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t)))) :
    FiniteDimensional k (algebraicClosure k K) := by
  have hmem : ∀ x : K, IsAlgebraic k x → x ∈ aux_sym_354 k t := fun x hx =>
    (hO K (aux_sym_354 k t).toSubring hA.fld_1644 hA.fraction).1 _ le_rfl x
      (fun W hW => aux_mem_lem_1779 (fun c => hW ((aux_sym_354 k t).algebraMap_mem c)) hx)
  let e : algebraicClosure k K →ₗ[k] (aux_sym_354 k t).toSubmodule :=
    { toFun := fun x => ⟨x, hmem x (mem_algebraicClosure_iff.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : algebraicClosure k K →ₗ[k] Quot (aux_sym_354 k t).toSubmodule
      ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t)) := (Submodule.mkQ _).comp e
  refine Module.Finite.of_injective q ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  change (x : K) ∈ (aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t) at hx
  obtain ⟨a, ha, hax⟩ := hx
  rw [LinearMap.mulLeft_apply] at hax
  by_contra hx0
  have h_step_54125 : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hax; exact h_step_54125 hax.symm
  have hinv : (x : K)⁻¹ ∈ aux_sym_354 k t :=
    hmem _ (IsAlgebraic.inv_iff.2 (mem_algebraicClosure_iff.1 x.2))
  apply aux_lem_15670 ht
  have : t⁻¹ = a * (x : K)⁻¹ := by
    rw [← hax]; field_simp [ht.ne_zero, ha0]
  rw [this]
  exact (aux_sym_354 k t).mul_mem ha hinv

end AuxNs2167

theorem AuxNs2167 : auxDef_10075 := by
  intro hS hO k K _ _ _ _ hK
  obtain ⟨t, ht, hfin⟩ := id hK
  obtain ⟨⟨hA, hB, hcov⟩, -, -, -, hrank⟩ := hS k K hK t ht
  have h_step_37086 := hO K (aux_sym_354 k t).toSubring hA.fld_1644 hA.fraction
  have h_step_25589 := hO K (aux_sym_354 k t⁻¹).toSubring hB.fld_1644 hB.fraction
  have hQ : FiniteDimensional k (Quot (aux_sym_354 k t).toSubmodule
      ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t))) := by
    apply Module.finite_of_finrank_pos
    rw [hrank]
    exact Module.finrank_pos
  refine ⟨fun f => ?_, fun f => ⟨fun h => ?_, fun h W hW => AuxNs2167.aux_mem_lem_1779 hW h⟩,
    AuxNs2167.of_linear_map_lem_20 hO ht hA hQ, fun W hW => ?_⟩
  · refine ((h_step_37086.2.1 f).union (h_step_25589.2.1 f)).subset ?_
    rintro W ⟨hW, h_step_44254⟩
    rcases hcov W hW with h | h
    exacts [Or.inl ⟨h, h_step_44254⟩, Or.inr ⟨h, h_step_44254⟩]
  · by_contra hna
    obtain ⟨W, hW, h_step_44254⟩ := AuxNs2167.aux_exists_lem_187 (k := k) (f := f) hna
    exact h_step_44254 (h W hW)
  · have key : ∀ R : Subalgebra k K, SubalgebraStruct2 R → (R : Set K) ⊆ W →
        (∀ C, R.toSubring ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) →
          f ∈ C) ∧ (∀ f, {W : ValuationSubring K | (R : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧
          (∀ W : ValuationSubring K, (R : Set K) ⊆ W → (∀ f ∈ W, ∃ s ∈ R.toSubring,
            W.valuation s = 1 ∧ s * f ∈ R.toSubring) ∧
            (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)) →
        (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧
          ∀ τ : K, (∀ f, f ∈ aux_decl_65 k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
            (τ ≠ 0 → FiniteDimensional k (Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ))) := by
      intro R hR h_step_28865 h_step_4755
      exact ⟨(h_step_4755.2.2 W h_step_28865).2, fun τ => ⟨AuxNs2167.aux_lem_556 hW τ,
        fun hτ => AuxNs2167.of_subalgebra_lem_33 hR hW h_step_28865 (h_step_4755.2.2 W h_step_28865).1 hτ⟩⟩
    rcases hcov W hW with h | h
    exacts [key _ hA h h_step_37086, key _ hB h h_step_25589]

end aux_sym_5167.AuxNs2369
