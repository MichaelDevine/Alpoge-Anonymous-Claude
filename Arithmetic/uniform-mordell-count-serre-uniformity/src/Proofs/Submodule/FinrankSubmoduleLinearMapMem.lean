import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4924

variable {M : AuxNs400}

theorem aux_mem_lem_2354 {ψ : M.K} {P : ValuationSubring M.K} (hP : Over M.F P) (hψ : ψ ∉ P)
    {b : M.K} (hb : b ∈ aux_sym_354 M.F ψ⁻¹) : b ∈ P := by
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hψ
  let P' : Subalgebra M.F M.K :=
    { carrier := P
      mul_mem' := fun hx hy => P.mul_mem _ _ hx hy
      add_mem' := fun hx hy => P.add_mem _ _ hx hy
      algebraMap_mem' := hP }
  have hle : Algebra.adjoin M.F {ψ⁻¹} ≤ P' := Algebra.adjoin_le (by simpa [P'] using hinv)
  have hsub : ∀ x ∈ Algebra.adjoin M.F {ψ⁻¹}, x ∈ P := fun x hx => by simpa [P'] using hle hx
  let _ : Algebra (Algebra.adjoin M.F {ψ⁻¹}) P := RingHom.toAlgebra
    ((Algebra.adjoin M.F {ψ⁻¹}).val.toRingHom.codRestrict P.toSubring (fun x => hsub _ x.2))
  have : IsScalarTower (Algebra.adjoin M.F {ψ⁻¹}) P M.K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) b := hb
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h1.tower_top (A := P))
  exact y.2

theorem of_subalgebra_lem_46 {ψ x y : M.K} {A : Subalgebra M.O M.K} (hx : auxDef_2247 ψ A x)
    (hy : auxDef_2247 ψ A y) : auxDef_2247 ψ A (x + y) := fun P hP hA hψ => by
  rw [mul_add]; exact P.add_mem _ _ (hx P hP hA hψ) (hy P hP hA hψ)

theorem of_subalgebra_lem_19 {ψ r : M.K} {A : Subalgebra M.O M.K} (hr : r ∈ aux_sym_354 M.F ψ⁻¹) :
    auxDef_2247 ψ A (ψ⁻¹ * r) := fun P hP _ hψ => by
  have h0 : ψ ≠ 0 := fun h => hψ (h ▸ P.zero_mem)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]; exact aux_mem_lem_2354 hP hψ hr

def S (A : Subalgebra M.O M.K) (ψ : M.K) : Subalgebra M.O (aux_sym_354 M.F ψ⁻¹) where
  carrier := {b | ∃ a ∈ A, auxDef_2247 ψ A (b.1 - a)}
  mul_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a * a', A.mul_mem ha ha', fun P hP hA hψ => ?_⟩
    have e : ψ * ((b * b').1 - a * a') = b.1 * (ψ * (b'.1 - a')) + a' * (ψ * (b.1 - a)) := by
      simp only [Subalgebra.coe_mul]; ring
    rw [e]
    exact P.add_mem _ _ (P.mul_mem _ _ (aux_mem_lem_2354 hP hψ b.2) (hb' P hP hA hψ))
      (P.mul_mem _ _ (hA ha') (hb P hP hA hψ))
  add_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a + a', A.add_mem ha ha', ?_⟩
    have e : (b + b').1 - (a + a') = (b.1 - a) + (b'.1 - a') := by
      simp only [Subalgebra.coe_add]; ring
    rw [e]; exact of_subalgebra_lem_46 hb hb'
  algebraMap_mem' c := by
    refine ⟨algebraMap M.O M.K c, A.algebraMap_mem c, fun P _ _ _ => ?_⟩
    rw [Subalgebra.coe_algebraMap, sub_self, mul_zero]
    exact P.zero_mem

theorem aux_lem_242 (ψ : M.K) : ψ⁻¹ ∈ aux_sym_354 M.F ψ⁻¹ := by
  show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
  exact isIntegral_algebraMap (x := (⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
    Algebra.adjoin M.F {ψ⁻¹}))

abbrev I (ψ : M.K) : Ideal (aux_sym_354 M.F ψ⁻¹) := Ideal.span {⟨ψ⁻¹, aux_lem_242 ψ⟩}

theorem aux_iff_lem_69 {A : Subalgebra M.O M.K} {ψ : M.K} {b : aux_sym_354 M.F ψ⁻¹} :
    b ∈ S A ψ ↔ ∃ a ∈ A, auxDef_2247 ψ A (b.1 - a) := Iff.rfl

theorem aux_sym_4974 {A : Subalgebra M.O M.K} {ψ : M.K} {b : aux_sym_354 M.F ψ⁻¹} (hb : b ∈ I ψ) :
    b ∈ S A ψ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨0, A.zero_mem, ?_⟩
  rw [sub_zero, Subalgebra.coe_mul, mul_comm]
  exact of_subalgebra_lem_19 r.2

end AuxNs4924

theorem AuxNs4924 : auxDef_438 := by
  intro h_step_7988 h_step_2609 h_step_12883 h_step_17875 h_step_31943 h_step_45409 M ι _ Γ Q A ψ hA hinj hψ a ha
  have hψ' : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  let R := aux_sym_354 M.F ψ⁻¹
  let E := R ⧸ AuxNs4924.I ψ
  have hfin : FiniteDimensional M.F E := by
    have hK := (h_step_7988 M.F M.K M.function.1).1 _ hψ'
    have hr := ((h_step_2609 M.F M.K M.function.1) _ hψ').2.2.2.2
    have hpos : 0 < Module.finrank M.F (Quot (aux_sym_354 M.F ψ⁻¹).toSubmodule
        ((aux_sym_354 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) := by
      rw [hr]; exact Module.finrank_pos
    have := Module.finite_of_finrank_pos hpos
    let f : (aux_sym_354 M.F ψ⁻¹).toSubmodule →ₗ[M.F] E :=
      (Ideal.Quotient.mkₐ M.F (AuxNs4924.I ψ)).toLinearMap ∘ₗ
        { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hf : ((aux_sym_354 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
        (aux_sym_354 M.F ψ⁻¹).toSubmodule ≤ LinearMap.ker f := by
      rintro ⟨x, hx⟩ h
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp h
      simp only [LinearMap.mem_ker, f, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_span_singleton'.mpr ⟨(⟨z, hz⟩ : aux_sym_354 M.F ψ⁻¹), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul]
      rw [mul_comm]; exact hzx
    refine Module.Finite.of_surjective (Submodule.liftQ _ f hf) ?_
    intro e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    exact ⟨Submodule.Quotient.mk ⟨b.1, b.2⟩, rfl⟩
  let C : ι → Subalgebra M.O E := fun i =>
    (AuxNs4924.S (A i) ψ).map (Ideal.Quotient.mkₐ M.O (AuxNs4924.I ψ))
  have h_step_14939 : ∀ i (b : aux_sym_354 M.F ψ⁻¹), Ideal.Quotient.mk (AuxNs4924.I ψ) b ∈ C i →
      b ∈ AuxNs4924.S (A i) ψ := by
    intro i b hb
    obtain ⟨s, hs, aux_sym_8090⟩ := Subalgebra.mem_map.mp hb
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at aux_sym_8090
    have h1 := Subalgebra.sub_mem _ hs (AuxNs4924.aux_sym_4974 (A := A i) aux_sym_8090)
    rwa [sub_sub_cancel] at h1
  have h_step_26873 : ∀ i (e : E), ∃ c : M.O, c ≠ 0 ∧ c • e ∈ C i := by
    intro i e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨c, hc, a', ha', aux_sym_6589⟩ := (h_step_31943 M (Γ i) (Q i) (A i) ψ (hA i) hψ).1 b.1 b.2
    refine ⟨c, hc, Subalgebra.mem_map.mpr ⟨c • b, AuxNs4924.aux_iff_lem_69.mpr ⟨a', ha', ?_⟩, ?_⟩⟩
    · rw [Subalgebra.coe_smul]; exact aux_sym_6589
    · exact map_smul (Ideal.Quotient.mkₐ M.O (AuxNs4924.I ψ)) c b
  have h_step_16059 : Pairwise fun i j => C i ⊔ C j = ⊤ := by
    intro i j hij
    by_contra aux_sym_8036
    obtain ⟨Ω, _, χ, w, hχ, hD, hm⟩ := h_step_17875 M.O M.F E (C i ⊔ C j)
      (fun e => (h_step_26873 i e).imp fun c hc => ⟨hc.1, le_sup_left (a := C i) hc.2⟩) aux_sym_8036
    apply hij; apply hinj
    refine h_step_45409 M (Γ i) (Γ j) (Q i) (Q j) (A i) (A j) ψ Ω (χ.comp (Ideal.Quotient.mk _)) w
      (hA i) (hA j) hψ (hχ.comp Ideal.Quotient.mk_surjective) ?_ ?_ ?_ ?_
    · intro b hb
      have : b = ⟨ψ⁻¹, AuxNs4924.aux_lem_242 ψ⟩ := Subtype.ext hb
      subst this
      show χ (Ideal.Quotient.mk _ _) = 0
      have h0 : Ideal.Quotient.mk (AuxNs4924.I ψ) ⟨ψ⁻¹, AuxNs4924.aux_lem_242 ψ⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, map_zero]
    · intro b c hc hb
      have : b = algebraMap M.O (aux_sym_354 M.F ψ⁻¹) c :=
        Subtype.ext (by rw [hb, Subalgebra.coe_algebraMap])
      subst this
      rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap]; exact hm c hc
    · intro b a' ha' aux_sym_6589
      exact hD _ (le_sup_left (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, AuxNs4924.aux_iff_lem_69.mpr ⟨a', ha', aux_sym_6589⟩, rfl⟩))
    · intro b a' ha' aux_sym_6589
      exact hD _ (le_sup_right (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, AuxNs4924.aux_iff_lem_69.mpr ⟨a', ha', aux_sym_6589⟩, rfl⟩))
  choose c hc hca using ha
  choose b hb aux_sym_6589 _ using fun i =>
    (h_step_31943 M (Γ i) (Q i) (A i) ψ (hA i) hψ).2 (a i) (c i) 0 (hc i) (hca i)
  obtain ⟨e, he⟩ := h_step_12883 M.O M.F E ι C h_step_26873 h_step_16059
    (fun i => Ideal.Quotient.mk (AuxNs4924.I ψ) ⟨b i, hb i⟩)
  obtain ⟨aux_sym_3389, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨aux_sym_3389.1, aux_sym_3389.2, fun i => ?_⟩
  have h1 := h_step_14939 i (aux_sym_3389 - ⟨b i, hb i⟩) (by rw [map_sub]; exact he i)
  obtain ⟨a', ha', hv'⟩ := AuxNs4924.aux_iff_lem_69.mp h1
  refine ⟨a', ha', ?_⟩
  have h2 := AuxNs4924.of_subalgebra_lem_46 hv' (aux_sym_6589 i)
  convert h2 using 1
  rw [AddSubgroupClass.coe_sub]; ring

end aux_sym_5167.AuxNs2369
