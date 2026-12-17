import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open CategoryTheory AlgebraicGeometry AuxStruct314 in
theorem mem_of_ring_hom_alg_hom_lem_7 (hS : auxDef_11446) (hR : AuxNs206) {Φ : AuxStruct314} {E : Type} [Field E]
    (φ : Φ.aux_sym_2892 E) (P : Φ.AuxStruct203) (L : Type) [Field L] [Algebra E L] (t : P.A →+* E)
    (ρ : P.B →+* L) (ht : ∀ g, schemeDef_249 φ.t (V := P.V) g (t g))
    (hρ : ρ.comp (algebraMap P.A P.B) = (algebraMap E L).comp t) : aux_sym_234 φ.q ∈ P.U := by
  obtain ⟨p, hp, -⟩ := (hS Φ.X P.U L).2 P.affine ρ
  obtain ⟨hpU, -⟩ := hp 1
  have h1 : ∀ g : P.A, schemeDef_249 (p ≫ Φ.π) (V := P.V) g ((algebraMap E L).comp t g) := by
    intro g
    rw [← hρ]
    exact (((hS Φ.X P.U L).1 p).2.2 Φ.T Φ.π P.V P.le g _ hpU).1 (hp _)
  have h2 : ∀ g : P.A,
      schemeDef_249 (spec (algebraMap E L) ≫ φ.t) (V := P.V) g ((algebraMap E L).comp t g) :=
    fun g => ((hS Φ.T P.V E).1 φ.t).2.1 L (algebraMap E L) g _ (ht g)
  have heq : p ≫ Φ.π = spec (algebraMap E L) ≫ φ.t :=
    ((hS Φ.T P.V L).2 P.fld_774 ((algebraMap E L).comp t)).unique h1 h2
  have hq : aux_sym_234 (φ.isPullback.lift p _ heq ≫ φ.i) ∈ P.U := by
    rw [φ.isPullback.lift_fst]
    exact hpU
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U :=
    (genericPoint_specializes (aux_sym_234 (φ.isPullback.lift p _ heq))).mem_open
      (φ.i ⁻¹ᵁ P.U).isOpen hq
  show aux_sym_234 (schemeDef_143 φ.C.X ≫ φ.i) ∈ P.U
  rw [(hR φ.C.X Φ.X φ.i).1]
  exact hg

theorem aux_lem_3697 : auxDef_669 := by
  intro _ hS hR hA hF Φ E _ _ φ P L _ _ t ρ ht hgen aux_sym_6778
  have hU := mem_of_ring_hom_alg_hom_lem_7 hS hR φ P L t ρ ht hgen.1
  obtain ⟨t₀, ρ₀, hr⟩ := (hF Φ E φ P).1 hU
  obtain ⟨-, h_step_40528, h_step_6366, huniv⟩ := (hF Φ E φ P).2 t₀ ρ₀ hr
  obtain ⟨hV, -⟩ := ht 0
  obtain ⟨ψ, hψ⟩ := ((hS Φ.T P.V E).1 φ.t).1 hV
  have h_step_36891 : t₀ = t := RingHom.ext fun g =>
    (((hψ g).1 _).1 (hr.2.1 g)).symm.trans (((hψ g).1 _).1 (ht g))
  subst h_step_36891
  obtain ⟨μ, hμ⟩ := huniv L ρ hgen.1
  have h_step_10155 := hA E φ.C _ _ h_step_40528 h_step_6366
  have := h_step_10155.fld_1644
  have := h_step_10155.finiteType
  have := h_step_10155.fraction
  have aux_sym_5181 : RingHom.ker μ = ⊥ := by
    by_contra aux_sym_8036
    have : (RingHom.ker μ).IsMaximal := (RingHom.ker_isPrime μ).isMaximal aux_sym_8036
    let := Ideal.Quotient.field (RingHom.ker μ)
    have : Algebra.FiniteType E (_ ⧸ RingHom.ker μ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E _)
        (Ideal.Quotient.mkₐ_surjective E _)
    have := finite_of_finite_type_of_isJacobsonRing E (_ ⧸ RingHom.ker μ)
    have : Algebra.IsIntegral E (_ ⧸ RingHom.ker μ) := Algebra.IsIntegral.of_finite E _
    have hint : ∀ x, IsIntegral E (μ x) := fun x => by
      rw [← Ideal.kerLiftAlg_mk]
      exact (Algebra.IsIntegral.isIntegral _).map _
    have htop : algebraicClosure E L = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact hint _
    exact (Algebra.transcendental_iff_not_isAlgebraic.1 aux_sym_6778)
      ((algebraicClosure.eq_top_iff E L).1 htop)
  have hinj : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun x hx => by
    have hx' : x ∈ RingHom.ker μ := hx
    rw [aux_sym_5181] at hx'
    exact hx'
  let f : φ.C.field →ₐ[E] L := IsFractionRing.liftAlgHom (K := φ.C.field) hinj
  have hsurj : Function.Surjective f := by
    have htop : f.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact ⟨_, IsFractionRing.lift_algebraMap hinj _⟩
    intro y
    have hy : y ∈ f.fieldRange := htop ▸ IntermediateField.mem_top
    exact hy
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, hsurj⟩⟩

end aux_sym_5167.AuxNs2369.AuxNs409
