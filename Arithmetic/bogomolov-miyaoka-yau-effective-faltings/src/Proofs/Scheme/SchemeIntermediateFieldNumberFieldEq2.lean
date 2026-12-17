import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs2892

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_eq_lem_3543 (m : ℕ) (a : K) (ω : Ω[K⁄F]) :
    AuxNs2369.aux_decl_196 F m (a • ω) = a ^ m • AuxNs2369.aux_decl_196 F m ω := by
  unfold AuxNs2369.aux_decl_196
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F]))
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem aux_mem_lem_1394 (A : Set K) (ω : Ω[K⁄F]) (h : ω ∈ AuxNs2369.submoduleDef_49 F A) :
    AuxNs2369.aux_decl_196 F 1 ω ∈ AuxNs2369.pluriformsOn_2 F 1 A := by
  let L := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Ω[K⁄F]) 0).symm
  have hL : ∀ x, L x = AuxNs2369.aux_decl_196 F 1 x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1)) x
  rw [← hL]
  refine Submodule.span_induction (p := fun x _ => L x ∈ AuxNs2369.pluriformsOn_2 F 1 A)
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨c, hc, u, hu, rfl⟩
    rw [map_smul, hL]
    exact Submodule.subset_span ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hx

end AuxNs2892

theorem AuxNs2892 : auxDef_1322 := by
  intro aux_sym_6199 F _ _ C t ht
  obtain ⟨aux_sym_3753, e, he⟩ := aux_sym_6199.fld_1081 F C
  have hsep := aux_sym_6199.aux_sym_4098 F C.field aux_sym_3753
  have : FiniteDimensional F⟮t⟯ C.field := hsep.1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  have hst : auxDef_12956 F t := ⟨ht, inferInstance⟩
  have hb := hsep.2.2 t hst
  let E : C.field ≃ₗ[C.field] Ω[C.field⁄F] :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.field _ (D F _ t)) hb
  let d : Derivation F C.field C.field :=
    (E.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F _)
  have hd : ∀ u, d u • D F _ t = D F _ u := fun u => E.apply_symm_apply (D F _ u)
  have h_step_31441 : ∀ P : Set C.field → Prop,
      (∀ x : C.X, P (aux_sym_5398 x)) ↔
        ∀ W : ValuationSubring C.field, AuxNs2369.Over F W → P W := by
    intro P
    constructor
    · intro h W hW
      have h1 := he (e.symm ⟨W, hW⟩)
      rw [e.apply_symm_apply] at h1
      replace h1 := h1.1
      have h2 := h (e.symm ⟨W, hW⟩)
      rw [← h1] at h2
      exact h2
    · intro h x
      have h1 := h (e x).1 (e x).2
      rw [← (he x).1]
      exact h1
  have hloc : ∀ W : ValuationSubring C.field, AuxNs2369.Over F W →
      ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
      s • aux_decl_196 F m (D F _ z) ∈ pluriformsOn_2 F m (W : Set C.field) ↔ s ∈ W := by
    intro W hW
    obtain ⟨⟨hA, hB, hcov⟩, -⟩ := aux_sym_6199.standard F C.field aux_sym_3753 t ht
    have key : ∀ A : Subalgebra F C.field, SubalgebraStruct2 A → (A : Set C.field) ⊆ W →
        ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
          s • aux_decl_196 F m (D F _ z) ∈ pluriformsOn_2 F m (W : Set C.field) ↔ s ∈ W := by
      intro A hA' h_step_25723
      obtain ⟨z, h_step_19002, hzs, hz⟩ := aux_sym_6199.fld_907 F C.field aux_sym_3753 A W hA' h_step_25723
      refine ⟨z, h_step_25723 h_step_19002, ?_, hz⟩
      intro h0
      have h_step_18726 : D F _ z = 0 := by rw [← hd z, h0, zero_smul]
      have hbz := (hsep.2.2 z hzs).1
      have : (1 : C.field) = 0 := hbz (by simp [h_step_18726])
      exact one_ne_zero this
    rcases hcov W hW with h | h
    · exact key _ hA h
    · exact key _ hB h
  have aux_sym_7039 : ∀ W : ValuationSubring C.field, AuxNs2369.Over F W → ∀ (m : ℕ) (φ : C.field),
      φ • aux_decl_196 F m (D F _ t) ∈ pluriformsOn_2 F m (W : Set C.field) ↔
        ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ m := by
    intro W hW m φ
    constructor
    · intro h
      obtain ⟨z, h_step_52143, h_step_24935, hiff⟩ := hloc W hW
      have hm : d z ^ m ≠ 0 := pow_ne_zero _ h_step_24935
      have heq : φ • aux_decl_196 F m (D F _ t) = (φ / d z ^ m) • aux_decl_196 F m (D F _ z) := by
        rw [← hd z, AuxNs2892.aux_eq_lem_3543, smul_smul, div_mul_cancel₀ _ hm]
      rw [heq] at h
      exact ⟨z, h_step_52143, φ / d z ^ m, (hiff m _).1 h, (div_mul_cancel₀ _ hm).symm⟩
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [mul_smul, ← AuxNs2892.aux_eq_lem_3543, hd z]
      exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
  have hinj : ∀ m : ℕ, Function.Injective fun s : C.field => s • aux_decl_196 F m (D F _ t) :=
    fun m => (aux_sym_6199.powers F C.field aux_sym_3753 t m hst).1.1
  refine ⟨d, ?_, fun u => (hd u).symm, ?_, ?_, ?_⟩
  · apply hb.1
    show d t • D F _ t = (1 : C.field) • D F _ t
    rw [hd t, one_smul]
  · intro m φ
    simp only [AuxNs2369.submoduleIInfDef_2, Submodule.mem_iInf, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rw [h_step_31441 (fun A => φ • aux_decl_196 F m (D F _ t) ∈ pluriformsOn_2 F m A)]
    exact forall₂_congr fun W hW => aux_sym_7039 W hW m φ
  · intro φ
    simp only [AuxNs2369.aux_sym_4531, Submodule.mem_iInf]
    rw [h_step_31441 (fun A => φ • D F _ t ∈ submoduleDef_49 F A)]
    refine forall₂_congr fun W hW => ⟨fun h => ?_, ?_⟩
    · have h1 := AuxNs2892.aux_mem_lem_1394 _ _ h
      rw [AuxNs2892.aux_eq_lem_3543, pow_one] at h1
      exact (aux_sym_7039 W hW 1 φ).1 h1
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [pow_one, mul_smul, hd z]
      exact Submodule.subset_span ⟨c, hc, z, hz, rfl⟩
  · intro m φ v aux_sym_5417 W hW
    obtain ⟨c, hc, u, hu⟩ := aux_sym_5417 W hW
    refine ⟨c, hc, u, ?_⟩
    rw [← hd u, smul_smul, AuxNs2892.aux_eq_lem_3543, smul_smul] at hu
    rw [hinj m hu, div_eq_mul_inv, mul_comm (d u)]

end aux_sym_5167.AuxNs6225.Scheme
