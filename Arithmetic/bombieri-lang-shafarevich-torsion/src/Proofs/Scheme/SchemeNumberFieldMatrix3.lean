import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix13
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace AuxNs2426

open CategoryTheory AlgebraicGeometry MonObj NumberField Module SchemeGaloisNs AuxNs4304 AuxNs2639

def auxDef_3 (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (AuxNs44 (Fin n → ℚ)))) : Prop :=
  ∀ (K : aux_decl_563) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, AuxNs5886 β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : AuxNs6036 K, A.aux_decl_507 b δ ∧ AuxNs5676 (β.equivFun.symm ·) x A

def auxDef_12104 : Prop :=
  (∀ (F : Type) [Field F] (A : AuxNs6036 F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : aux_decl_563) (A : AuxNs6036 K), topologicalKrullDim A.X.left = A.aux_decl_432 ∧ ∀ (B : AuxNs6036 K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.AuxNs5943 o Z → A.AuxNs5943 o Z) ∧
    ∀ e C, auxDef_3 fun T => finsetDef_204 T e C

open AuxNs372.aux_sym_5868 AuxNs1944.AuxNs3187 AuxNs1944.AuxNs774 in
theorem aux_eq_lem_8460 {F : Type} [Field F] (A : AuxNs6036 F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := aux_exists_lem_282 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((le_of_alg_hom_lem_50 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (aux_sym_4565 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', aux_sym_5944⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val aux_sym_5944, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.aux_sym_2419 θ y))

theorem aux_eq_lem_6444 {K : aux_decl_563} (A : AuxNs6036 K) : topologicalKrullDim A.X.left = A.aux_decl_432 := by
  obtain ⟨n, h⟩ := aux_eq_lem_8460 A
  rw [AuxNs6036.aux_decl_432, h]
  rfl

theorem sound (e C) : auxDef_3 fun T => finsetDef_204 T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : aux_sym_335)) = auxDef_281 β := funext fun v => by
    rw [auxDef_281, Basis.equivFun_symm_apply]
  have e₂ : auxDef_281 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := aux_mem_lem_441 table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (auxDef_1357 e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨auxDef_12814 A, aux_iff_lem_1946.2 k.1, .aux_lem_33490 k.2⟩⟩

open private AuxNs6103.aux_sym_254 AuxNs6103.iff_of_scheme_lem_21 from Proofs.Scheme.SchemeNumberFieldMatrixEq2 in
theorem aux_lem_17647 {K : aux_decl_563} {A B : AuxNs6036 K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.AuxNs5943 o Z) : A.AuxNs5943 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := aux_iff_lem_1882.1 h
  refine aux_iff_lem_1882.2 ⟨AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c]
    have : (0 : AuxStruct92 A.auxDef_13534).aux_decl_92 ≫ f.hom.left = (0 : AuxStruct92 B.auxDef_13534).aux_decl_92 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.aux_decl_92 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem aux_lem_5482 : auxDef_12104 :=
  ⟨fun _ _ => aux_eq_lem_8460, fun _ A => ⟨aux_eq_lem_6444 A, fun _ _ _ _ i => aux_lem_17647 i⟩, sound⟩

end AuxNs2426
