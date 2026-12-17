module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe15
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq6
public import Proofs.MvPolynomial.MvpolyPolyIdealNeZero7
public import Proofs.IntermediateField.IntermediateFieldPoly
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom4
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankExists
public import Proofs.NumberField.NumberFieldPolyLocalRingIff
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyLt2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [aux_sym_6047 k L] [CharZero k]

omit [IsAlgClosed k] [aux_sym_6047 k L] [CharZero k] in
private theorem AuxNs2547.finrank_submodule_eq_lem {x y : L} {G : k[X][Y]} (h : AuxNs2547 x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.aux_lem_24493
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem AuxNs2547.finrank_finset_eq_of_poly_lem {x y : L} {G : k[X][Y]} (h : AuxNs2547 x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (aux_sym_1352 aux_sym_1288 : Type) (_ : Field aux_sym_1352) (_ : Field aux_sym_1288) (_ : Algebra aux_sym_1352 aux_sym_1288) (_ : IsAlgClosed aux_sym_1352) (_ : aux_sym_6047 aux_sym_1352 aux_sym_1288)
        (R : AuxNs353 k L aux_sym_1352 aux_sym_1288), R.algHomComapDef_15 = V ∧
        (R.AuxNs564 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.AuxNs456 x ∧
        adjoin aux_sym_1352 {R.aux_sym_269 x, R.aux_sym_269 y} = ⊤ ∧ aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288 := by
  classical
  have aux_sym_1930 : 0 < G.natDegree := h.poly_lt_lem
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1930.ne'
  have hxs : auxDef_12956 k x :=
    of_finrank_lem_13 h.transcendental h.aux_sym_5582 (by rw [← h.natDegree_eq]; exact hnk)
  have h_step_26873 := h.finrank_submodule_eq_lem
  obtain ⟨T₁, hT₁⟩ := poly_ring_hom_eq_lem_2 h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := AuxNs353.finset_eq_of_submodule_lem_2 hxs h_step_26873
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let aux_sym_1352 := IsLocalRing.ResidueField V
  have aux_sym_8713 : IsAlgClosed aux_sym_1352 := local_ring_lem_5 V
  let r : V →+* aux_sym_1352 := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', h_step_35182, h_step_32468⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' aux_sym_1352 r
  obtain ⟨aux_sym_1288, _, _, _, ξ, υ, hb⟩ := exists_of_poly_lem_4 (h_step_32468.map (mapRingHom r)) hirr
  have h' : AuxNs2547 x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, h_step_23143, -, h_step_4077, hxr, hyr, aux_sym_5302⟩ :=
    eq_of_poly_ring_hom_lem_12 V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin aux_sym_1352 {R.aux_sym_269 x, R.aux_sym_269 y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.aux_sym_5582
  have hfr := aux_sym_5302.finrank_lem_4 h_step_4077 hgen
  have hnb : (G.natDegree : aux_sym_1352) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : aux_sym_1352) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have aux_sym_8090 : auxDef_12956 aux_sym_1352 (R.aux_sym_269 x) := by
    rw [hxr]
    refine of_finrank_lem_13 hb.transcendental hb.aux_sym_5582 ?_
    rw [← hb.natDegree_eq, h_step_32468.natDegree_map, h_step_35182]
    exact hnb
  have hprim := aux_sym_5302.aux_lem_598 hxs aux_sym_8090
  have h_step_38034 : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288 :=
    hT₂ aux_sym_1352 aux_sym_1288 R hfr (fun a ha => by rw [h_step_23143]; exact hV a (by simp [ha])) hprim
  exact ⟨aux_sym_1352, aux_sym_1288, inferInstance, inferInstance, inferInstance, aux_sym_8713, inferInstance, R, h_step_23143, hfr, hprim, hgen,
    h_step_38034⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [aux_sym_6047 k L] [IsGalois F k]

variable (k L) in
theorem alg_hom_finset_exists_of_lin_indep_lem {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (aux_sym_1352 aux_sym_1288 : Type) (_ : Field aux_sym_1352) (_ : Field aux_sym_1288) (_ : Algebra aux_sym_1352 aux_sym_1288) (_ : IsAlgClosed aux_sym_1352) (_ : aux_sym_6047 aux_sym_1352 aux_sym_1288)
        (R : AuxNs353 k L aux_sym_1352 aux_sym_1288), R.auxDef_100 l ∧ R.AuxNs6404 K ∧ R.AuxNs456 (algebraMap K L x) ∧
        ∀ i, R.AuxNs5679 fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := poly_alg_hom_exists_lem k L hx
  obtain ⟨T, hT⟩ := hG.finrank_finset_eq_of_poly_lem
  have h_step_26873 := hG.finrank_submodule_eq_lem
  choose aux_sym_5961 h_step_73 using fun i =>
    AuxNs353.finset_mem_of_submodule_lin_indep_lem h_step_26873 (lin_indep_alg_hom_lem_2 k L (hu i))
  obtain ⟨S, hS⟩ := alg_hom_finset_iff_lem F (T ∪ Finset.univ.biUnion aux_sym_5961)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := alg_hom_iff_lem_40 k l
  have hmem := hS l hl V hV
  obtain ⟨aux_sym_1352, aux_sym_1288, _, _, _, aux_sym_8713, _, R, h_step_23143, hfr, hprim, hgen, h_step_38034⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨aux_sym_1352, aux_sym_1288, inferInstance, inferInstance, inferInstance, aux_sym_8713, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.fld_2138⟩, h_step_38034, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← h_step_23143]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine h_step_73 i aux_sym_1352 aux_sym_1288 R hfr fun a ha => ?_
    rw [h_step_23143]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end aux_sym_5167.aux_sym_3096
