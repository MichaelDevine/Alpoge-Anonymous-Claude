module
public import Proofs.MatrixLinear.CurveReductionSumLe1020
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart22
public import Proofs.PolynomialRings.CurveReductionMvpolyPolyExists
public import Proofs.ArtinGalois.CurveReductionIrreducible
public import Proofs.ArtinGalois.CurveReductionIrred42
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart6
public import Proofs.AbelianHeights.CurveReductionIffPrimeSpectrum
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLtPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] [CharZero k]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [CharZero k] in
private theorem ArtinGaloisNs1122.finrank_submodule_eq_lem {x y : L} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.combinatorics_graph_prop_of_finrank_sum_lem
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

theorem ArtinGaloisNs1122.finrank_exists_lem_68 {x y : L} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (coreArithmeticDef_352 MatrixLinearNs380 : Type) (_ : Field coreArithmeticDef_352) (_ : Field MatrixLinearNs380) (_ : Algebra coreArithmeticDef_352 MatrixLinearNs380) (_ : IsAlgClosed coreArithmeticDef_352) (_ : CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380)
        (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380), R.matrixLinearDef_1540 = V ∧
        (R.IsFrame x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.ArtinGaloisNs92 x ∧
        adjoin coreArithmeticDef_352 {R.combinatoricsGraphDef_30 x, R.combinatoricsGraphDef_30 y} = ⊤ ∧ genus k L = genus coreArithmeticDef_352 MatrixLinearNs380 := by
  classical
  have core_arithmetic_le_lem_1142 : 0 < G.natDegree := h.nat_deg_lt_lem
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 core_arithmetic_le_lem_1142.ne'
  have hxs : IsDerivCoeffExistsPred2 k x :=
    artin_galois_prop_of_finrank_lem_14 h.transcendental h.artin_galois_eq_lem_5068 (by rw [← h.natDegree_eq]; exact hnk)
  have h_mem_hyp_2074 := h.finrank_submodule_eq_lem
  obtain ⟨T₁, hT₁⟩ := irred_eq_lem_14 h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := MatrixLinearNs112.matrix_linear_mem_of_submodule_lem_178 hxs h_mem_hyp_2074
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
  let coreArithmeticDef_352 := IsLocalRing.ResidueField V
  have abs_eq_lem_1206 : IsAlgClosed coreArithmeticDef_352 := val_prop_lem_2 V
  let r : V →+* coreArithmeticDef_352 := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', h_le_hyp_9870, h_step_hyp_36782⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' coreArithmeticDef_352 r
  obtain ⟨MatrixLinearNs380, _, _, _, ξ, υ, hb⟩ := IrredStruct (h_step_hyp_36782.map (mapRingHom r)) hirr
  have h' : ArtinGaloisNs1122 x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, h_subset_hyp_124, -, h_step_hyp_4652, hxr, hyr, abs_exists_lem_270⟩ :=
    artin_galois_mem_of_surj_val_lem V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin coreArithmeticDef_352 {R.combinatoricsGraphDef_30 x, R.combinatoricsGraphDef_30 y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.artin_galois_eq_lem_5068
  have hfr := abs_exists_lem_270.finrank_eq_lem_116 h_step_hyp_4652 hgen
  have hnb : (G.natDegree : coreArithmeticDef_352) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : coreArithmeticDef_352) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have finrank_le_lem_260 : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) := by
    rw [hxr]
    refine artin_galois_prop_of_finrank_lem_14 hb.transcendental hb.artin_galois_eq_lem_5068 ?_
    rw [← hb.natDegree_eq, h_step_hyp_36782.natDegree_map, h_le_hyp_9870]
    exact hnb
  have hprim := abs_exists_lem_270.artin_galois_prop_lem_38 hxs finrank_le_lem_260
  have h_step_hyp_43076 : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380 :=
    hT₂ coreArithmeticDef_352 MatrixLinearNs380 R hfr (fun a ha => by rw [h_subset_hyp_124]; exact hV a (by simp [ha])) hprim
  exact ⟨coreArithmeticDef_352, MatrixLinearNs380, inferInstance, inferInstance, inferInstance, abs_eq_lem_1206, inferInstance, R, h_subset_hyp_124, hfr, hprim, hgen,
    h_step_hyp_43076⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsGalois F k]

variable (k L) in
theorem prime_spectrum_exists_of_lin_indep_lem {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (coreArithmeticDef_352 MatrixLinearNs380 : Type) (_ : Field coreArithmeticDef_352) (_ : Field MatrixLinearNs380) (_ : Algebra coreArithmeticDef_352 MatrixLinearNs380) (_ : IsAlgClosed coreArithmeticDef_352) (_ : CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380)
        (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380), R.LiesOver2 l ∧ R.ArtinGaloisNs2934 K ∧ R.ArtinGaloisNs92 (algebraMap K L x) ∧
        ∀ i, R.MatrixLinearNs2368 fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := artin_galois_exists_lem_612 k L hx
  obtain ⟨T, hT⟩ := hG.finrank_exists_lem_68
  have h_mem_hyp_2074 := hG.finrank_submodule_eq_lem
  choose IsCoreArithmeticEqPred1610 h_step_hyp_98 using fun i =>
    MatrixLinearNs112.matrix_linear_mem_of_lin_indep_submodule_lem h_mem_hyp_2074 (lin_indep_eq_lem_74 k L (hu i))
  obtain ⟨S, hS⟩ := val_iff_of_prime_spectrum_lem F (T ∪ Finset.univ.biUnion IsCoreArithmeticEqPred1610)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := val_iff_of_prime_spectrum_lem_38 k l
  have hmem := hS l hl V hV
  obtain ⟨coreArithmeticDef_352, MatrixLinearNs380, _, _, _, abs_eq_lem_1206, _, R, h_subset_hyp_124, hfr, hprim, hgen, h_step_hyp_43076⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨coreArithmeticDef_352, MatrixLinearNs380, inferInstance, inferInstance, inferInstance, abs_eq_lem_1206, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.val_fld_4866⟩, h_step_hyp_43076, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← h_subset_hyp_124]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine h_step_hyp_98 i coreArithmeticDef_352 MatrixLinearNs380 R hfr fun a ha => ?_
    rw [h_subset_hyp_124]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end Arithmetic2.CurveReduction
