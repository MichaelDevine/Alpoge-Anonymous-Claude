module
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNePart2
import Proofs.ArtinGalois.CurveReductionDegEq80

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

variable {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem deg_le_lem (sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380) (D : CoreArithmeticNs1746 k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem artin_galois_le_lem_3116 (sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380) {D : CoreArithmeticNs1746 k L} (hD : 0 ≤ D) (P : CoreArithmeticNs226 k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have h_prod_mem_hyp_4 : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) h_prod_mem_hyp_4 (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem ArtinGaloisNs1092.artin_galois_eq_lem_3390 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) {f : L} (hf : R.artinGaloisDef_2 f = 1) :
    val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 f) = (val_iff_lem_160 k f).mapDomain sp := by
  have hfb : R.combinatoricsGraphDef_30 f ≠ 0 := polynomial_rings_iff_of_val_lem_4.2 hf
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hfb polynomial_rings_eq_zero_lem_280
  have hmem : f ∈ matrixDef_200 (-val_iff_lem_160 k f) := (artin_galois_iff_lem_658 core_arithmetic_eq_zero_lem_46).2 (by simp)
  have hle := (artin_galois_iff_lem_658 hfb).1 (mvpoly_poly_submodule_exists_lem_6 _ f hmem)
  have hn : Finsupp.mapDomain sp (-val_iff_lem_160 k f) = -Finsupp.mapDomain sp (val_iff_lem_160 k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := artin_galois_eq_of_deg_lem_12 (D := -val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 f)) (E := -(val_iff_lem_160 k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, deg_le_lem, deriv_deg_le_of_mvpoly_poly_lem, deriv_deg_le_of_mvpoly_poly_lem])
  exact neg_inj.1 e

theorem ArtinGaloisNs1092.artin_galois_eq_lem_8194 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) {t : L} (ht : R.ArtinGaloisNs1984 t) :
    (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻ = (val_iff_lem_160 k t)⁻.mapDomain sp := by
  have val_prod_le_lem_4 : R.combinatoricsGraphDef_30 t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (artin_galois_iff_lem_658 val_prod_le_lem_4).1 (mvpoly_poly_submodule_exists_lem_6 _ t (abs_iff_lem_98 t))
  refine artin_galois_eq_of_deg_lem_12 ?_ (by rw [deg_le_lem, ht.deg_eq_lem_112])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem ArtinGaloisNs20.artin_galois_eq_of_deg_lem_18 (h : R.ArtinGaloisNs20) {D : CoreArithmeticNs1746 k L}
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) : tensorLiouvilleDef_12 (D.mapDomain sp) = tensorLiouvilleDef_12 D := by
  have e₁ := deg_eq_lem_80 hD
  have e₂ := deg_eq_lem_80 (k := coreArithmeticDef_352) (L := MatrixLinearNs380) (D := D.mapDomain sp)
    (by rw [deg_le_lem, ← h.finrank_mem_lem_8]; exact hD)
  rw [deg_le_lem, ← h.finrank_mem_lem_8] at e₂
  omega

theorem ArtinGaloisNs1092.artin_galois_eq_of_deg_lem_6 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20) {D : CoreArithmeticNs1746 k L}
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) : R.submoduleSubmoduleDef_6 (matrixDef_200 D) = matrixDef_200 (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.prop_fld_1206
  exact ht.artin_galois_eq_of_finrank_submodule_lem (fun f hf => mvpoly_poly_submodule_exists_lem_6 D f hf) (h.artin_galois_eq_of_deg_lem_18 hD).le

theorem ArtinGaloisNs1092.artin_galois_eq_lem_3620 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) {D : CoreArithmeticNs1746 k L} {s : L}
    (hs : s ∈ matrixDef_200 D) (h0 : R.combinatoricsGraphDef_30 s ≠ 0) {P : CoreArithmeticNs226 k L}
    (hP : (sp P).nat_deg_exists_lem (R.combinatoricsGraphDef_30 s) = -D.mapDomain sp (sp P)) : P.nat_deg_exists_lem s = -D P := by
  have core_arithmetic_eq_lem_15176 : R.artinGaloisDef_2 s = 1 := polynomial_rings_iff_of_val_lem_4.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 polynomial_rings_eq_zero_lem_280
  have hE : 0 ≤ val_iff_lem_160 k s + D := (artin_galois_iff_lem_658 hs0).1 hs
  have key := (artin_galois_le_lem_3116 sp hE P).2
  rw [Finsupp.mapDomain_add, ← mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_3390 core_arithmetic_eq_lem_15176, Finsupp.add_apply, Finsupp.add_apply, supp_eq_lem_4,
    supp_eq_lem_4, hP] at key
  have lo := (artin_galois_iff_lem_798 hs0).1 hs P
  omega

theorem artin_galois_prop_of_deg_lem {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) {D : CoreArithmeticNs1746 k L} (hD : 0 ≤ D)
    (hm : x ∈ matrixDef_200 D) (hd : D.degree ≤ (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x))⁻.degree) : R.ArtinGaloisNs1984 x := by
  have core_arithmetic_eq_lem_15176 := artin_galois_eq_lem_1108 hx
  have hxk : Transcendental k x := matrix_linear_eq_lem_2086 hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨val_iff_lem_396.2 core_arithmetic_eq_lem_15176.le, hx, le_antisymm (finrank_le_lem_32 hx) ?_⟩
  have hle : (val_iff_lem_160 k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (artin_galois_iff_lem_658 hx0).1 hm
  have IsPolyCoeffNatDegLePred6 : (val_iff_lem_160 k x)⁻.degree ≤ D.degree := by
    have := MatrixLinearNs398.witt_subspace_le_lem_98 (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := finrank_deg_eq_lem_2 hxk
  have b := finrank_deg_eq_lem_2 hx
  omega

end MatrixLinearNs112

end Arithmetic2.CurveReduction
