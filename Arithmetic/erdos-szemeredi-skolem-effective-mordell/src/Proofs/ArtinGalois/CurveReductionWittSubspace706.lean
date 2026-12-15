module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.WittSubspace.CurveReductionWittSubspaceNat
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs2982

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type} (V : ArtinGaloisNs2982 s d Ω)

abbrev wittSubspaceDef_706 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  ArtinGaloisNs702 (fun o => (V.X o).F) V.J (fun o => (V.C o).artinGaloisDef_1550 c) fun o => (V.C o).artinGaloisDef_428 c

theorem artin_galois_exists_lem_202 (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).PolynomialRingsNs2092 (V.e o) (V.measurableDef_6 c) G :=
  ⟨_, (V.C o).schemes_curves_mem_lem_198 c⟩

theorem artin_galois_exists_lem_12 (o : Ω) : (V.X o).CoreArithmeticNs10 (V.J o) (V.e o) :=
  (V.admissible o).toCoreArithmeticNs10

theorem mvpoly_poly_sum_exists_lem_48 (c : s.σ.Γ) : ∃ G : V.PolynomialRingsNs28[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (PolynomialRingsNs822.value_2 o)) := by
  obtain ⟨G, hm, -, hG⟩ := matrix_linear_eq_lem_13686 s.σ.two_le V.artin_galois_exists_lem_12 (V.artin_galois_exists_lem_202 c)
  exact ⟨G, hm, fun o => ((V.C o).schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.convex_measure_mem_lem_14 (hG o).artin_galois_eq_lem_3658⟩

theorem artin_galois_le_lem_658 (c c' : s.σ.Γ) : V.wittSubspaceDef_706 c ≤ V.wittSubspaceDef_706 c' := by
  obtain ⟨hx, hy⟩ := matrix_linear_mem_lem_2618 s.σ.two_le V.artin_galois_exists_lem_12 (V.artin_galois_exists_lem_202 c') (V.measurableDef_6 c)
  exact ArtinGaloisNs702.core_arithmetic_le_lem_64 hx hy

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {x y w : ∀ o, (V.X o).K} (hw : w ∈ ArtinGaloisNs702 (fun o => (V.X o).F) V.J x y)
    (Q : V.PolynomialRingsNs28[X]) :
    (fun o => aeval (w o) (Q.map (PolynomialRingsNs822.value_2 o))) ∈ ArtinGaloisNs702 (fun o => (V.X o).F) V.J x y := by
  convert ArtinGaloisNs702.core_arithmetic_mem_lem_552 hw hw (Polynomial.C Q) using 1
  funext o
  rw [core_arithmetic_eq_lem_15256, Polynomial.map_C, aevalAeval_C]
  rfl

theorem witt_poly_coeff_eq_lem_2 : ∃ Q : V.PolynomialRingsNs28[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (PolynomialRingsNs822.value_2 o) = (V.C o).π :=
  PolynomialRingsNs822.poly_coeff_ne_zero_of_mvpoly_lem _ _ (fun o => (V.C o).monic.2) V.matrix_linear_mem_of_mvpoly_poly_lem_218

theorem artin_galois_mem_lem_20 (c : s.σ.Γ) : (fun o => (V.C o).matrixDef_20 c) ∈ V.wittSubspaceDef_706 c := by
  obtain ⟨G, -, hG⟩ := V.mvpoly_poly_sum_exists_lem_48 c
  convert ArtinGaloisNs702.core_arithmetic_le_lem_10 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).artinGaloisDef_1550 c)
    (y := fun o => (V.C o).artinGaloisDef_428 c) (derivative G) using 1
  funext o
  rw [core_arithmetic_eq_lem_15256, ArtinGaloisNs1470.matrixDef_20, hG o, derivative_map]

theorem abs_mem_lem_102 (η : s.CoreArithmeticStruct60) : (fun o => (V.C o).schemesCurvesDef_380 η) ∈ V.wittSubspaceDef_706 s.σ.polynomial_rings_eq_lem_6236 := by
  rcases η with c | v
  · exact (matrix_linear_mem_lem_2618 s.σ.two_le V.artin_galois_exists_lem_12 (V.artin_galois_exists_lem_202 s.σ.polynomial_rings_eq_lem_6236) (V.measurableDef_6 c)).1
  · obtain ⟨Q, -, hQ⟩ := V.witt_poly_coeff_eq_lem_2
    have hπ := V.artin_galois_mem_of_mvpoly_poly_lem_90 (ArtinGaloisNs702.core_arithmetic_mem_lem_1010 (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) (y := fun o => (V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.wittSubspaceDef_706 s.σ.polynomial_rings_eq_lem_6236 :=
      fun i => ArtinGaloisNs702.artin_galois_mem_lem_718 (⟨_, V.core_arithmetic_mem_lem_138 i⟩ : V.PolynomialRingsNs28)
    convert ArtinGaloisNs702.core_arithmetic_mem_lem_34 (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [ArtinGaloisNs1470.schemesCurvesDef_380, hQ]

theorem abs_mem_lem_190 (η : s.CoreArithmeticStruct60) : (fun o => (V.C o).IsAbsLtPred36 η) ∈ V.wittSubspaceDef_706 s.σ.polynomial_rings_eq_lem_6236 := by
  rcases η with c | v
  · exact pow_mem (V.artin_galois_le_lem_658 c _ (V.artin_galois_mem_lem_20 c)) _
  · let r : CoreArithmeticNs2110 (Fin s.β.r) → V.PolynomialRingsNs28 := fun q => ⟨fun o => WittSubspaceNs32.wittSubspaceDef_328 (V.C o).a q, by
      have ha := V.core_arithmetic_mem_lem_138
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (PolynomialRingsNs822.convex_measure_mem_lem_6 (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [WittSubspaceNs32.wittSubspaceDef_328, div_eq_mul_inv]⟩
    convert V.artin_galois_mem_of_mvpoly_poly_lem_90 (V.abs_mem_lem_102 (.inr v)) (coreArithmeticDef_1456 r v) using 1
    funext o
    rw [← core_arithmetic_eq_lem_17196]
    rfl

theorem artin_galois_mem_lem_312 (η : s.CoreArithmeticStruct60) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : MatrixLinearNs230 V.X V.J V.e (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) k f) :
    (fun o => ((V.C o).matrixDef_10 η).triv k (f o)) ∈ V.wittSubspaceDef_706 s.σ.polynomial_rings_eq_lem_6236 := by
  obtain ⟨G, -, hG⟩ := V.mvpoly_poly_sum_exists_lem_48 s.σ.polynomial_rings_eq_lem_6236
  have hr := ArtinGaloisNs702.matrix_linear_mem_lem_2698 (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658) (fun o => matrixLinearDef_196 (V.X o).F (V.X o).x) (V.abs_mem_lem_102 η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.abs_mem_lem_190 η) k)) (pow_mem (ArtinGaloisNs702.convex_measure_mem_lem_6 hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).witt_subspace_ne_zero_lem_286 η
  have h0 := ((V.C o).schemes_curves_mem_lem_198 s.σ.polynomial_rings_eq_lem_6236).matrix_linear_ne_zero_lem_18.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.artin_galois_eq_lem_9534, ArtinGaloisNs1470.matrixDef_10, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem coeff_prod_mem_lem_4 (hT : CoreArithmeticStruct80) (η : s.CoreArithmeticStruct60) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, MatrixLinearNs230 V.X V.J V.e (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).mvpolyPolyDef_368 hT).frame η).artinGaloisDef_116
      (∏ a, (((V.C o).mvpolyPolyDef_368 hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        PolynomialRingsNs822 (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | ⟨⟨h_eq_hyp_7248⟩⟩
  · convert zero_mem (PolynomialRingsNs822 (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).matrixDef_10 η).triv k (b a o) ^ γ a) ∈ V.wittSubspaceDef_706 (s.coreArithmeticDef_2152 η) := by
    refine V.artin_galois_le_lem_658 s.σ.polynomial_rings_eq_lem_6236 _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.artin_galois_mem_lem_312 η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).matrixDef_10 η).LinearRecurrenceNs (∏ a, ((V.C o).matrixDef_10 η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).witt_subspace_prop_lem_730 hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, h_measurable_hyp_90, hG⟩ := V.mvpoly_poly_sum_exists_lem_48 (s.coreArithmeticDef_2152 η)
  have IsPolyCoeffNatDegLePred6 : G.natDegree = s.σ.coreArithmeticDef_362 := by
    rw [← h_measurable_hyp_90.natDegree_map (mapRingHom (PolynomialRingsNs822.value_2 h_eq_hyp_7248)), ← hG h_eq_hyp_7248,
      ((V.C h_eq_hyp_7248).schemes_curves_mem_lem_198 _).coeff_nat_deg_eq_lem s.σ.two_le]
    rfl
  have h_eq_hyp_9156 : CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 G := ⟨by rw [← IsPolyCoeffNatDegLePred6]; exact h_measurable_hyp_90.coeff_natDegree, IsPolyCoeffNatDegLePred6.le⟩
  have hn : 0 < s.σ.coreArithmeticDef_362 := by
    have := s.σ.two_le
    unfold WittSubspaceNs8.coreArithmeticDef_362
    omega
  have hxy : ∀ o, ArtinGaloisNs1122 ((V.C o).artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) ((V.C o).artinGaloisDef_428 (s.coreArithmeticDef_2152 η))
      (G.map (mapRingHom (PolynomialRingsNs822.value_2 o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658
  rcases η with c | v
  · let L : ArtinGaloisNs1328 Empty V.PolynomialRingsNs28 := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact coeff_mem_lem_182 (L := L) hn one_pos ⟨h_eq_hyp_9156, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, ArtinGaloisNs1328.schemesCurvesDef_528, ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, ArtinGaloisNs1470.matrixDef_10,
        ArtinGaloisNs1470.schemesCurvesDef_380, ArtinGaloisNs502.coreArithmeticDef_2152]) hu hreg i
  · obtain ⟨Q, h_step_hyp_19510, hQ⟩ := V.witt_poly_coeff_eq_lem_2
    have ha := V.core_arithmetic_mem_lem_138
    have coeff_ne_zero_of_val_lem : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : ArtinGaloisNs1328 Empty V.PolynomialRingsNs28 := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, PolynomialRingsNs822.convex_measure_mem_lem_6 (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have h_eq_hyp_9128 : CoreArithmeticNs3424 s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), h_step_hyp_19510⟩
    have hunit : L.ρ * L.val_fld_4166 = 1 := Subtype.ext <| funext fun o => by
      simp [L, coeff_ne_zero_of_val_lem o]
    exact coeff_mem_lem_182 (L := L) hn s.β.d_pos ⟨h_eq_hyp_9156, h_eq_hyp_9128, hunit⟩
      hxy (fun o => by simp [L, ArtinGaloisNs1328.schemesCurvesDef_528, ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, ArtinGaloisNs1470.matrixDef_10,
        ArtinGaloisNs1470.schemesCurvesDef_380, ArtinGaloisNs502.coreArithmeticDef_2152, hQ, div_eq_inv_mul]) hu hreg i

end ArtinGaloisNs2982

end Arithmetic2.CurveReduction
