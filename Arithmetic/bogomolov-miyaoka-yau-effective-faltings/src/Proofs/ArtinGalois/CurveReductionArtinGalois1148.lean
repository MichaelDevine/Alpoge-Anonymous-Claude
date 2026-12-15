module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart3
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart10
public import Proofs.ArtinGalois.CurveReductionAbsStruct42

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs2982

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type} (V : ArtinGaloisNs2982 s d Ω)

abbrev artinGaloisDef_1148 (o : Ω) : V.PolynomialRingsNs28 →+* (V.X o).convex_measure_eq_lem_122 :=
  (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122).comp (V.value_2 o)

theorem artin_galois_eq_lem_10520 (o : Ω) (p : V.PolynomialRingsNs28[X][Y]) :
    p.map (mapRingHom (V.artinGaloisDef_1148 o)) =
      (p.map (mapRingHom (V.value_2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end ArtinGaloisNs2982

namespace ArtinGaloisNs388

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem artin_galois_exists_lem_78 (hs : s.MatrixLinearNs220) (V : ArtinGaloisNs388 hT s d Ω) :
    ∃ (x : s.σ.AbsVariant6 → V.PolynomialRingsNs28) (y : s.β.CoeffAbsVariant → V.PolynomialRingsNs28)
      (SchemesCurvesNs922 : ∀ k : CoreArithmeticNs88 s.σ.g, Fin (coreArithmeticDef_1262 s.σ.g k.1) → CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2) → V.PolynomialRingsNs28)
      (t : ∀ o, (V.X o).F) (W : s.σ.CoreArithmeticStepNs2 → ∀ o, (V.X o).K),
      WittSubspaceNs8.Core x ∧ CoreArithmeticNs2576.MatrixLinearNs118 y x ∧ (∀ k, WittSubspaceNs8.PolynomialRingsNs88 x (fun a => s.basis ⟨k, a⟩) (SchemesCurvesNs922 k)) ∧
      (∀ c o, (WittSubspaceNs8.mvpolyPolyDef_636 x c).map (mapRingHom (V.value_2 o)) = (V.C o).G c) ∧
      (∀ o, (CoreArithmeticNs2576.coeffSumDef_10 y).map (V.value_2 o) = (V.C o).π) ∧
      (∀ o i, V.value_2 o (CoreArithmeticNs2576.coreArithmeticDef_1636 y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • artinGaloisDef_1340 (V.e o) (V.measurableDef_6 c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.IsAbsPropPred48 →
        aevalAeval ((V.C o).artinGaloisDef_1550 c) ((V.C o).artinGaloisDef_428 c) ((WittSubspaceNs8.coreArithmeticDef_472 x c u).map (mapRingHom (V.value_2 o))) *
          matrixLinearDef_196 (V.X o).F (V.X o).x ((V.C o).artinGaloisDef_1550 c) ^ s.σ.wt u =
        W u o * (V.C o).matrixDef_20 c ^ (s.σ.wt u * s.σ.coreArithmeticDef_362) := by
  classical
  obtain ⟨G, -, h_ne_zero_hyp_72⟩ := V.MvpolyPolyMvpolyStruct20
  obtain ⟨t, matrix_linear_exists_lem_1318, val_prod_le_lem_4⟩ := V.core_arithmetic_lt_of_matrix_lem
  choose ArtinGaloisNs452 h_le_hyp_4490 using fun val_lt_lem_128 : s.σ.Γ × Fin 3 => V.artin_galois_prop_lem_698 h_ne_zero_hyp_72 (by norm_num : 0 < 4) (val_prod_le_lem_4 val_lt_lem_128.1 val_lt_lem_128.2)
  choose CoreArithmeticNs1070 h_le_hyp_4398 using fun i : CoreArithmeticStruct508 s.σ.g =>
    V.artin_galois_prop_lem_698 h_ne_zero_hyp_72 (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun val_lt_lem_128 : s.σ.Γ × Fin 3 => s.σ.s val_lt_lem_128.1 val_lt_lem_128.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.CoreArithmeticStepNs2 → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun val_lt_lem_128 : s.σ.Γ × Fin 3 => s.σ.s val_lt_lem_128.1 val_lt_lem_128.2) s.basis)
      (Sum.elim (fun val_lt_lem_128 o => t o • artinGaloisDef_1340 (V.e o) (V.measurableDef_6 val_lt_lem_128.1) val_lt_lem_128.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.CoreArithmeticStepNs2 → V.PolynomialRingsNs28[X][Y], N = Function.extend
      (Sum.elim (fun val_lt_lem_128 : s.σ.Γ × Fin 3 => s.σ.s val_lt_lem_128.1 val_lt_lem_128.2) s.basis) (Sum.elim ArtinGaloisNs452 CoreArithmeticNs1070) 0 := ⟨_, rfl⟩
  have h_step_hyp_44912 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have h_cont_hyp_88 : ∀ o c j, W (s.σ.s c j) o = t o • artinGaloisDef_1340 (V.e o) (V.measurableDef_6 c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have h_le_hyp_8788 : ∀ u, ArtinGaloisNs2758 (s.σ.wt u * s.σ.coreArithmeticDef_362 ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).SchemesCurvesStruct118 (s.σ.wt u) ∧
      (V.X o).DerivInjStruct2 ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)
        ((V.C o).G s.σ.polynomial_rings_eq_lem_6236) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.value_2 o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun val_lt_lem_128 : s.σ.Γ × Fin 3 => s.σ.s val_lt_lem_128.1 val_lt_lem_128.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.prop_fld_1860]
        exact ⟨(h_le_hyp_4490 (c, j)).1, fun o => ⟨(val_prod_le_lem_4 c j).mem o, (h_le_hyp_4490 (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.prop_fld_62]
        exact ⟨(h_le_hyp_4398 i).1, fun o => ⟨(V.bounded i).mem o, (h_le_hyp_4398 i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).matrixLinearDef_8 (matrix_linear_exists_lem_1318 o) (fun u => ((h_le_hyp_8788 u).2 o).1) (fun u => ((h_le_hyp_8788 u).2 o).2)
    (fun c j => h_cont_hyp_88 o c j)
  have h_mem_hyp_3406 : s.σ.ArtinGaloisNs3148 V.artinGaloisDef_1148 (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) G N := by
    intro o
    simp only [V.artin_galois_eq_lem_10520, h_ne_zero_hyp_72]
    exact (hat o).1
  have hB : MatrixLinearHelpersNs V.artinGaloisDef_1148 := core_arithmetic_eq_lem_5688 (fun o => (V.X o).F) V.J (fun o => (V.X o).convex_measure_eq_lem_122)
  obtain ⟨π, -, hπ⟩ := PolynomialRingsNs822.poly_coeff_ne_zero_of_mvpoly_lem (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.matrix_linear_mem_of_mvpoly_poly_lem_218
  have h_step_hyp_30208 : CoreArithmeticNs3424 s.β.d π := PolynomialRingsNs822.coeff_mem_lem_72.polynomial_rings_prop_lem_1958 fun o => by
    rw [hπ o]; exact (V.C o).monic
  have h_step_hyp_48964 := V.artin_galois_eq_lem_9494 hπ (a := fun i => ⟨fun o => (V.C o).a i, V.core_arithmetic_mem_lem_138 i⟩) fun o i => rfl
  obtain ⟨x, y, h_norm_lt_hyp_26, h_step_hyp_3848, h_mem_hyp_2504, hnum, matrix_linear_eq_of_mvpoly_poly_lem_444, zmodDef_48, h_step_hyp_19738⟩ :=
    CoreArithmeticNs2576.abelian_heights_exists_lem_34 s.β hs.abs_le_lem_2164 hs.core_arithmetic_eq_lem_5888 h_mem_hyp_3406 hB (fun u => (h_le_hyp_8788 u).1) h_step_hyp_30208.1 h_step_hyp_30208.2 h_step_hyp_48964
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.IsAbsPropPred48 := fun i ⟨l, hl⟩ => hs.ne l i hl
  have h_step_hyp_7254 : ∀ c j, s.σ.s c j ∉ Set.range s.β.IsAbsPropPred48 := fun c j ⟨l, hl⟩ => hs.core_arithmetic_eq_lem_5888.ne c j l hl
  have hind : ∀ k : CoreArithmeticNs88 s.σ.g, ∃ L : Fin (coreArithmeticDef_1262 s.σ.g k.1) → CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2) → V.PolynomialRingsNs28,
      WittSubspaceNs8.PolynomialRingsNs88 x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine h_step_hyp_19738.artin_galois_prop_of_lin_indep_lem_8 hB (fun a => s.prop_fld_62 ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).artin_galois_eq_lem_4938 s.σ.polynomial_rings_eq_lem_6236)
    have hli := lin_indep_eq_lem_74 (V.X o).convex_measure_eq_lem_122 (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.artinGaloisDef_856 V.artinGaloisDef_1148
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236)) (WittSubspaceNs8.mvpolyPolyDef_636 x) o k.1
        (WittSubspaceNs8.coreArithmeticDef_2572 x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          matrixLinearDef_196 (V.X o).convex_measure_eq_lem_122 (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((h_le_hyp_8788 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.prop_fld_62, h_step_hyp_44912] at hN'
      simp only [WittSubspaceNs8.artinGaloisDef_856, WittSubspaceNs8.artinGaloisDef_1272]
      rw [hnum _ (hbasis _), h_mem_hyp_2504, V.artin_galois_eq_lem_10520, V.artin_galois_eq_lem_10520, h_ne_zero_hyp_72]
      exact (V.C o).artin_galois_eq_lem_7496 _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).convex_measure_eq_lem_122 _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose SchemesCurvesNs922 h_step_hyp_39566 using hind
  have h_step_hyp_57336 : ∀ o c u, u ∉ Set.range s.β.IsAbsPropPred48 →
      aevalAeval ((V.C o).artinGaloisDef_1550 c) ((V.C o).artinGaloisDef_428 c) ((WittSubspaceNs8.coreArithmeticDef_472 x c u).map (mapRingHom (V.value_2 o))) *
        matrixLinearDef_196 (V.X o).F (V.X o).x ((V.C o).artinGaloisDef_1550 c) ^ s.σ.wt u =
      W u o * (V.C o).matrixDef_20 c ^ (s.σ.wt u * s.σ.coreArithmeticDef_362) := by
    intro o c u hu
    have e1 : ∀ c, WittSubspaceNs8.mvpolyPolyDef_636 (fun l => V.artinGaloisDef_1148 o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122)) := fun c => by
      rw [WittSubspaceNs8.polynomial_rings_eq_lem_166, h_mem_hyp_2504, V.artin_galois_eq_lem_10520, h_ne_zero_hyp_72]
    have e2 : ∀ u, u ∉ Set.range s.β.IsAbsPropPred48 → WittSubspaceNs8.coreArithmeticDef_2572 (fun l => V.artinGaloisDef_1148 o (x l)) u =
        ((N u).map (mapRingHom (V.value_2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122)) :=
      fun u hu => by rw [WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_3174, ← WittSubspaceNs8.coreArithmeticDef_2572, hnum u hu, V.artin_galois_eq_lem_10520]
    have h_step_hyp_50370 : WittSubspaceNs8.mvpolyPolyDef_636 (fun l => V.artinGaloisDef_1148 o (x l)) =
        fun c => (WittSubspaceNs8.mvpolyPolyDef_636 x c).map (mapRingHom (V.artinGaloisDef_1148 o)) :=
      funext fun c => WittSubspaceNs8.polynomial_rings_eq_lem_166 _ _ _
    have h_finrank_eq_hyp_16 : WittSubspaceNs8.coreArithmeticDef_2572 (fun l => V.artinGaloisDef_1148 o (x l)) =
        fun u => (WittSubspaceNs8.coreArithmeticDef_2572 x u).map (mapRingHom (V.artinGaloisDef_1148 o)) :=
      funext fun u => WittSubspaceNs8.polynomial_rings_eq_lem_3174 _ _ _ _
    have hA := h_step_hyp_19738 o
    rw [← h_step_hyp_50370, ← h_finrank_eq_hyp_16] at hA
    have h_eq_hyp_724 := (h_norm_lt_hyp_26.map (V.artinGaloisDef_1148 o)).artin_galois_prop_lem_864 hA
    have hcs : ∀ c, s.σ.artinGaloisDef_798 (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => V.artinGaloisDef_1148 o (x l))) (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => V.artinGaloisDef_1148 o (x l))) c =
        s.σ.artinGaloisDef_798 (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).artinGaloisDef_428 s.σ.polynomial_rings_eq_lem_6236))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122)))
        (fun u => ((N u).map (mapRingHom (V.value_2 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122))) c :=
      fun c => funext fun j => by
        simp only [WittSubspaceNs8.artinGaloisDef_798, WittSubspaceNs8.artinGaloisDef_1272]
        rw [e1, e2 _ (h_step_hyp_7254 c j)]
    refine (V.C o).artin_galois_prop_lem_1660 h_eq_hyp_724 e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((h_le_hyp_8788 u).2 o).2 c
      (by rw [WittSubspaceNs8.polynomial_rings_eq_lem_3174, V.artin_galois_eq_lem_10520])
    · simp only [WittSubspaceNs8.artinGaloisDef_1550]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [WittSubspaceNs8.artinGaloisDef_428]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, SchemesCurvesNs922, t, W, h_norm_lt_hyp_26, h_step_hyp_3848, h_step_hyp_39566, fun c o => by rw [h_mem_hyp_2504, h_ne_zero_hyp_72], fun o => by rw [matrix_linear_eq_of_mvpoly_poly_lem_444, hπ],
    fun o i => by rw [zmodDef_48]; rfl, matrix_linear_exists_lem_1318, h_step_hyp_44912, h_cont_hyp_88, h_step_hyp_57336⟩

end ArtinGaloisNs388

end Arithmetic2.CurveReduction
