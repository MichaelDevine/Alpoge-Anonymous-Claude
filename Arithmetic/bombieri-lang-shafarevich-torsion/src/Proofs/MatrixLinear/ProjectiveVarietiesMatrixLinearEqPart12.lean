import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs374MatrixLinear1026

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open Set SmoothHypersurfaces

theorem matrix_linear_eq_lem_11434 : CoreArithmeticNs14 → MatrixLinearStruct176 → IsMatrixLinearEqPred262 → IsMatrixLinearEqPred26 → IsMatrixLinearEqPred1236 := by
  intro _ artinGaloisDef_132 matrix_linear_le_lem_2338 prod_eq_of_matrix_sum_lem k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := artinGaloisDef_132 k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => MatrixLinearNs374.matrix_linear_mem_lem_2820 j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let mvpolyPolyDef_1070 : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have abs_ne_zero_lem_140 : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => MatrixLinearNs374.core_arithmetic_prop_of_tendsto_lem_2 (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let h_step_hyp_45978 : Fin p → Derivation ℂ A' A' := fun c => MatrixLinearNs374.matrixLinearDef_1026 A' (δ' c) (abs_ne_zero_lem_140 c)
  have _i := hr.mvpoly_poly_exists_lem_126
  have hr' : TensorLiouvilleNs170 (fun i => (mvpolyPolyDef_1070 (τ i) : L)) δ' (fun i => (mvpolyPolyDef_1070 (y i) : L)) A' :=
    ⟨rfl, MatrixLinearNs374.mvpoly_poly_exists_lem_126 j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, abs_ne_zero_lem_140⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp mvpolyPolyDef_1070, fun c =>
    (congrArg φ (Subtype.ext (hj c) : mvpolyPolyDef_1070 (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := matrix_linear_le_lem_2338 k ℂ A A' J J' σ p u u' θ ϑ ν mvpolyPolyDef_1070 δ h_step_hyp_45978 G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := prod_eq_of_matrix_sum_lem L p m A' (fun i => mvpolyPolyDef_1070 (τ i)) δ' h_step_hyp_45978 (fun i => mvpolyPolyDef_1070 (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (complexAnalyticDef_134 mvpolyPolyDef_1070 G) (complexAnalyticDef_134 mvpolyPolyDef_1070 G') (P.complexAnalyticDef_134 mvpolyPolyDef_1070) (fun h => (M h).map mvpolyPolyDef_1070) (fun h => mvpolyPolyDef_1070 ∘ a h) (fun h => mvpolyPolyDef_1070 (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => witt_subspace_eq_lem_2272 _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map mvpolyPolyDef_1070⟩
  have on : ∀ i, ((mvpoly_poly_eq_lem (fun i => mvpolyPolyDef_1070 (τ i)) i : A') : L) = j (mvpoly_poly_eq_lem τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have matrix_linear_eq_lem_4104 : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((MatrixLinearNs374.polynomial_rings_iff_lem_60 O).2
      ⟨(map_ne_zero j).2 matrix_linear_eq_lem_4104, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map mvpolyPolyDef_1070 (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * convexMeasureDef_624 π' (fun (t : Fin n) c => (((M h₀).map mvpolyPolyDef_1070 (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, convexMeasureDef_624, MatrixLinearNs374.sum_prod_eq_lem_42] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := MatrixLinearNs374.sum_exists_lem_8 j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha core_arithmetic_eq_lem_15176 i I => ?_⟩
  obtain ⟨O', ho', cm, subsetLogPrice⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (MatrixLinearNs374.polynomial_rings_iff_lem_60 O).1 core_arithmetic_eq_lem_15176
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((MatrixLinearNs374.polynomial_rings_iff_lem_60 O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine subsetLogPrice q c (fun l => (mvpoly_poly_eq_lem τ i : A) * convexMeasureDef_624 (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact MatrixLinearNs374.sum_prod_eq_lem_38 j c x (mvpoly_poly_eq_lem τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end ProjectiveVarieties
