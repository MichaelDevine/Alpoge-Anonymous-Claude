import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.MatrixLinear.MatrixLinearNs1214FrameMatrixLinearIff

open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem matrix_linear_eq_lem_1302 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4 := by
  intro matrix_linear_eq_lem_3360 matrix_coeff_sum_exists_lem str IsSubmoduleMatrixMatrixIffPred S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨matrixLinearDef_800, e, e', -, -, -, log_height_discr_finrank_exists_lem, -, -, -, -, -, -, -, -, ad, -⟩ := matrix_coeff_sum_exists_lem S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have matrix_linear_le_lem_1054 := IsSubmoduleMatrixMatrixIffPred S P hP
  have mvpoly_poly_det_exists_lem_2 : MatrixLinearNs42 P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← matrixLinearDef_800.val_fld_26 u v, ← matrixLinearDef_800.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have coreArithmeticDef_2492 : ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem) => (ad y m).elim fun y' h => MatrixLinearNs1214.mul hb (y := y) (y' := y') h.2.symm (coreArithmeticDef_2492 y m) (coreArithmeticDef_2492 y' h.1) (matrixLinearDef_1188 b) fun _ => rfl
  have m1 : matrixLinearDef_1188 b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (MatrixLinearNs1214.norm_abs_le_lem_98 (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have core_arithmetic_mem_lem_184 : P.N ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (Or.inl rfl)
  have matrixLinearDef_444 : P.L ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h_mem_hyp_1864 : P.Λ ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have mvpolyPolyIdealDef_116 := (MatrixLinearNs1214.witt_subspace_eq_of_mvpoly_poly_lem (matrixLinearDef_1188 b) m1 (T := P.T) fun x => ((mu _ (add_mem core_arithmetic_mem_lem_184 (P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem (sub_mem matrixLinearDef_444 h_mem_hyp_1864) _))).1 x).2).2
  have wt : ∀ X c, ConvexMeasureNs1494 P.h X c → ConvexMeasureNs1494 (matrixLinearDef_1188 b P.h) (matrixLinearDef_1188 b X) c := fun X c h => by
    unfold ConvexMeasureNs1494 at h ⊢
    rw [← ((mu _ log_height_discr_finrank_exists_lem).1 X).1, ← ((mu _ log_height_discr_finrank_exists_lem).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.derivDef_8 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.matrixLinearDef_1004 (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.IsPolynomialRingsExistsPred102 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.matrixLinearDef_476 (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have schemesCurvesDef_666 : ∀ X ∈ [(P.d, P.d'), (P.derivDef_8, P.matrixLinearDef_1004), (P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_476)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, MatrixLinearNs696.ConvexMeasureNs724 X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a matrix_eq_lem_2602 p => by
    obtain ⟨u, -, s, -, h⟩ := matrix_linear_le_lem_1054 a (sp ▸ matrix_eq_lem_2602) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (MatrixLinearNs1214.tendsto_abs_eq_lem_4 h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => MatrixLinearNs1214.bound hb _ _ (MatrixLinearNs1214.norm_abs_le_lem_86 x) β, ?_, fun s z t => ⟨MatrixLinearNs1214.matrix_linear_eq_zero_lem_1486 mvpoly_poly_det_exists_lem_2 ?_, MatrixLinearNs1214.matrix_linear_eq_zero_lem_1486 mvpoly_poly_det_exists_lem_2.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (mvpolyPolyIdealDef_116 _).symm.trans ((congrArg (matrixLinearDef_1188 b) hP.1.matrixLinearDef_1292).trans (map_zero _))
  · exact (map_sum (matrixLinearDef_1188 b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (mvpolyPolyIdealDef_116 _)))
  · rw [← ((mu _ matrixLinearDef_444).1 _).1, ← ((mu _ matrixLinearDef_444).1 _).2, ← map_sub, hP.1.sl.prop_fld_2216]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (MatrixLinearNs1214.witt_subspace_eq_of_mvpoly_poly_lem (matrixLinearDef_1188 b) m1 fun x => ((mu _ h_mem_hyp_1864).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(MatrixLinearNs1214.size hb u).1, (MatrixLinearNs1214.size hb u).2, MatrixLinearNs1214.matrix_linear_iff_lem_974 u⟩
  · refine List.forall_mem_cons.2 ⟨MatrixLinearNs1214.primeCardDef hb mvpoly_poly_det_exists_lem_2 (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (schemesCurvesDef_666 (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨MatrixLinearNs1214.primeCardDef hb matrixLinearDef_800.val_fld_26 (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (schemesCurvesDef_666 (P.derivDef_8, P.matrixLinearDef_1004) (.tail _ (.head _))), List.forall_mem_singleton.2
        (MatrixLinearNs1214.primeCardDef hb matrixLinearDef_800.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (schemesCurvesDef_666 (P.IsPolynomialRingsExistsPred102, P.matrixLinearDef_476) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((matrix_linear_eq_lem_3360 _ P.n P.T).2.2.2 S MatrixLinearNs1214.rho 0 s (Nat.zero_le _) (t.trans (by simp [coreArithmeticDef_22]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end ProjectiveVarieties.CoreArithmeticNs3214
