import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.MatrixLinearNs2614PolynomialRingsEq

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2614
open MatrixLinearNs2372 OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (f : IsFinrankExistsPred178) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (b : DetStruct g r M 𝒯) {𝔩 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)}
include l f in
theorem _root_.WittSubspaceNs918.polynomial_rings_iff_lem_290 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (g : ℕ) : ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (𝔩 : Lie (g + r)) T, ArtinGaloisNs1668 𝔩 T → ∃ s, ∀ z ∈ absDef_574 g r,
    (∀ f ∈ polynomial_rings_iff_lem_218 (co M), (∀ y ∈ submoduleAbsDef 𝔩 T, f y = 0) → f z = 0) → ∃ δ : IsMultiplicativeSpectrumPoint (g + r), (ArtinGaloisNs1668 𝔩 (arithmeticAction δ.1 s) ∧ finrankDef_12 𝔩 (arithmeticAction δ.1 s) = finrankDef_12 𝔩 T) ∧
      ∃ γ ∈ artin_galois_eq_lem_4852 g r M, arithmeticAction γ.1 z ∈ submoduleAbsDef 𝔩 (arithmeticAction δ.1 s) := ArtinGaloisNs298.PolynomialRingsNs256.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.val_fld_3830 g r).2.1
  have m := (q T n.1).1.tensor_liouville_le_lem_206 l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : subsetEqualIndicator g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.val_fld_5846 g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, matrix_linear_eq_lem_12938⟩ := (core_arithmetic_exists_lem_182 z hz s s2.1).1 fun P hP => (witt_subspace_eq_lem_336 P hP).2.elim fun k hk =>
    h _ (convex_measure_eq_lem_120 (co M) (co M s) hk) fun y hy => (core_arithmetic_exists_lem_182 y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]
      exact ⟨m.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le T hy), s2, ((l.val_fld_546 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.val_fld_546 g r 𝔩 _ ((((l.val_fld_3830 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.matrix_linear_le_lem_1848 l).trans inf_le_right))).2.1 _ matrix_linear_eq_lem_12938
  have e := (l.val_fld_3704 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 matrix_linear_eq_lem_12938 c2).2.1
  rw [s2.submodule_mem_lem_382 l c2, m.submodule_mem_lem_382 l c1, ← (l.val_fld_3704 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (matrix_linear_mem_lem_1500 𝔩 c1.1)⟩
end OptimalSubvarieties.MatrixLinearNs2614
end
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2614
open MatrixLinearNs2372 OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura.MatrixLinearNs1010 (finrank_le_lem_280 artinGaloisDef_14 IsSubmoduleIffPred IsAbsPropPred2 complex_analytic_mem_lem_16)
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_1206 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : MixedShimura.CoreArithmeticStruct268) : WittSubspaceNs918.IsWittSubspaceEqPred1074 inf_place_fld_8 := fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (WittSubspaceNs918.polynomial_rings_iff_lem_290 a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, IsNormLePred22⟩ r 𝔩 T n => by
  have b := a.b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨⟨h_step_hyp_59978, mvpolyPolyDef_182⟩, -⟩ := a.b.val_fld_2890 g r M c 𝒯 hg
  obtain ⟨s, IsNormLePred22⟩ := IsNormLePred22 r 𝔩 T n
  have hW : submoduleAbsDef 𝔩 T ⊆ absDef_574 g r := fun _ h => h.1
  have : Countable (IsMultiplicativeSpectrumPoint (g + r)) := have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, IsTensorLiouvilleLePred, r1⟩ := finrank_le_lem_280 a.G a.k mvpolyPolyDef_182 hW (m := finrankDef_12 𝔩 T) (fun δ : {δ : IsMultiplicativeSpectrumPoint (g + r) // ArtinGaloisNs1668 𝔩 (arithmeticAction δ.1 s) ∧ finrankDef_12 𝔩 (arithmeticAction δ.1 s) = finrankDef_12 𝔩 T} =>
    submoduleAbsDef 𝔩 (arithmeticAction δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.val_fld_3120 g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, sum_eq_of_diff_lem a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := IsNormLePred22 z h.1 h.2; ⟨⟨δ, d⟩, _, e, matrix_linear_eq_lem_3008 (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.val_fld_3120 g r 𝔩 T n
  obtain ⟨v, f, -⟩ := artinGaloisDef_14 a.G a.k mvpolyPolyDef_182 hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (sum_eq_of_diff_lem a.b h) (core_arithmetic_eq_lem_19028 a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := matrix_linear_exists_lem_198 a.G a.l b n (fun s k => MixedShimura.ConvexMeasureNs386.abs_exists_lem_34 a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := IsSubmoduleIffPred K2 (fun x u => supp_abs_ne_lem b (K1 u).1) (fun c => (cont_abs_ne_zero_lem_6 a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, MixedShimura.MatrixLinearNs1010.mvpoly_poly_iff_lem_150 (MixedShimura.MatrixLinearNs1010.core_arithmetic_ne_zero_lem_678 p q0) h0 ((funext fun i => (C.mvpoly_poly_iff_lem_160 p c i).symm).trans e)⟩) K IsTensorLiouvilleLePred r1
  refine (congrArg (F.Closed2 (absDef_574 g r) (polynomial_rings_iff_lem_218 (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact complex_analytic_mem_lem_16 ⟨hy.1, fun _ _ e => e y hy⟩ (polynomial_rings_mem_lem_578 a.G a.l (tensor_liouville_eq_lem_816 a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end OptimalSubvarieties.MatrixLinearNs2614
end
