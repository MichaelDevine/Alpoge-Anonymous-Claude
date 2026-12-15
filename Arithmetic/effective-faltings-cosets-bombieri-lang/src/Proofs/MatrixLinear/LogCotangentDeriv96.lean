module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEq
public import Proofs.MatrixLinear.MatrixLinearNs2620LinIndep88

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace MatrixLinearNs2620

def derivDef_96 (ω : PolynomialRingsNs1216 ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.value_2 a o x D
  map_add' D D' := by funext a; simp [PolynomialRingsNs1216.value_2, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [PolynomialRingsNs1216.value_2, Finset.mul_sum, mul_left_comm]

theorem submodule_mem_lem_96 {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem matrix_linear_prop_of_submodule_lem_52 (ω : PolynomialRingsNs1216 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.value_2 a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value_2 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := K) hgen
  obtain ⟨bas, artin_galois_eq_lem_1764⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have matrix_linear_eq_lem_5150 := sum_eq_lem_2600 (M := M) hy (fun i => bas i) artin_galois_eq_lem_1764 D
  have hsum : (fun a => ω.value_2 a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.value_2 a o ξ (bas i)) := by
    funext a
    simp only [PolynomialRingsNs1216.value_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => artin_galois_eq_of_mvpoly_poly_lem_32 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => matrix_linear_eq_lem_5150 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := submodule_mem_lem_96 (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end MatrixLinearNs2620

namespace PolynomialRingsNs1216.PolynomialRingsNs1508
variable {ω : PolynomialRingsNs1216 ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem matrix_linear_prop_lem_1436 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {P : G.CoreArithmeticNs62 K} {p : G.CoreArithmeticNs62 E}
    (h : P.Specialises E p) : P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E K) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
  obtain ⟨u, -, hrep⟩ := hm.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem matrix_linear_eq_lem_228 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) (t : G.CoreArithmeticNs62 E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.matrix_eq_lem_46 hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.matrix_linear_eq_lem_104 hρ _ h1

end PolynomialRingsNs1216.PolynomialRingsNs1508

theorem matrix_linear_eq_lem_7490 : MatrixLinearNs2620 := by
  intro k _ _ r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have h_le_hyp_2834 : ∀ D : Derivation E K K, (fun a => ω.value_2 a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let h_step_hyp_5776 := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (h_step_hyp_5776 j : Fin ω.g → E)
  have hu : LinearIndependent E u := h_step_hyp_5776.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have h_submodule_mem_hyp_8 : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨h_step_hyp_5776.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (h_step_hyp_5776.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 k E K K
  have h_eq_hyp_7050 : P.Specialises E P := fun _ _ _ h => h
  have hPs := G.matrix_linear_prop_lem_1436 hρ hs
  have S1 := G.polynomial_rings_prop_of_inj_lem_60 hρ i i' hi h_eq_hyp_7050 hPs
  have CoreArithmeticNs2740 := G.polynomial_rings_prop_of_inj_lem_60 hρ i i' hi hp hq
  obtain ⟨b, δ, x, h_nat_deg_le_hyp_34, hx, h_step_hyp_60002, hxc, -⟩ := S1.convex_measure_exists_lem_112 hρ
  have h_ne_hyp_106 : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let polynomial_rings_eq_lem_7034 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let artinGaloisDef_1050 : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).ConvexMeasureNs74 fun l => (F.val.restrictScalars k) (polynomial_rings_eq_lem_7034 l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).ConvexMeasureNs74 fun l => (F.val.restrictScalars k) (artinGaloisDef_1050 l) :=
      G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E K) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (-s))
    obtain ⟨z, hz, -⟩ := G.polynomial_rings_eq_of_inj_lem_20 (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) polynomial_rings_eq_lem_7034 artinGaloisDef_1050 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, h_step_hyp_63212⟩ := hz.artin_galois_ne_zero_lem_280 hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun h_step_hyp_63212 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_step_hyp_63212 l]
    exact mul_mem hcF (z l).2
  have h_log_abs_hyp_18 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let h_step_hyp_51638 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have h_step_hyp_12180 : IntermediateField.adjoin E (Set.range h_step_hyp_51638) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have prop_fld_2202 : ω.IsAbelianHeightsEqZeroPred8 b h_step_hyp_51638 := ⟨h_step_hyp_60002.1, Subtype.ext h_step_hyp_60002.2.1, fun i => Subtype.val_injective
      ((MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (L.val.restrictScalars k) h_step_hyp_51638 (ρ i)).symm.trans (h_step_hyp_60002.2.2 i))⟩
    let W := MatrixLinearNs2620.derivDef_96 (E := E) ω b h_step_hyp_51638
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := mvpoly_poly_submodule_exists_lem_6 L b h_step_hyp_51638 prop_fld_2202 (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range h_step_hyp_51638)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_step_hyp_12180 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range h_step_hyp_51638)))
    have h_submodule_hyp_10 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => MatrixLinearNs2620.submodule_mem_lem_96 u (h_submodule_mem_hyp_8 j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.IsAbelianHeightsEqZeroPred8 o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have h_mem_hyp_3774 : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, h_le_hyp_440⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (C := L) (K := K₂) D
      have h_step_hyp_9322 := G.polynomial_rings_eq_lem_3870 hρ (i.restrictScalars k) hP
      have h_le_hyp_5894 := G.polynomial_rings_eq_lem_3870 hρ (i'.restrictScalars k) hP
      have abelianHeightsDef_556 : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.value_2 a o (fun l => i (ξ l)) D₂) - fun a => ω.value_2 a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b h_step_hyp_9322 h_le_hyp_5894 h_nat_deg_le_hyp_34 (hc i) (hc i') h_step_hyp_60002 a (D₂.restrictScalars k))
        simp only [W, MatrixLinearNs2620.derivDef_96, LinearMap.coe_mk, AddHom.coe_mk, PolynomialRingsNs1216.value_2, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (L.val.restrictScalars k) h_step_hyp_51638 _).symm
        · exact (h_le_hyp_440 (h_step_hyp_51638 l)).symm
      rw [abelianHeightsDef_556]
      exact h_submodule_hyp_10 (Submodule.sub_mem _ (MatrixLinearNs2620.matrix_linear_prop_of_submodule_lem_52 ω o ξ hgen e h_le_hyp_2834 i D₂)
        (MatrixLinearNs2620.matrix_linear_prop_of_submodule_lem_52 ω o ξ hgen e h_le_hyp_2834 i' D₂))
    have h1 := MatrixLinearNs2620.matrix_linear_le_of_submodule_inj_lem (M := K₂) h_step_hyp_12180 W hW u h_mem_hyp_3774
    have h2 := MatrixLinearNs2620.matrix_linear_le_of_lin_indep_lem_2 hgen (MatrixLinearNs2620.derivDef_96 (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (MatrixLinearNs2620.submodule_mem_lem_96 (M := K) e (h_step_hyp_5776 j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [h_ne_hyp_106, IntermediateField.topEquiv.trdeg_eq]; exact h_log_abs_hyp_18
  have MatrixLinearNs2454 := S1.artin_galois_prop_lem_134 h_nat_deg_le_hyp_34 hx h_step_hyp_60002.2.1 hxc.2.1 ht
  have MatrixLinearNs1934 := G.polynomial_rings_prop_lem_1036 hρ (MatrixLinearNs2454.trans CoreArithmeticNs2740) (-s)
  simpa only [map_neg, G.matrix_linear_eq_lem_228 hρ, sub_neg_eq_add, sub_add_cancel] using MatrixLinearNs1934

end Corollaries.LogCotangent
