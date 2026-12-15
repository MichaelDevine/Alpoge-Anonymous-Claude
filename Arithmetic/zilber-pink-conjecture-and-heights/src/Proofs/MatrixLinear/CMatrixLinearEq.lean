import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256
import Proofs.MatrixLinear.CMatrixLinear412
import Proofs.MatrixLinear.CDegAbsEq
import Proofs.MatrixLinear.OptimalSubvarietiesSumLt180
import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRingsExists
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearMatrix
import Proofs.CoreArithmetic.KMatrixLinearIff

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042)
include G l
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_eq_lem_13406 {inf_place_fld_8 : ℕ} (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsMatrixExistsPred246 inf_place_fld_8) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (val_lt_lem_128 : IsTensorLiouvilleMemPred4) (gc : IsComplexAnalyticExistsPred40) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (cl : CoreArithmeticNs2082) (core_arithmetic_eq_lem_23704 : AbsStruct78) : IsMvpolyPolyFinrankLePred10 inf_place_fld_8 := by
  refine fun g => PolynomialRingsNs256.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := core_arithmetic_eq_lem_23704 g r M c 𝒯 hg 𝔲 D
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q F.AlgebraicNumbers
  have key : ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 → F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) ∧
      F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) + Module.finrank ℚ 𝔲 = finrankDef_12 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) = F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) F.AlgebraicNumbers x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hy.1, fun f m z =>
          (convex_measure_eq_zero_lem_1000 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := matrix_linear_exists_lem_322 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T), submoduleAbsDef (subsetEqualIndicator g 𝔲) y ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := core_arithmetic_exists_lem_986 G l a hy
      (submodule_exists_lem_20 (h' 𝔲 u) y).trans h.2
    have e2 : abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (witt_subspace_eq_lem_336 m)⟩)
      (abs_eq_lem_836 ((core_arithmetic_exists_lem_182 _).2 ⟨e1 ▸ core_arithmetic_mem_lem_608 _ _ _ _, st⟩) (artin_galois_mem_lem_1248 _ hx))
    rw [← e, (matrix_linear_ne_zero_lem_334 x hx.1).2.2.2 (e1 ▸ st x (artin_galois_mem_lem_1248 _ hx)), e2, (matrix_linear_ne_zero_lem_334 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.val_fld_3504 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have artinGaloisDef_260 := fun T h => ((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (artinGaloisDef_260 p hp).1, le_sup_right, rfl⟩, artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((artinGaloisDef_260 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => artin_galois_mem_lem_1248 _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, matrix_linear_prop_lem_2142 G mvpoly_poly_eq_lem_1986 hg b artin_galois_eq_lem_5126 D fun y hy => (core_arithmetic_exists_lem_986 G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨h_step_hyp_41076, h, h'⟩ := core_arithmetic_exists_lem_986 G l a m
    exact matrix_linear_eq_lem_8302 G l (fun _ h => h.1) ((submodule_exists_lem_20 (sup_le (h.1.matrix_linear_le_lem_1848 l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ hσ p hp
    exact ⟨p', matrix_linear_prop_lem_412 D co, Nat.add_right_cancel ((key _ p' (artinGaloisDef_260 p' mk.tgt).1 le_sup_right).2.trans
      ((val_lt_lem_128 g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (artinGaloisDef_260 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_mem_hyp_2676⟩ := (l.val_fld_1900 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : IsMultiplicativeSpectrumPoint (g + r)) 𝔥 => abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction γ⁻¹.1 '' {x | ConvexMeasureNs1540 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.val_fld_1226 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 G γ 𝔥
    obtain ⟨t1, -, t⟩ := matrix_linear_dvd_lem_14 G l hγ val_lt_lem_128
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, h_step_hyp_41076, (h_mem_hyp_2676 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | ConvexMeasureNs1540 h_step_hyp_41076 x} = arithmeticAction γ.1 '' submoduleAbsDef 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.artin_galois_iff_lem_678.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ submoduleAbsDef 𝔥 T) => (core_arithmetic_eq_lem_24950 G l hγ (matrix_linear_eq_lem_3084 l i) h.1).symm]
    refine Set.Subset.antisymm (matrix_linear_eq_lem_8302 G l (fun _ h => h.1) ?_) (matrix_linear_eq_lem_8302 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l m) hy.1]

end OptimalSubvarieties.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042)
include G l
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_eq_lem_4826 {inf_place_fld_8 : ℕ} (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsMatrixExistsPred246 inf_place_fld_8) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (gc : IsComplexAnalyticExistsPred40) (cl : CoreArithmeticNs2082) : IsMvpolyPolyCoeffIffPred10 (inf_place_fld_8 + 1) := by
  refine fun g => PolynomialRingsNs256.mono (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (good g).up (good (g + g)).convex_measure_eventually_lem_2) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, h_step_hyp_7054, hg₂⟩ r 𝔮 𝔟 val_fld_1926 val_fld_1400 a a' sl ha hw ha'
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨𝔥, h_iff_hyp_74⟩ := (l.val_fld_366 g r g r).2.2.2 𝔮 𝔟 val_fld_1926 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_iff_hyp_74 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (mvpoly_poly_eq_lem_1986 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℂ) := {P | (Over F.AlgebraicNumbers P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, ConvexMeasureNs1540 𝔮 x → ConvexMeasureNs1540 val_fld_1926 y → y ∈ submoduleAbsDef 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : tensorLiouvilleDef_74 g r M → ℂ}, ConvexMeasureNs1122 x x' → ConvexMeasureNs1122 y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ' ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ'.1 p') ∧
        arithmeticAction γ'.1 p' ∈ submoduleAbsDef 𝔟 (arithmeticAction γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := matrix_linear_exists_lem_322 cl hg₂ a₂ ((coreArithmeticDef_2492 _ _ M c₂ h_step_hyp_7054 hg₂).off _ (((l.val_fld_366 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨polynomial_rings_prop_of_mvpoly_poly_lem_910 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.artin_galois_iff_lem_678.2 ((h_iff_hyp_74 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_iff_hyp_74 z).1 (a₂.artin_galois_iff_lem_678.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', matrix_linear_eq_lem_9940⟩ := b.sep p' hp' y a2.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, matrix_linear_eq_lem_9940 ▸ a2, e2 ▸ matrix_linear_eq_lem_9940 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.val_fld_6430 _ (polynomial_rings_eq_lem_6862 _ _)).2.1 _ ((Set.countable_iUnion (ι := IsMultiplicativeSpectrumPoint (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | ConvexMeasureNs1540 𝔮 (arithmeticAction δ.1 a) ∧ y ∈ submoduleAbsDef 𝔟 (arithmeticAction δ.1 a) ∧ ConvexMeasureNs1540 val_fld_1926 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact mvpoly_poly_iff_lem_160 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (artin_galois_mem_lem_1248 _
        ((l.val_fld_3704 g r 𝔮 𝔟 val_fld_1926 𝔲 val_fld_1400 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.artin_galois_iff_lem_678.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have matrixMatrixDef_222 : ∀ t ∈ F.AlgebraicNumbers, σ t = t := fun t h => fx t ((le_sup_left : F.AlgebraicNumbers ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (matrixMatrixDef_222 _ (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (matrixMatrixDef_222 _ (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, matrixMatrixDef_222 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_12252 (polynomial_rings_eq_lem_1118 (D.matrix_linear_ne_zero_of_matrix_lem_2 ha.1) fx)
      (matrix_linear_prop_lem_412 D c1).2.2) (D.combinatorics_graph_prop_lem_1018 G l hγ c1.2.1))
    have core_arithmetic_le_lem_4728 := tensor_liouville_eq_lem_816 l hδ
    have w := submodule_exists_lem_20 u _ (((matrix_linear_dvd_lem_14 G l core_arithmetic_le_lem_4728 ((l.val_fld_1450 g r _ ((l.val_fld_346 g r).2.2.1 δ core_arithmetic_le_lem_4728).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨polynomial_rings_mem_lem_578 G l core_arithmetic_le_lem_4728 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (linear_recurrence_iff_lem_90 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact mvpoly_poly_iff_lem_160 (matrix_linear_eq_lem_12252 (matrix_linear_prop_lem_412 D₁ c2).2.2 (D₁.combinatorics_graph_prop_lem_1018 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (matrix_linear_eq_lem_3008 (((b.mem γ).1 hγ).2 p hp)) (matrix_linear_eq_lem_3008 (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end OptimalSubvarieties.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_eq_lem_8508 {inf_place_fld_8 : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsMatrixExistsPred246 inf_place_fld_8) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (cl : CoreArithmeticNs2082) : IsMatrixMemPred8 inf_place_fld_8 := by
  refine fun g => PolynomialRingsNs256.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 IsMatrixSumEqPred2 => ?_
  classical
  have b := coreArithmeticDef_2492 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (complexAnalyticDef_96 r → ℤ) →ₗ[ℤ] (SchemesCurvesNs400 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ SchemesCurvesNs400 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (tensorLiouvilleDef_74 g r M →₀ ℕ) := {β | ∀ v ∈ SchemesCurvesNs400 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (complexAnalyticDef_96 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [core_arithmetic_prop_lem_2660, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have MatrixLinearNs996 : 0 < Fintype.card (complexAnalyticDef_96 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (complexAnalyticDef_96 r) * (K + 1) = N at dA MatrixLinearNs996
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, primeDef_258⟩ : ∃ α : Fin n → tensorLiouvilleDef_74 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', IsDegMemPred 𝔲 (α i) (α i') := fun i i' => matrix_linear_iff_lem_942.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : complexAnalyticDef_96 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => primeDef_258 (matrix_det_eq_lem c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_1496, prod_eq_lem_68]
  choose ι hι using fun c (k : tensorLiouvilleDef_74 g r M) => primeDef_258 (matrix_det_eq_lem c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_1496, map_add, prod_eq_lem_68, combinatorics_graph_prop_lem_1212, up]
  choose tensorLiouvilleDef_126 hp using fun c i => primeDef_258 (matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_1496, prod_eq_lem_68, sum_eq_lem_1496]
  have log_norm_eventually_lem_2 : ∀ c β, β + degree β • α (i₀ c) = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, combinatorics_graph_prop_lem_1212, matrix_linear_eq_lem_12092]
      conv_lhs => rw [← up k.1]
      simp only [map_add, matrix_linear_eq_lem_12092, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := primeDef_258 (matrix_det_eq_lem c fun o => (K + 1 + a o).toNat) fun v core_arithmetic_eq_lem_15176 => by
        rw [sum_eq_lem_1496, prod_eq_lem_68, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v core_arithmetic_eq_lem_15176, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_eq_hyp_8490, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_eq_hyp_8490]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have inj_ne_zero_lem_14 : ∀ {x : tensorLiouvilleDef_74 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, mvpolyPolyDef_182 x (matrix_det_eq_lem c d) ≠ 0 := fun h d => by
    rw [prod_eq_lem_58]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ absDef_574 g r, ∀ s : Finset (tensorLiouvilleDef_74 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsDegMemPred 𝔲 β β') →
      ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : complexAnalyticDef_96 r → ℕ), ∀ o, IsMvpolyPolyCardExistsPred10 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (IsMvpolyPolyCardExistsPred10 β₀), fun o => _ - IsMvpolyPolyCardExistsPred10 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (matrix_det_eq_lem c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (IsMvpolyPolyCardExistsPred10 β o : ℤ) - IsMvpolyPolyCardExistsPred10 β₀ o) ((hφ _).2 fun v core_arithmetic_eq_lem_15176 => by
        have := matrix_linear_iff_lem_942.1 (hs β hβ β₀ hβ₀) v core_arithmetic_eq_lem_15176
        rw [sum_eq_lem_1496, sum_eq_lem_1496, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) = matrix_det_eq_lem c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [log_norm_eventually_lem_2]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨matrix_det_eq_lem c d₀ + m • α (i₀ c), degree z₀, supp_deg_iff_lem.1 (by
      rw [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_8246, h₀]; exact mul_ne_zero (inj_ne_zero_lem_14 hc _) (pow_ne_zero _ (inj_ne_zero_lem_14 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 ?_)
    rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M, ∀ i, (∀ x : tensorLiouvilleDef_74 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → mvpolyPolyDef_182 x (α i) ≠ 0) → i ∈ V, IsMatrixSumEqPred2,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, polynomial_rings_mem_lem_236⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ => ?_, ?_⟩,
    fun π i => primeDef_258 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact inj_ne_zero_lem_14 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => mvpolyPolyDef_182 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 polynomial_rings_mem_lem_236 i (hc i h)
    have TensorLiouvilleStruct38 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → mvpolyPolyDef_182 y z = mvpolyPolyDef_182 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 (by rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, e])))) fun T _ => by
          rw [map_sub, supp_iff_lem_56, supp_iff_lem_56, deg_abs_eq_lem_4, deg_abs_eq_lem_4, e, sub_self]
      rwa [map_sub, supp_iff_lem_56, supp_iff_lem_56, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (Set.range fun o i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) (fun i => y (tensorLiouvilleDef_126 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ inj_ne_zero_lem_14 h _) fun p q h => by
        have := TensorLiouvilleStruct38 (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (p i)) (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (matrix_det_eq_lem c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [abs_sum_prod_mem_lem_2, matrix_linear_eq_lem_1586] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have sumDef_200 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ inj_ne_zero_lem_14 h _
    have core_arithmetic_le_lem_1694 : ∀ k, (∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (hc _ fun x a a' => by
      rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one]; exact mul_ne_zero (inj_ne_zero_lem_14 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      core_arithmetic_le_lem_1694 _ fun x a _ => a u h⟩, fun o => ⟨c o, core_arithmetic_le_lem_1694 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, matrix_linear_eq_lem_13820]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change mvpolyPolyDef_182 _ _ = 0
              rw [h₀, prod_eq_lem_58]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := tensorLiouvilleDef_6 (M := M) l mvpoly_poly_eq_lem_1986 hT fun o => mul_ne_zero (torus_fourier_ne_zero_lem_4 (τ o))
              (inj_ne_zero_lem_14 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change mvpolyPolyDef_182 _ _ = _; rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one])
        rw [map_mul, eval_X, matrix_linear_eq_lem_13820] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left sumDef_200
    refine ⟨T, hT, matrix_linear_eq_lem_12252 (matrix_linear_prop_of_deg_lem dg par) (matrix_linear_eq_lem_3008 ⟨y (i₀ c) ^ N, pow_ne_zero _ sumDef_200, funext fun i => ?_⟩)⟩
    have := TensorLiouvilleStruct38 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (tensorLiouvilleDef_126 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← log_norm_eventually_lem_2, dg])
    simp only [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one, matrix_linear_eq_lem_2352] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, primeSpectrumIdealPrimeSpectrumDef_10]
    refine (deg_eq_lem_64 _ _ _).trans ?_
    rw [abs_eq_lem_658, sum_eq_lem_1496]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', IsDegMemPred 𝔲 β β' → mvpolyPolyDef_182 (co M T') β * mvpolyPolyDef_182 (co M T) β' = mvpolyPolyDef_182 (co M T') β' * mvpolyPolyDef_182 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := IsAbsExistsPred358 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, prod_eq_lem_2 α (co M T') (j i) = ρ ^ e * ∏ i, prod_eq_lem_2 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (mvpolyPolyDef_182 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (matrix_linear_eq_lem_11870 (by simp))
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (SchemesCurvesNs400 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_lem_58]
        rw [div_eq_div_iff (inj_ne_zero_lem_14 hc _) (inj_ne_zero_lem_14 hc _)]
        exact cr _ _ (matrix_linear_iff_lem_942.2 fun v core_arithmetic_eq_lem_15176 => by rw [sum_eq_lem_1496, sum_eq_lem_1496, prod_eq_lem_68, prod_eq_lem_68, h v core_arithmetic_eq_lem_15176])
    obtain ⟨a, S, m, e2⟩ := matrix_linear_exists_of_submodule_lem_2 hw
    obtain ⟨m', matrix_linear_eq_lem_9940⟩ := matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, torus_fourier_ne_zero_lem_4 a, funext fun k => by
      rw [e1, Pi.smul_apply, matrix_linear_eq_lem_9940, primeSpectrumIdealPrimeSpectrumDef_10, e2, artin_galois_eq_lem_10166, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine matrix_linear_eq_lem_12252 ?_ (matrix_linear_prop_of_deg_lem dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, torus_fourier_ne_zero_lem_4 (core_arithmetic_le_lem_114 (α (i₀ c)) S), funext fun i =>
      (matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m) (α i)).trans (by rw [submodule_exists_lem_32 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end OptimalSubvarieties.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_prop_lem_288 {inf_place_fld_8 : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (go : IsMatrixExistsPred246 inf_place_fld_8) (al : IsMvpolyPolyFinrankLePred10 inf_place_fld_8) :
    IsPolynomialRingsMemPred4 inf_place_fld_8 := fun g => PolynomialRingsNs256.mono (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ p') → D.coreArithmeticDef_62 p' ⊆ D.coreArithmeticDef_62 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, witt_subspace_mem_lem_272 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.val_fld_5832 g r M c 𝒯 hg).fin
  have sp : ∀ γ, MatrixLinearNs1276 γ → ∀ p ∈ absDef_574 g r, D.coreArithmeticDef_62 (arithmeticAction γ.1 p) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p := fun γ hγ p hp => by
    rw [TensorLiouvilleNs16.coreArithmeticDef_62, ← ((matrix_linear_dvd_lem_14 G l hγ (tensor_liouville_prop_lem_220 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (matrix_linear_eq_lem_3084 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l h3) hγ h2.1, ← core_arithmetic_eq_lem_24950 G l hγ (tensor_liouville_eq_lem_816 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l h1) hγ h2.1, ← core_arithmetic_eq_lem_24950 G l hγ (tensor_liouville_eq_lem_816 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨W, a1, witt_subspace_mem_lem_272 a1.1 a2 hp (matrix_linear_eq_lem_3008 e),
    a3, polynomial_rings_le_lem_1128, e' ▸ polynomial_rings_le_lem_1056⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (matrix_linear_eq_lem_3008 e))), fun γ hγ =>
      ⟨(artin_galois_eq_lem_6510 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ?_⟩⟩
  have hi := matrix_linear_eq_lem_3084 l hγ
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_eq_lem_6510 G b hg D hi a1.1
  refine ⟨_, mvpoly_poly_eq_lem_1986 a1, ⟨_, a2, matrix_linear_eq_lem_4446 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    polynomial_rings_le_lem_1128.trans polynomial_rings_eq_lem_4406.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, matrix_linear_eq_lem_4446 G l hγ (artin_galois_subset_lem_16 hV h.1)]
    exact h.1
  · have h := artin_galois_subset_lem_16 a1.1 hT
    have := polynomial_rings_le_lem_1056 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((artin_galois_eq_lem_6510 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (artin_galois_eq_lem_6510 G b hg D hγ (cl p hp)).2.2 polynomial_rings_eq_lem_4406.symm)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_prop_lem_382 {inf_place_fld_8 : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (a : CoreArithmeticNs1604) (go : IsMatrixExistsPred246 inf_place_fld_8)
    (al : IsMvpolyPolyFinrankLePred10 inf_place_fld_8) (am : IsMatrixExistsPred24 inf_place_fld_8) : IsMatrixExistsPred204 inf_place_fld_8 := fun g =>
    PolynomialRingsNs256.mono (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO IsConvexMeasureExistsPred82 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.val_fld_5832 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 hO.1)
  have c1 := artin_galois_eq_lem_3802 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := polynomial_rings_exists_lem_758 l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ prod_eq_lem_2 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, prod_eq_lem_2 Z.β (co M p) i ≠ 0 ∧ prod_eq_lem_2 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((abelian_heights_eventually_lem_10 c1 hc).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β) (hO.2 i).1).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) IsConvexMeasureExistsPred82))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := artin_galois_eq_lem_3802 b hT M
  have matrix_linear_eq_lem_12938 : ComplexAnalyticNs154 fun t => D.θ (T t) := artin_galois_iff_lem_696 c2 D.α
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := polynomial_rings_exists_lem_756 G (θ := D.θ) D.model matrix_linear_eq_lem_12938 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have combinatoricsGraphDef_634 : ComplexAnalyticNs154 fun t => F.linear_recurrence_le_lem D.θ i₀ (T t) := fun i => (matrix_linear_eq_lem_12938 i).fun_div (matrix_linear_eq_lem_12938 i₀) fun t h => (h1 t h).1.2
  have combinatoricsGraphDef_290 : ComplexAnalyticNs154 fun t => F.linear_recurrence_le_lem (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_le_hyp_11112 := (G.f.val_fld_4174 _ _ _ _ _ combinatoricsGraphDef_634 combinatoricsGraphDef_290 complexAnalyticDef_66).2 fun j => mvpoly_poly_exists_lem_68 k combinatoricsGraphDef_634 (f := fun t => F.linear_recurrence_le_lem (co M) (none, c₀) (T t) j)
    (fun _ => combinatoricsGraphDef_290 j) fun t ht => artin_galois_eq_lem_3316 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.val_fld_2866 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have polynomial_rings_le_lem_1056 := a3 (0 + finrankDef_12 𝔩 (T 0)) _ (finrank_prop_of_submodule_lem_4 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => artin_galois_mem_lem_614 l h a1 a2) h_le_hyp_11112
  have polynomial_rings_le_lem_1128 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_le_hyp_11112
  obtain ⟨𝔥, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := polynomial_rings_exists_lem_770 l D.symm a1
  have polynomial_rings_le_lem_1756 := (ha r 𝔲 D).2 _ _ n1 polynomial_rings_not_lem_24
  have polynomial_rings_le_lem_1080 := TensorLiouvilleNs16.finrank_eq_lem_24 l (ha r 𝔲 D) a1.1
  have val_fld_6070 : D.PolynomialRingsNs272 _ := ⟨_, _, n1, polynomial_rings_not_lem_24, rfl⟩
  refine ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.tensor_liouville_le_lem_152 G (((ha r 𝔲 D).1.least τ
    (artin_galois_subset_lem_16 abelianHeightsDef_260.1 hτ)).2 ⟨val_fld_6070, complexAnalyticDef_128 _ ((ha r 𝔲 D).1.sub _ val_fld_6070).1.1 (fun t h => artin_galois_mem_lem_1248 _ (submodule_exists_lem_20 convexMeasureDef_106 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [TensorLiouvilleNs16.matrixLinearDef_510, TensorLiouvilleNs16.polynomial_rings_iff_lem_218] at polynomial_rings_le_lem_1756 polynomial_rings_le_lem_1080 ⊢
  omega

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_prop_lem_1348 {inf_place_fld_8 : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (go : IsMatrixExistsPred246 inf_place_fld_8) (ju : IsMatrixExistsPred204 inf_place_fld_8)
    (idealSubmoduleDef : IsPolynomialRingsMemPred4 inf_place_fld_8) : IsMatrixExistsPred72 inf_place_fld_8 := fun g =>
    PolynomialRingsNs256.mono (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (PolynomialRingsNs256.core_arithmetic_eq_lem_264 (go g) (ju g)) (idealSubmoduleDef g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, idealSubmoduleDef⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.val_fld_2866 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := s1 _ hp
  obtain ⟨witt_subspace_eq_lem_2272, -, -, S, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := s2 Z _ IsConvexMeasureExistsPred82
  obtain ⟨T, hT, e0, r1, -, r2, matrix_linear_le_lem_238⟩ := polynomial_rings_exists_lem_758 l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 ∧ p + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (matrix_linear_eventually_lem_14 hT₁ witt_subspace_eq_lem_3180 witt_subspace_le_lem_560)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact matrix_linear_mem_lem_1500 _ hp)⟩
  rw [e0] at hp witt_subspace_eq_lem_2272 t2 ⊢
  have m := fun T h => ((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, combinatoricsGraphDef_120⟩ : ∃ U : ℂ → ArtinGaloisNs1088 (g + r), ∀ t, U t = T t + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, combinatoricsGraphDef_120 t⟩
  have a3 := matrix_linear_prop_of_matrix_lem_276 hT (fun t h => (r1 t h).2.1) combinatoricsGraphDef_120
  have polynomial_rings_le_lem_1128 := a1 0 z0
  have w := fun T T' h h' => ((l.val_fld_546 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((idealSubmoduleDef r 𝔲 D V hV _ hp).1 _ polynomial_rings_le_lem_1128.1 ((D.sep _ hp _ polynomial_rings_le_lem_1128.1).2 (artin_galois_mem_lem_1248 _ polynomial_rings_le_lem_1128))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (witt_subspace_eq_lem_2272 polynomial_rings_le_lem_1128) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [combinatoricsGraphDef_120]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => finrank_prop_of_submodule_lem_4 G hT.1 a3 (r2 _ h2) (U := submodule_abs_mem_lem_20 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (matrix_linear_le_lem_238 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp polynomial_rings_le_lem_1128, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact matrix_linear_mem_lem_1500 _ (hT.2 t ht)
  rw [((l.val_fld_546 g r _ _ mvpoly_poly_eq_lem_1986).2.2.2.1 _ ((m _ polynomial_rings_le_lem_1128.1).1.matrix_linear_prop_lem_2132 l)).2.2.1]
  exact ⟨artin_galois_mem_lem_614 l h mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, mvpoly_poly_submodule_exists_lem_26 le_sup_right _ (matrix_linear_le_lem_464 l D.symm polynomial_rings_le_lem_1128.1 (artin_galois_mem_of_submodule_lem_22 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [combinatoricsGraphDef_120, add_sub_cancel_left]; rfl⟩))⟩

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix MatrixLinearNs2372
variable {g r M : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem matrix_linear_eq_lem_13184 (inf_place_fld_8 : ℕ) : IsSumProdExistsPred4 inf_place_fld_8 := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => matrix_linear_iff_lem_942.1 (D.hom i i')⟩
  classical
  let p : tensorLiouvilleDef_74 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : tensorLiouvilleDef_74 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : IsDegMemPred 𝔲 p n := matrix_linear_iff_lem_942.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have mvpolyPolyDef_182 : ∀ (β : tensorLiouvilleDef_74 g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, OptimalSubvarieties.co M T j ^ β j) * ∏ j, OptimalSubvarieties.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [TensorLiouvilleNs16.θ, prod_eq_lem_2, fun β : tensorLiouvilleDef_74 g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => OptimalSubvarieties.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have matrixLinearDef_936 : ∏ j, OptimalSubvarieties.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ matrixLinearDef_936]
  refine (congrArg₂ (· / ·) (mvpolyPolyDef_182 p a ha) (mvpolyPolyDef_182 n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end OptimalSubvarieties.MatrixLinearNs1842.K
end
end

