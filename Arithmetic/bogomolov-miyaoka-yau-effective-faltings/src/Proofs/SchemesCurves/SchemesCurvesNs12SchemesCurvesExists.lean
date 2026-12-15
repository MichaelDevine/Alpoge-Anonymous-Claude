import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearFinite
import Proofs.ArtinGalois.SchemesCurvesNs8FinrankCardEq
import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36
import Proofs.SchemesCurves.SmoothCurveAmple
import Proofs.WittSubspace.SchemesCurvesNs12CoreArithmeticEq

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem schemes_curves_exists_lem_156 {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : regularOff j) : ∃ f, j f = a.1 := by
  have : regularOff j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem schemes_curves_eq_zero_of_val_lem_2 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : AbelianHeightsStateNs.CoreArithmeticStruct36) {C : SmoothCurve F}
include hG

theorem closed_eq_lem_26 {y : C.X} {f : C.field} (hf : f ≠ 0) (h : VanishesAt y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.val_fld_5968 F C
  obtain ⟨h1, h2, -⟩ := hG.polynomial_rings_le_lem_78 F C y _ (he y).1
  exact h2.2 fun ht => hf (schemes_curves_eq_zero_of_val_lem_2 _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem schemes_curves_iff_lem_130 {y : C.X} {f : C.field} {c : F} (h : VanishesAt y (f - algebraMap F _ c)) :
    VanishesAt y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.val_fld_5968 F C
  obtain ⟨h1, -⟩ := hG.polynomial_rings_le_lem_78 F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (schemes_curves_eq_zero_of_val_lem_2 _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem matrix_linear_eq_lem_138 {x : C.CoreArithmeticNs62} {j} (hj : IsArtinGaloisIffPred116 x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').IsIdealIffPred j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (regularOff j ⧸ J) ∧ 0 < finrank F (regularOff j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, matrix_eq_zero_lem_168, h0, hr, hd⟩ := hG.core_arithmetic_eq_lem_8334 F (Pair.mk C x {z} h h') j hj
  have := CoreArithmeticNs2162.SchemesCurvesNs8.combinatorics_graph_eq_lem_3814 hG.cells F _ _ J hA h0
  have coeff_ne_zero_of_val_lem : J ≠ ⊤ := fun ht => by
    have h1 := (matrix_eq_zero_lem_168 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((schemes_curves_iff_lem_130 hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 coeff_ne_zero_of_val_lem
  have hp : 0 < finrank F (regularOff j ⧸ J) := finrank_pos
  exact ⟨J, matrix_eq_zero_lem_168, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem polynomial_rings_mem_of_mvpoly_poly_lem_68 {P : Pair F} {j I} (hj : IsArtinGaloisIffPred116 P.x j) (hI : P.IsIdealIffPred j I) {z : P.C.X}
    (hz : z ≠ P.x.polynomial_rings_prop_lem_22) (h : ∀ f (a : regularOff j), j f = a.1 → a ∈ I → VanishesAt z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.core_arithmetic_eq_lem_8334 F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j a
  have hc : IsClosed {z} := closed_eq_lem_26 hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, matrix_eq_zero_lem_168, -, -, hd'⟩ := hG.core_arithmetic_eq_lem_8334 F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j a
    rw [matrix_eq_zero_lem_168 f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun core_arithmetic_eq_lem_15176 => (hI f a hf).2 fun y hy => core_arithmetic_eq_lem_15176 y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := matrix_linear_eq_lem_138 hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.degree_2 = P.C.hom.residueDegree z + P.degree_2 := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} {x' : C'.CoreArithmeticNs62}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (regularOff j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : IsArtinGaloisIffPred116 x' j'
  ring : regularOff j' = extend_2 (regularOff j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  polynomial_rings_le_lem_78 : ∀ y f, VanishesAt y (i f) ↔ VanishesAt (p y) f
  fibre : ∀ y, p y = P.x.polynomial_rings_prop_lem_22 ↔ y = x'.polynomial_rings_prop_lem_22

theorem Lift.schemes_curves_eq_lem_34 {i j'} (L : Lift p x' j i j') {f} {a : regularOff j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, inj_eq_lem_236, h]

section
variable [NumberField F] [NumberField E] (hG : AbelianHeightsStateNs.CoreArithmeticStruct36)
include hG

omit [NumberField E] in
theorem Lift.mvpoly_poly_weighted_homog_iff_lem {i j'} (L : Lift p x' j i j') (hj : IsArtinGaloisIffPred116 P.x j) (hI : P.IsIdealIffPred j I) {w : C'.X}
    (hw : w ≠ x'.polynomial_rings_prop_lem_22) : p w ∈ P.Δ ↔ ∀ f (a : regularOff j), j f = a.1 → a ∈ I → VanishesAt w (i f) :=
  ⟨fun h f a hf ha => (L.polynomial_rings_le_lem_78 w f).2 ((hI f a hf).1 ha _ h),
    fun h => polynomial_rings_mem_of_mvpoly_poly_lem_68 hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.polynomial_rings_le_lem_78 w f).1 (h f a hf ha)⟩

variable (hE : IsSchemesCurvesIffPred42)
include hE

theorem convex_measure_prop_lem_20 (hp : IsSchemesCurvesEqPred p) (hx : p x'.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22) (hj : IsArtinGaloisIffPred116 P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, h_step_hyp_22842, schemes_curves_le_lem_436, h_step_hyp_56160⟩ := hG.val_fld_248 F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (h_step_hyp_22842 a).symm
  obtain ⟨-, e, he⟩ := hG.val_fld_5968 E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance schemes_curves_le_lem_436 j hj.1
  have h4 : ∀ y, p y = P.x.polynomial_rings_prop_lem_22 → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (h_step_hyp_56160 y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (h_step_hyp_56160 y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (witt_subspace_eq_lem_2570 _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.polynomial_rings_prop_lem_22).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem inj_exists_lem_10 {n : ℕ} (σ : P.MatrixLinearNs30 E n) (hj : IsArtinGaloisIffPred116 P.x j) (hI : P.IsIdealIffPred j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → regularOff j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, CombinatoricsGraphAnalyticNs j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := convex_measure_prop_lem_20 hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).polynomial_rings_prop_lem_22 ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have core_arithmetic_eq_lem_15176 : ∀ k, CombinatoricsGraphAnalyticNs j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), core_arithmetic_eq_lem_15176,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j a
  exact (schemes_curves_iff_lem_130 hG (core_arithmetic_eq_lem_15176 k _ _ (L.schemes_curves_eq_lem_34 hf))).1 ((L.polynomial_rings_le_lem_78 _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem schemes_curves_eq_lem_1112 (hG : AbelianHeightsStateNs.CoreArithmeticStruct36) (hE : IsSchemesCurvesIffPred42) : SchemesCurvesStruct204 := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.val_fld_3682 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.core_arithmetic_eq_lem_8334 F P j hj
  have hfin := CoreArithmeticNs2162.SchemesCurvesNs8.combinatorics_graph_eq_lem_3814 hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, h_eq_hyp_6376, -, -, h_step_hyp_51394, hk₀, -⟩ := CoreArithmeticNs2162.SchemesCurvesNs8.artin_galois_eq_lem_5394 F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := WittSubspaceWeightsNs4.CoreArithmeticNs1800.artin_galois_prop_lem_2378 F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (regularOff j ⧸ I)) → regularOff j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (witt_subspace_eq_of_inj_lem M).comp h_step_hyp_51394, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := schemes_curves_exists_lem_156 j a₀
  have core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, core_arithmetic_eq_lem_15176, hz⟩ := inj_exists_lem_10 hG hE σ hj hI
    refine le_antisymm (by simpa using card_le_of_matrix_lem_2 (I := I) ((inj_surj_le_lem L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = ideal_prime_eq_zero_lem L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := submodule_surj_eq_lem hA.2.1 L.ring (ψ k)
      have matrix_eq_zero_lem_168 : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← matrix_linear_eq_lem_3668, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.core_arithmetic_eq_lem_3958 E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => core_arithmetic_eq_zero_lem_46 (by
        have h1 := matrix_eq_zero_lem_168 a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.schemes_curves_eq_lem_34 hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.mvpoly_poly_weighted_homog_iff_lem hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.schemes_curves_eq_lem_34 hg)).1 (matrix_eq_zero_lem_168 a ha) w hw)
        exact (schemes_curves_iff_lem_130 hG (core_arithmetic_eq_lem_15176 l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.core_arithmetic_eq_lem_21906 F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22 := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := convex_measure_prop_lem_20 hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => submodule_surj_eq_lem hA.2.1 L.ring (ψ k)
  have core_arithmetic_eq_lem_15176 : ∀ k, CombinatoricsGraphAnalyticNs j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.polynomial_rings_prop_lem_22 ≠ (e₀ P.x).polynomial_rings_prop_lem_22 := fun k h =>
    (e.symm (χ k)).2 ((hG.val_fld_1562 M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).polynomial_rings_prop_lem_22 := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.mvpoly_poly_weighted_homog_iff_lem hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using closed_eq_lem_26 hG ((map_ne_zero i).2 core_arithmetic_eq_zero_lem_46) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).polynomial_rings_prop_lem_22 ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, matrix_eq_zero_lem_168, -, h_step_hyp_31638, h_ne_zero_hyp_1870, h_step_hyp_17242, -⟩ := matrix_linear_eq_lem_138 hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := CoreArithmeticNs2162.SchemesCurvesNs8.artin_galois_eq_lem_5394 M _ J h_step_hyp_31638 h_ne_zero_hyp_1870
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := witt_subspace_exists_of_finrank_inj_lem (I := I) ((witt_subspace_eq_of_inj_lem N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := ideal_prime_eq_zero_lem L.ring (θ ⟨0, h_step_hyp_17242⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := schemes_curves_exists_lem_156 j a
        exact hθ _ _ ((matrix_eq_zero_lem_168 _ _ (L.schemes_curves_eq_lem_34 hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, h_step_hyp_17242⟩ = (Algebra.ofId M N).comp (χ k) := inj_surj_le_lem L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (polynomial_rings_mem_of_mvpoly_poly_lem_68 hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above matrix_eq_zero_lem_168 (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, h_step_hyp_17242⟩ b hb
    rw [h3] at h4
    exact (schemes_curves_iff_lem_130 hG (core_arithmetic_eq_lem_15176 k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.mvpoly_poly_weighted_homog_iff_lem hG hj hI (hy k)).2 fun f a hf ha => (schemes_curves_iff_lem_130 hG (core_arithmetic_eq_lem_15176 k _ _ (L.schemes_curves_eq_lem_34 hf))).2 ?_
    rw [← matrix_linear_eq_lem_3668, hχ, hk k a ha]

theorem schemes_curves_eq_lem_1710 : CoreArithmeticNs3074 → AbelianHeightsStateNs.CoreArithmeticStruct36 → AbelianHeightsStateNs.WittSubspaceNs1034 → SchemesCurvesStruct204 := fun s hG _ =>
  schemes_curves_eq_lem_1112 hG (s.val_fld_5066 hG.toPolynomialRingsStruct232 (s.val_fld_608 hG.toPolynomialRingsStruct232))

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
