import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticExists
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open PureShimura.MatrixLinearNs1452.MatrixLinearXNs
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrixDef_8 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 4) LinIndepAbsStruct rfl := by
  intro n l H σ R₀ hR sz
  have hT := core_arithmetic_le_lem_3978 hR sz
  obtain ⟨c₀, _, hc₀⟩ := core_arithmetic_exists_lem_1030 σ sz hT.1
  choose op complex_analytic_eq_lem_858 h_le_hyp_14672 using σ.matrix_linear_eq_lem_3368
  have h_step_hyp_48446 : ∀ i, PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) ≠ 0 := fun i h => h_le_hyp_14672 i (by
    have : PureShimura.matrix_linear_mem_lem_2370 H.L ℝ i (op i) = ((PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura.matrix_linear_mem_lem_2370]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ CombinatoricsGraphNs618 R₀ 3, ∀ i : Fin n, (PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.matrix_linear_mem_lem_2370 _ _).absDef_436 hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : CoreArithmeticNs654 H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i)) := fun i _ => by
    have : PureShimura.matrix_linear_mem_lem_2370 H.L O i (op i) = ((PureShimura.matrix_linear_mem_lem_2370 H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura.matrix_linear_mem_lem_2370]
    rw [this]
    exact val_mem_lem_76 hu (h_step_hyp_48446 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => matrix_linear_exists_lem_1238 γ complex_analytic_eq_lem_858 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact matrix_linear_exists_of_ideal_lem_6 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing PowerSeries
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_exists_lem_214 {n l : ℕ} {H : ArtinGaloisNs1828 n l} (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinear R₀) (sz : Sc R₀ H.L) : ∃ c ≤ CombinatoricsGraphNs618 R₀ 3 + CombinatoricsGraphNs618 R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    MatrixLinearNs2206 H k ∧ CoreArithmeticNs654 H k ∧ ∀ Λ, IsIdealExistsPred48 H k Λ :=
  let ⟨c, p, a, b⟩ := core_arithmetic_exists_lem_1098 σ sz (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_5504 hR); let ⟨d, q, _, e⟩ := PureShimuraBounds.MatrixLinearNs1452.matrixDef_8 n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (MatrixLinearNs2.core_arithmetic_le_lem_408 (MatrixLinearNs2.polynomial_rings_le_lem_838 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open PureShimuraBounds.MatrixLinearNs1452 (matrix_linear_exists_lem_214)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrixLinearDef_1370 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 5) CoreArithmeticNs3092 rfl := fun n l H σ R₀ hR sz => by
  have hT := core_arithmetic_le_lem_3978 hR sz
  obtain ⟨c, _, c0, hc⟩ := matrix_linear_exists_lem_214 σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, polynomial_rings_eq_lem_3886⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.core_arithmetic_exists_lem_154 δ (polynomial_rings_eq_lem_3886 Λ), fun y h => matrix_linear_eq_lem_10742 γ.two ▸ γ.linear_recurrence_exists_lem_6 δ (polynomial_rings_eq_lem_3886 Λ) h,
    fun t a t' b h c e => (γ.core_arithmetic_exists_lem_248 δ a b c e).imp fun s f => ⟨γ.core_arithmetic_mem_lem_774 f.1, f.2⟩⟩
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open PureShimuraBounds.MatrixLinearNs1452 (matrix_linear_exists_lem_214)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_eq_lem_90 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 5) IsMatrixLinearExistsPred482 rfl := fun n l H σ R₀ hR sz => by
  have hT := core_arithmetic_le_lem_3978 hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := matrix_linear_exists_lem_214 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := core_arithmetic_exists_lem_1098 σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : IsPolynomialRingsEqPred490 n k, ∃ t, CoreArithmeticNs42 H y t := fun k _ _ u y =>
    let ⟨γ, δ, polynomial_rings_eq_lem_3886⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.core_arithmetic_exists_lem_336 δ (polynomial_rings_eq_lem_3886 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_det_ne_zero_hyp_26 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_det_ne_zero_hyp_26.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((core_arithmetic_eq_lem_13012 _ _ _).trans (ht.matrix_linear_eq_of_mvpoly_poly_lem_8 h_det_ne_zero_hyp_26 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := core_arithmetic_eq_lem_13012 (integralClosure A K).val.toRingHom (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact linear_recurrence_eq_lem_186 j t ▸ e ▸ ht.int _ h_det_ne_zero_hyp_26.toArtinGaloisNs636 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : IsPolynomialRingsEqPred490 n k) s, CoreArithmeticNs42 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_lem_24842 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := linear_recurrence_eq_of_inj_lem (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (mvpoly_poly_eq_lem_1986 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using polynomial_rings_eq_lem_4406 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := CoreArithmeticNs42.val δ (y := β' ∘ X) (by
      have := ht.map e h_det_ne_zero_hyp_26.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have matrix_linear_le_lem_2088 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at matrix_linear_le_lem_2088
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012, t1]), core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012]
    exact (hs.map lam (h2 k u).1.two).matrix_linear_eq_of_mvpoly_poly_lem_8 (γ.map (residue O)) matrix_linear_le_lem_2088
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (matrix_surj_le_lem φ γ.two ((matrix_linear_eq_lem_10742 γ.two).le hg)), by
      rwa [← mulVec_mulVec, matrix_ne_zero_lem_2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.sum_exists_lem_214 (y := y) a
  obtain ⟨s', hs'⟩ := σ.sum_exists_lem_214 (y := y') a'
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := linear_recurrence_exists_lem_108 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.abs_exists_lem_236 (Λ := ⊤) (by simpa using matrix_linear_le_lem_2040)
  obtain ⟨g', -, coreArithmeticDef_2204, -⟩ := γ.matrix_linear_exists_lem_162 g1
  refine ⟨g, γ.core_arithmetic_mem_lem_774 ⟨g1, w, g2, by simpa using matrix_linear_le_lem_2040⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [matrix_linear_eq_lem_7996, (γ.matrix_linear_le_lem_1216 g1).1.matrix_linear_eq_lem_11628 coreArithmeticDef_2204, hs, hs', show g * matrix_linear_le_lem_12 H s = matrix_linear_le_lem_12 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, coreArithmeticDef_2204, mul_one, sub_self]
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (polynomial_rings_le_lem_1078 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open PureShimuraBounds.MatrixLinearNs1452 (matrix_linear_exists_lem_214)
open IsLocalRing
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_prop_of_prime_lem_8 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 5) IsIdealExistsPred12 rfl := fun n l H σ R₀ hR sz => by
  have hT := core_arithmetic_le_lem_3978 hR sz
  obtain ⟨c1, _, c0, h1⟩ := matrix_linear_exists_lem_214 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := core_arithmetic_exists_lem_1098 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok norm_sum_le_lem_4 pr matrix_linear_mem_lem_1776 t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', polynomial_rings_eq_lem_3886⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have matrix_linear_le_lem_2088 : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ norm_sum_le_lem_4.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← val_norm_lt_lem_2] at hn
  obtain ⟨h, a1, _, a2, u, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := γ'.core_arithmetic_exists_lem_154 δ' (polynomial_rings_eq_lem_3886 Λ) (matrix_surj_le_lem _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 a2
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := γ'.core_arithmetic_eq_lem_7052 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, val_iff_lem_8 (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [val_iff_lem_8, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow polynomial_rings_le_lem_1056, ← (γ'.matrix_linear_prop_lem_1686 a1).1.mul_left_inj, ← (SemiconjBy.pow_right polynomial_rings_le_lem_1128 e).eq, ← q, ← matrix_det_exists_lem_12 matrix_linear_le_lem_2088, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (matrix_eq_zero_lem_134 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.matrix_linear_iff_lem_258.1 a3).2 fun j ih => by
    have := matrix_le_lem_144 (core_arithmetic_eq_lem_4456 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.matrix_linear_iff_lem_258.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, polynomial_rings_eq_lem_4406, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [MatrixLinearNs2.artin_galois_eq_lem_1714, diagonal_pow, f, MatrixLinearNs2.matrix_linear_mem_lem_1168] using congrFun₂ mvpoly_poly_eq_lem_1986 b b)
  replace a1 := matrix_exists_lem_8 _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have matrix_linear_ne_zero_lem_38 : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← matrix_linear_le_lem_2088, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, matrix_linear_mem_lem_1776]; simp)))))
  obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474⟩ : ∃ d, d = H.tensorPower (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _), by rw [convex_measure_eq_of_matrix_lem_154, matrix_linear_ne_zero_lem_38], by rw [convex_measure_eq_lem_7308, matrix_linear_mem_lem_1776, core_arithmetic_eq_lem_22838]⟩
  obtain ⟨d', combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, -⟩ := γ.matrix_linear_exists_lem_162 d2
  obtain ⟨k, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := γ.matrix_linear_prop_of_ideal_matrix_lem δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.matrix_linear_le_lem_1216 d2).1 matrix_eq_zero_lem_198
    (fun _ a => matrix_linear_exists_lem_472 (γ.matrix_linear_le_lem_1216 d2).2 a (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)) (mul_mem hg combinatorics_graph_eq_lem_3330) (fun A _ _ J ρ sj r1 _ matrix_linear_le_lem_238 matrix_linear_le_lem_1950 y core_arithmetic_le_lem_1694 p p' p1 p2 => by
      have h_eq_hyp_5758 := γ.map (algebraMap O A)
      have s2 := matrix_surj_le_lem (algebraMap O A) γ.two d2
      have witt_subspace_eq_lem_2272 := congrArg (algebraMap O A).mapMatrix d3
      have witt_subspace_eq_lem_3180 := congrArg (algebraMap O A).mapMatrix core_arithmetic_le_lem_3474
      have witt_subspace_le_lem_560 := matrix_abs_eq_lem_4 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← matrix_det_exists_lem_12 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at witt_subspace_le_lem_560
      rw [complexAnalyticDef_6, ← r1, ← complexAnalyticDef_6] at witt_subspace_eq_lem_2272
      rw [map_pow, map_one] at witt_subspace_eq_lem_3180
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → IsPolynomialRingsEqPred490 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ IsSubmoduleMemPred14 H Λ J ∧ val_iff_lem_8 ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [val_iff_lem_8, S, sum_eq_zero_lem_176]⟩ fun m ih =>
          have a := sum_eq_zero_lem_214 ρ matrix_linear_le_lem_1950 (fun _ a => matrix_linear_exists_lem_472 (h_eq_hyp_5758.matrix_linear_le_lem_1216 s2).2 a (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ)) ih.1
          ⟨add_mem core_arithmetic_le_lem_1694 a, by
            rw [val_iff_lem_8, ih.2, map_mul, map_pow, witt_subspace_eq_lem_2272, map_add, map_one, matrix_sum_eq_lem_132, mul_assoc, ← mul_assoc D, mul_add, (h_eq_hyp_5758.matrix_linear_le_lem_1216 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, core_arithmetic_prop_lem_942 matrix_linear_le_lem_238 core_arithmetic_le_lem_1694 a, mul_assoc, pow_succ']⟩
      have CoreArithmeticNs2740 : S e = 0 := h_eq_hyp_5758.inj (add_eq_left.1 (((S1 e).2.trans (by rw [witt_subspace_eq_lem_3180, mul_one])).symm.trans (witt_subspace_le_lem_560.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ norm_sum_le_lem_4.map (algebraMap O A)).exists_left_inv
      have MatrixLinearNs2454 := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [CoreArithmeticNs2740, show S 0 = 0 from rfl, add_zero, add_zero] at MatrixLinearNs2454
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, MatrixLinearNs2454]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (ideal_matrix_prime_iff_lem_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, polynomial_rings_le_lem_1128, mul_one, complexAnalyticDef_6, ← matrix_linear_le_lem_2088, d1, convex_measure_eq_of_matrix_lem_154, MatrixLinearNs2.matrix_linear_iff_lem_662]
        exact congrArg (MatrixLinearNs2.artin_galois_eq_lem_1714 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, linear_recurrence_eq_lem_486, _, d1 ▸ linear_recurrence_eq_lem_500⟩
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing MvPolynomial PureShimura.E.PolynomialRingsNs2110
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.abelian_heights_eq_lem_20 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 4) IsIdealIffPred6 rfl := fun n l H σ R₀ hR sz => by
  have hT := core_arithmetic_le_lem_3978 hR sz
  obtain ⟨c1, _, c0, h1⟩ := core_arithmetic_exists_lem_1098 σ sz hT.1
  obtain ⟨c2, _, h2⟩ := core_arithmetic_exists_lem_1168 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut matrixLinearDef_486 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have abs_ne_zero_lem_140 : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ CoreArithmeticNs2718 H A Λ ∧ φ.mapMatrix θ ∈ CoreArithmeticNs2718 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨polynomial_rings_iff_lem_564.2 fun a b p q => (congrArg φ (by_contra fun z => p ((matrixLinearDef_486 a b z).2 q))).trans (map_zero φ),
      polynomial_rings_iff_lem_564.2 fun a b p q => (congrArg φ (by_contra fun z => q ((matrixLinearDef_486 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : CoreArithmeticNs1920 n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.prime_eventually_lem (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := matrix_linear_exists_of_mvpoly_poly_lem_46 γ'.matrix_linear_exists_lem_162 (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.submodule_mem_lem_6 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := matrix_exists_lem_8 (residue O) γ.two residue_surjective b
      exact γ'.matrix_linear_mem_lem_2278 (δ.map (residue O)) μ (matrix_eq_lem_2416 (residue O) aut.2) e1 (abs_ne_zero_lem_140 (residue O)).1 (abs_ne_zero_lem_140 (residue O)).2
        (by rw [fr]; exact matrix_surj_le_lem _ γ.two (matrix_surj_le_lem τ γ.two c))) (matrix_surj_le_lem (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := matrix_exists_lem_8 (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.matrix_linear_prop_of_ideal_matrix_lem δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (abs_ne_zero_lem_140 (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ witt_subspace_eq_lem_3180 y core_arithmetic_le_lem_1694 _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (IsSubmoduleMemPred14 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (IsSubmoduleMemPred14 H Λ J).restrictScalars O →+ (IsSubmoduleMemPred14 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, sum_eq_zero_lem_214 ρ witt_subspace_eq_lem_3180 (abs_ne_zero_lem_140 (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_of_ideal_lem_12 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, core_arithmetic_le_lem_1694⟩
      exact ⟨v, v.2, (congrArg Subtype.val core_arithmetic_eq_lem_15176).trans (hf v)⟩) a3 (ideal_matrix_prime_iff_lem_2.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs1088 CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 core_arithmetic_exists_lem_1030 core_arithmetic_exists_lem_1168 combinatorics_graph_exists_lem_414 abs_mem_lem_124)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.witt_subspace_exists_lem_2 : CombinatoricsGraphNs1088 (CombinatoricsGraphNs618 · 3) IsMatrixLinearExistsPred628 rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := core_arithmetic_le_lem_3978 hR sz; omega : 1 ≤ CombinatoricsGraphNs618 _ 3), one_pos, (matrix_linear_eq_lem_4906 n l H σ).choose_spec.2⟩
end PureShimura.MatrixLinearNs1452
