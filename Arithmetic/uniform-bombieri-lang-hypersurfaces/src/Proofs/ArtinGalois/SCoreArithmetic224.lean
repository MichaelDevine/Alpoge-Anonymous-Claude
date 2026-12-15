import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.PolynomialRings.ArtinGaloisNs1562PolynomialRingsEq
import Proofs.PolynomialRings.SPolynomialRingsLin
import Proofs.MatrixLinear.SIff8
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1172.S
open MvPolynomial Set
theorem coreArithmeticDef_224 {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := UniformBounds.ArtinGaloisNs1562.matrix_linear_le_of_mvpoly_poly_lem_30 r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (core_arithmetic_exists_lem_182 R y)).resolve_left fun v => (v.map (aeval r)).ne_zero witt_subspace_eq_lem_336).dvd.trans (core_arithmetic_exists_lem_182 P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem polynomial_rings_eq_lem_48 (ncard_exists_lem_4 : UniformPoints2.S.IsMvpolyPolyNcardExistsPred2) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.S.TM := by
  intro va mp core_arithmetic_eq_lem_17954 k L _ _ _ _ _ N δ X ξ matrix_linear_eq_lem_2250 id top
  refine ⟨core_arithmetic_eq_lem_17954 va k L N δ X ξ matrix_linear_eq_lem_2250 id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := UniformBounds.PolynomialRingsNs176.artin_galois_prop_of_abs_lem top
  have := mp k L W fg gt
  obtain ⟨d, cont_eq_lem_108, w, tb, absDef_436, h⟩ := matrix_linear_eq_lem_6916 va k L N δ X ξ matrix_linear_eq_lem_2250 id top W gt ⟨j₀⟩
  obtain ⟨c, mvpoly_poly_eq_lem_1066⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := val_iff_lem_8 cont_eq_lem_108 mvpoly_poly_eq_lem_1066
  refine le_trans ?_ (Nat.cast_le.2 polynomial_rings_not_lem_24)
  rw [mvpoly_poly_eq_lem_1066] at h
  clear polynomial_rings_not_lem_24 mvpoly_poly_eq_lem_1066
  choose a b a1 mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 e using h
  have coreArithmeticDef_1900 : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have sum_le_lem_288 : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have polynomial_rings_eq_lem_3548 : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := polynomial_rings_eq_lem_4616 k L N δ X ξ matrix_linear_eq_lem_2250 id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (mvpoly_poly_eq_lem_1986 j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (polynomial_rings_eq_lem_3548 j₀) fun q => sum_le_lem_288 (.of_comp j₀ q)
  have matrix_linear_le_lem_238 : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (coreArithmeticDef_1900 j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have abelianHeightsDef_526 : R ≠ 0 := fun q => sum_le_lem_288 (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (matrix_linear_le_lem_238 P).1 z))
  have IsMvpolyPolyCoeffEventuallyPred : Prime R := (Ideal.span_singleton_prime abelianHeightsDef_526).1 (r1 ▸ (RingHom.ker_isPrime _ : (ArtinGaloisNs3042.polyIdealPrimeDef k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, prod_eq_lem_2 ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (mvpoly_poly_le_of_submodule_lem β none) ≠ 0 ∧ ∀ o, ev p (mvpoly_poly_le_of_submodule_lem β (some o)) / ev p (mvpoly_poly_le_of_submodule_lem β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (mvpoly_poly_eq_lem_1986 j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [sum_eq_lem_2344]
      exact hu.trans_ne (matrix_linear_eq_lem_4104 j)
    · rw [sum_eq_lem_2344, sum_eq_lem_2344, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (mvpoly_poly_le_of_submodule_lem β) (tot_deg_sum_le_lem_12 β)
  obtain ⟨T, t1, t2⟩ := tac_step_34 k fun _ : Unit => H
  obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := ncard_exists_lem_4 k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at matrix_linear_mem_lem_1776
  choose Z m1 log_sum_prod_exists_lem using fun j => mem_sUnion.1 (matrix_linear_ne_zero_lem_38.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (coreArithmeticDef_1900 j R).2 ((matrix_linear_le_lem_238 R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans matrix_linear_mem_lem_1776
  obtain ⟨κ, _, z, MatrixLinearSizeNs⟩ := PolynomialRingsStruct192 fg (polynomial_rings_eq_lem_3548 j)
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k L fg _ _ MatrixLinearSizeNs).1
  obtain ⟨g, hg⟩ := mvpoly_poly_eq_lem β (w := w) (matrix_linear_mem_lem_616 _ (m1 j)) (fun x m n i => artin_galois_eq_lem_6632 w absDef_436 _
    (coreArithmeticDef_224 (r := fun o => ev x (mvpoly_poly_le_of_submodule_lem β (some o)) / ev x (mvpoly_poly_le_of_submodule_lem β none)) matrix_linear_le_lem_238 IsMvpolyPolyCoeffEventuallyPred i ((h2 _ n).1 ((t2 x).2 (matrix_linear_ne_zero_lem_38.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (log_sum_prod_exists_lem j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (polynomial_rings_iff_lem_218.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (absDef_436.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (log_sum_prod_exists_lem j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (log_sum_prod_exists_lem j')))]
end UniformPoints2.ArtinGaloisNs1172.S
