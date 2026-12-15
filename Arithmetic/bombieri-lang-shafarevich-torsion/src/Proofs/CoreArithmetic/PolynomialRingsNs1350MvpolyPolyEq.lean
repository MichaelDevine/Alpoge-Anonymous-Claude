import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.PolynomialRings.AbelianHeightsNs112AbsSumExists
import Proofs.PolynomialRings.PolynomialRingsNs1350MatrixLinearEq
set_option autoImplicit false

namespace CanonicalHeights.P.PolynomialRingsNs1350
theorem mvpoly_poly_eq_lem_20 : IsMatrixLinearEqPred320 fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : CoreArithmeticNs1034 A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.combinatorics_graph_eq_lem_462 a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : Ground} {A : Arithmetic2.AbelianHeights.AbelianVariety K} {S : Set (WittSubspaceNs42 A)} {P : WittSubspaceNs42 A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (WittSubspaceNs42 A)), IsSumExistsPred2 R O) : CoreArithmeticNs18 S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem abelian_heights_eq_lem_3072 (hk : IsMatrixLinearExistsPred430) (tac_step_34 : IsAbsEventuallyPred4) (mod : ArtinGaloisStruct8) (matrix_linear_eq_zero_of_mvpoly_poly_lem_66 : IsAbelianHeightsEqPred454) (can : IsAbelianHeightsEqPred958) (galois_mem_lem_4 : CoreArithmeticNs4000) (fin : IsMvpolyPolyMatrixEventuallyPred) (var : IsSchemesCurvesExistsPred78) (schemes_curves_prop_lem_558 : IsFinrankAbsNeZeroPred) :
    IsPolynomialRingsPropPred60 fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, ArtinGaloisNs2824 k (x (m • a))) →
      (∀ p q, PolynomialRingsNs2168 (fun m : ℤ => x (m • a)) (p * q) → PolynomialRingsNs2168 (fun m : ℤ => x (m • a)) p ∨ PolynomialRingsNs2168 (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * coeff_sum_mem_lem_80 (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 matrix_linear_eventually_lem_124 ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (tac_step_34 ι T x L eq.convexMeasureDef_696).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, witt_subspace_eq_lem_2272⟩ := core_arithmetic_prop_lem_12 (fun e R h => (AbelianHeightsNs112.prod_eq_of_mvpoly_poly_lem_44 Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (galois_mem_lem_4 ι T D k R β x ξ τ M) matrix_linear_eventually_lem_124 ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.convexMeasureDef_696.ne a, fun a b => eq.convexMeasureDef_696.add a b⟩ eq.prop_fld_1972
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 witt_subspace_eq_lem_2272
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using matrix_linear_eventually_lem_124 1)
  obtain ⟨s⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_66 k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (mvpoly_poly_eq_lem_20 k A _ c s o _)).trans (map_zero θ))))
  have e : c.abelianHeightsDef_12 P = coeff_sum_mem_lem_80 (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (finrank_lt_lem_86 hk σ (v1 _ s.emb.mvpolyPolySuppDef_10 _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold coeff_sum_mem_lem_80
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := s.emb.mvpolyPolyDef_720
    have o := Set.encard_le_encard_of_injOn (f := fun b : CoreArithmeticNs1034 A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (schemes_curves_prop_lem_558 k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end CanonicalHeights.P.PolynomialRingsNs1350

open CanonicalHeights.P.PolynomialRingsNs1350 in
theorem CanonicalHeights.P.core_arithmetic_prop_lem_2824 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) (mod : CanonicalHeights.ArtinGaloisStruct8) (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (matrix_linear_eq_zero_of_mvpoly_poly_lem_66 : CanonicalHeights.IsAbelianHeightsEqPred454) (norm_le_of_matrix_abs_lem_2 : CanonicalHeights.IsSumExistsPred130)
    (ind : CanonicalHeights.ComplexAnalyticStruct) (artin_galois_exists_lem_806 : CanonicalHeights.IsArtinGaloisExistsPred554) (can : CanonicalHeights.IsAbelianHeightsEqPred958) (rat : CanonicalHeights.MvpolyPolyAnalyticStruct4) (galois_mem_lem_4 : CanonicalHeights.CoreArithmeticNs4000) (core_arithmetic_eq_lem_2512 : CanonicalHeights.IsSchemesCurvesExistsPred46) (fin : CanonicalHeights.IsMvpolyPolyMatrixEventuallyPred) (var : CanonicalHeights.IsSchemesCurvesExistsPred78) (schemes_curves_prop_lem_558 : CanonicalHeights.IsFinrankAbsNeZeroPred)
    (tor : CanonicalHeights.IsFinrankNcardAbsLePred8) (schemes_curves_eq_lem_1354 : CanonicalHeights.IsFinrankExistsPred6) (core_arithmetic_eq_lem_20880 : CanonicalHeights.IsSchemesCurvesLePred18) : CanonicalHeights.IsFinrankNcardAbsLePred2 := by
  intro cg K _ A m c
  obtain ⟨s⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_66 K A m c
  have inj := (mvpolyPolySuppDef_10 K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((mvpoly_poly_eq_lem_20 K A m c s z _).trans (mvpoly_poly_eq_lem_20 K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := matrix_linear_nonempty_lem_12 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12
  obtain ⟨ψ, h1, -, h3, -⟩ := norm_le_of_matrix_abs_lem_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, linear_recurrence_eq_lem_836, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := artin_galois_exists_lem_806 K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, matrix_linear_exists_lem_1514, -⟩ := core_arithmetic_eq_lem_2512 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 T x τ ρ p
  obtain ⟨artin_galois_mem_lem_526, two⟩ := fin _ _ T _ Λ u H ϑ x matrix_linear_exists_lem_1514
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (core_arithmetic_eq_lem_20880 A.dim).1 (Nat.pos_of_ne_zero z)
  have n := polynomial_rings_le_lem_8 d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) mvpoly_poly_eq_lem_1986 (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (CanonicalHeights.up A P)) (fun P hP => ?_) ((linear_recurrence_eq_lem_836 h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (artin_galois_mem_lem_526 _ (polynomial_rings_le_lem_1056 _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun mvpoly_poly_eq_lem_1152 => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := schemes_curves_eq_lem_1354 cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := abelian_heights_eq_lem_3072 hk tac_step_34 mod matrix_linear_eq_zero_of_mvpoly_poly_lem_66 can galois_mem_lem_4 fin var schemes_curves_prop_lem_558 _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => mvpoly_poly_eq_lem_1152 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.abelianHeightsDef_12 (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.abelianHeightsDef_12 P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact polynomial_rings_not_lem_24 d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) polynomial_rings_eq_lem_4406 hn o w hP (q.1 P)
