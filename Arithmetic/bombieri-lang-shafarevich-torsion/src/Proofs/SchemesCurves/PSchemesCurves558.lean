import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.SchemesCurves.PCoreArithmetic12
import Proofs.CoreArithmetic.CoreArithmeticNs3236CoreArithmeticLe
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module Additive NumberField
open Arithmetic2.AbelianHeights (AbelianVariety)

theorem schemes_curves_prop_lem_558 (core_arithmetic_eq_lem_20880 : CanonicalHeights.IsSchemesCurvesLePred18) (artin_galois_prop_lem_600 : CanonicalHeights.IsFinrankLePred84) (mod : CanonicalHeights.ArtinGaloisStruct8) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) (core_arithmetic_eq_lem_2512 : CanonicalHeights.IsSchemesCurvesExistsPred46) (artin_galois_mem_lem_526 : CanonicalHeights.IsMvpolyPolyMatrixEventuallyPred) (inv : CanonicalHeights.IsMatrixLinearExistsPred482)
    (iso : CanonicalHeights.CardStruct2) (polynomial_rings_ne_zero_lem_28 : CanonicalHeights.MatrixStruct44) (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) (core_arithmetic_prop_lem_1410 : CanonicalHeights.CoreArithmeticNs1074) (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (norm_le_of_matrix_abs_lem_2 : CanonicalHeights.IsSumExistsPred130) (ind : CanonicalHeights.ComplexAnalyticStruct) (schemes_curves_eq_lem_254 : CanonicalHeights.IsMatrixExistsPred226)
    (artin_galois_exists_lem_806 : CanonicalHeights.IsArtinGaloisExistsPred554) (rat : CanonicalHeights.MvpolyPolyAnalyticStruct4) : CanonicalHeights.IsFinrankAbsNeZeroPred := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := matrix_linear_nonempty_lem_12 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12
  have finrankDef_12 := artin_galois_exists_lem_806 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := norm_le_of_matrix_abs_lem_2 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, combinatoricsGraphDef_290⟩ := (mvpolyPolySuppDef_10 K A m c).2.2 s.y s.emb.mvpolyPolySuppDef_10
  obtain ⟨L', G, eq, artin_galois_eq_lem_252, -⟩ := mod _ T _ s.k _ _ x _ τ finrankDef_12
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := tac_step_34 _ T x L' eq.convexMeasureDef_696
  obtain ⟨Λ, u, H, ϑ, matrix_linear_exists_lem_1514, artin_galois_eq_lem_2998, matrix_linear_exists_lem_198⟩ := core_arithmetic_eq_lem_2512 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 T x τ ρ pt
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := inv _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 T x τ ρ pt
  have convexMeasureDef_642 : s.l ≠ 0 := s.un.iso.ne
  have sp := core_arithmetic_prop_lem_1410 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := CoreArithmeticNs3236.core_arithmetic_le_lem_5490 _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((core_arithmetic_eq_lem_20880 _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, matrix_linear_eq_lem_8260, ad, matrix_linear_le_lem_2338⟩ := SchemesCurvesNs324.core_arithmetic_mem_lem_274 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨SchemesCurvesNs324.core_arithmetic_prop_lem_12 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : MatrixLinearNs2280 (8 * A.dim) (8 * A.dim), (CoreArithmeticNs930 s.W s.W C y ∧ ∀ l ∈ MatrixLinearNs2444 _, y l ∈ MatrixLinearNs2444 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(matrix_linear_eq_lem_662 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : MatrixLinearNs2280 (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights.WittSubspaceNs42 A),
    (CoreArithmeticNs930 s.W s.W C y ∧ ∀ l ∈ MatrixLinearNs2444 _, y l ∈ MatrixLinearNs2444 _) ∧ c.abelianHeightsDef_12 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have linear_recurrence_eq_lem_486 : ∀ P, c.abelianHeightsDef_12 P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | CoreArithmeticNs930 s.W s.W C y' ∧ ∀ l ∈ MatrixLinearNs2444 _, y' l ∈ MatrixLinearNs2444 _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, matrix_linear_ne_zero_lem_38]; exact ⟨matrix_linear_mem_lem_1776, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (matrix_linear_eq_lem_8260 _ ha.1).2]; exact ⟨(matrix_linear_eq_lem_8260 _ ha.1).1, neg_mem ha.2⟩
  have linear_recurrence_eq_lem_500 : ∀ i, ∀ R ∈ CanonicalHeights.module {P | c.abelianHeightsDef_12 P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := matrix_linear_eq_lem_8308 f i hf
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := linear_recurrence_eq_lem_486 P hP y (sp y core_arithmetic_le_lem_1694 y2)
    have IsWittSubspaceLtPred50 : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := h_val_hyp_172
    rw [IsWittSubspaceLtPred50] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    rw [(hF _ (matrix_linear_le_lem_2338 _ (e1 i).1 _).1).2.2.2.2.2 f a hf witt_subspace_eq_lem_336 a2, ← (schemes_curves_eq_lem_254 K A m c s f hf).2.2.1] at core_arithmetic_exists_lem_182
    exact core_arithmetic_exists_lem_182
  have linear_recurrence_eq_lem_844 : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := matrix_linear_le_lem_2338 _ (matrix_linear_le_lem_2338 _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := SchemesCurvesNs324.core_arithmetic_eq_lem_300 (ψ i) n0 convexMeasureDef_642 (s.φ i b)
    have h2 := ((polynomial_rings_ne_zero_lem_28 (CoreArithmeticNs1034 A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (finrankDef_12.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (combinatoricsGraphDef_290 {R | n • R ∈ CanonicalHeights.module {P | c.abelianHeightsDef_12 P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact linear_recurrence_eq_lem_500 i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  have linear_recurrence_eq_lem_372 : ∀ b ∈ S, ArtinGaloisNs2824 s.k (x b) ∧ coeff_sum_mem_lem_80 (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (matrix_linear_eq_lem_662 C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have core_arithmetic_le_of_matrix_zmod_lem : ∀ b, b ∈ core_arithmetic_eq_lem_154 x (AddSubgroup.closure S) := fun b e p hp => finrankDef_12.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (linear_recurrence_eq_lem_844 a) e p hp)
  have core_arithmetic_eq_lem_21820 : ∀ b ∈ AddSubgroup.closure S, ArtinGaloisNs2824 s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (linear_recurrence_eq_lem_372 b hb).1
    | zero => exact artin_galois_eq_lem_252
    | add a b _ _ ha hb => exact (core_arithmetic_eq_lem_20322 s.k eq.prop_fld_1972 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (core_arithmetic_eq_lem_20322 s.k eq.prop_fld_1972 0 a artin_galois_eq_lem_252 ha).2
  have mvpoly_poly_ideal_mem_lem_34 : ∀ z, ∃ b, convex_measure_exists_lem_240 s.W b = z := fun z => s.finrankDef_12.sg.polynomial_rings_prop_lem_1754.elim fun P hP => hP ▸ P.surjective z
  have core_arithmetic_eq_lem_17608 : AbelianHeightsNs16 Λ u (AddSubgroup.closure S) := fun N hN => CoreArithmeticNs3236.artin_galois_exists_of_submodule_lem matrix_linear_exists_lem_1514.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', core_arithmetic_le_lem_1694, y2⟩ := CoreArithmeticNs3236.polynomial_rings_exists_lem_118 (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := mvpoly_poly_ideal_mem_lem_34 (N *ᵥ convex_measure_exists_lem_240 s.W a)
      exact ⟨a', (artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem a').1 (by rw [e]; exact hN _ ((artin_galois_eq_lem_2998.polynomial_rings_ne_zero_of_matrix_abs_lem a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := linear_recurrence_eq_lem_486 P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (core_arithmetic_le_lem_1694 (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.combinatorics_graph_eq_lem_462 (up A P)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_ideal_mem_lem_34 (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := mvpoly_poly_ideal_mem_lem_34 (N *ᵥ convex_measure_exists_lem_240 s.W v)
    refine ⟨convex_measure_exists_lem_240 s.W v, _, core_arithmetic_exists_lem_182, (artin_galois_eq_lem_2998.matrixLinearDef_1292 _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz core_arithmetic_eq_lem_15176), ?_⟩
    have := (artin_galois_eq_lem_2998.matrixLinearDef_1292 _ _).2 ((hF _ witt_subspace_eq_lem_336).1 (N * N₁) (fun a => (core_arithmetic_le_lem_1694 ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', core_arithmetic_eq_lem_15176, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := artin_galois_prop_lem_600 _ T _ s.k _ _ x _ τ finrankDef_12 _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((artin_galois_mem_lem_526 _ _ _ s.e Λ u H ϑ x matrix_linear_exists_lem_1514).1 _ (CoreArithmeticNs3236.abelian_heights_le_lem_112 5 _ le_rfl)) linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem fun σ =>
      iso _ T _ s.k _ _ x _ τ finrankDef_12 s.e _ Λ u H ϑ s.W ρ J _ σ matrix_linear_exists_lem_1514 artin_galois_eq_lem_2998 matrix_linear_exists_lem_198 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 core_arithmetic_eq_lem_21820 core_arithmetic_le_of_matrix_zmod_lem core_arithmetic_eq_lem_17608
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights.P
