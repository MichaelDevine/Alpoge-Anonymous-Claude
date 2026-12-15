import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.MatrixLinear.UMatrixLinearNonempty

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix Module Complex PureShimura.L PureShimura.Top.U
open PureShimura.Lie (MatrixLinearNs946 CombinatoricsGraphNs366 CoreArithmeticNs40 matrixMatrixDef_34 IsMatrixLinearExistsPred280 IsFinrankClosedConvexExistsPred IsMatrixExistsPred228 matrix_linear_le_of_matrix_lem_2)
open PureShimura.Top (CoreArithmeticNs2402 SchemesCurvesNs922 CoreArithmeticNs228 PolynomialRingsNs232)
variable {F G : Sc} {R r : ℕ} {D : PolynomialRingsNs280} {E E' : CoreArithmeticNs2402} {A : MatrixLinearNs942 r}

theorem matrix_linear_exists_of_finrank_lem_4 (mv : Lie.PolynomialRingsStruct36) {n} {L : MatrixMatrixSumStruct n} {J} (P : MatrixLinearNs946 L J E A ⊤) (j : J ∈ matrix_linear_nonempty_lem_12 L) (val_le_lem_230 : CombinatoricsGraphNs366 E') (cm : CombinatoricsGraphNs366 E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.Full) (h : ∀ σ σ' : LinearRecurrenceNs94, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : MatrixLinearNs946 L J' E A ⊤), ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := galois_mem_lem_4 (fun L c => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := val_le_lem_230.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((val_le_lem_230.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := matrix_linear_lt_lem_128 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := matrix_linear_lt_lem_128 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [MatrixLinearNs1132.conj P σ _ fun _ _ => rfl]; exact core_arithmetic_eq_lem_12706 w)
    exact ⟨σ'.trans starRingAut, by rw [MatrixLinearNs1132.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem matrix_linear_eq_lem_10386 (s : ArtinGaloisNs818 D R) {J} (x : J ∈ matrix_linear_nonempty_lem_12 D.L) (v : LinearRecurrenceNs128 R J) : ArtinGaloisNs818 ⟨_, D.L, J, x⟩ R := artin_galois_iff_lem_370.2 ⟨(artin_galois_iff_lem_370.1 s).1, v⟩
theorem matrix_linear_ne_zero_lem_88 (s : W.IsPolynomialRingsNeZeroPred D) : Lie.ConvexMeasureNs18 D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (tensor_liouville_eq_lem_910 : IsMatrixExistsPred228) {n} {L : MatrixMatrixSumStruct n} {J} (P : MatrixLinearNs946 L J E A ⊤) (y : ∀ σ, Lie.IsAbsLePred64 A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (sum_le_lem_288 : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (tensor_liouville_eq_lem_910 r A (Set.range P.μ) P.matrix_linear_le_lem_378.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left sum_le_lem_288 with h | h | h
  · exact (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(matrix_linear_eq_of_matrix_lem_116 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : PolynomialRingsNs712 F)
include g
theorem matrix_linear_prop_of_finrank_matrix_lem (hc : IsFinrankClosedConvexExistsPred) (m0 : Lie.PolynomialRingsStruct36) (ext : IsMatrixExistsPred210 F) (mv : PolynomialRingsStruct36 F) (P : MatrixLinearNs946 D.L D.y₀ E' A ⊤) (s : ArtinGaloisNs818 D R) (p : IsMultiplicativeSpectrumPoint R P) (f : PolynomialRingsNs90 R E)
    (val_le_lem_230 : CombinatoricsGraphNs366 E') (cm : CombinatoricsGraphNs366 E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : PolynomialRingsNs280) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), CoreArithmeticNs40 D'.L D.L φ ∧ SchemesCurvesNs922 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      PolynomialRingsNs232 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ArtinGaloisNs818 D' (F (F R)) ∧ MatrixLinearNs1734 (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : MatrixLinearNs946 D'.L D'.y₀ E A ⊤, P'.Full ∧ IsMultiplicativeSpectrumPoint (F (F R)) P' ∧ ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s val_le_lem_230 p E cm le f
  obtain ⟨J₀, P₀, y⟩ := matrix_linear_exists_of_finrank_lem_4 m0 Q D₁.mem val_le_lem_230 cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((MatrixLinearNs1132.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (MatrixLinearNs1132.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, matrix_linear_le_lem_1238⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (MatrixLinearNs1132.conj P₀)
  rw [e, ← v2] at y
  rw [core_arithmetic_eq_lem_3774] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, matrix_linear_prop_of_inj_lem_40 hc (matrix_linear_eq_of_matrix_lem_318 a) (inj_prop_of_matrix_lem_2 a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨matrix_sum_eq_lem_46 (matrix_linear_eq_of_matrix_lem_318 a), c.trans (Submodule.span_mono ?_)⟩,
    matrix_linear_eq_lem_10386 (artin_galois_eq_lem_10188 (witt_subspace_le_of_fin_place_ideal_lem_2 g _) s1) _ matrix_linear_le_lem_1238, (s2.map (Int.castRingHom ℚ)).mono (witt_subspace_le_of_fin_place_ideal_lem_2 g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem matrix_linear_exists_of_matrix_lem (card_prod_le_lem_40 : IsMatrixLinearExistsPred164 F) {m : ℕ} {B H : Fin m → PolynomialRingsNs280} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : ContainsSpecialLinear R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0)
    (a : ∀ j, SchemesCurvesNs922 (B j) (H j) (α j) 0) (s : ∀ j, ArtinGaloisNs818 (H j) R ∧ (B j).n ≤ R ∧ MatrixLinearNs1734 R (α j) ∧ MatrixLinearNs1734 R (ρ j)) : ∃ D' ι π γ, CoreArithmeticNs3580 D' H ι π ∧
      ArtinGaloisNs818 D' (F^[3] R) ∧ (∀ j, MatrixLinearNs1734 (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ SchemesCurvesNs922 D D' γ 0 ∧ MatrixLinearNs1734 (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := card_prod_le_lem_40 R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.core_arithmetic_exists_of_log_surj_lem h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, artin_galois_eq_lem_10188 (up g R 1 3) s1, fun j => ⟨CoreArithmeticNs3798.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine matrix_card_sum_le_lem g (artin_galois_le_lem_900 g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact coeff_exists_lem_14 g (abs_lt_lem_418 g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (s2 j).1
    (coeff_exists_lem_14 g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem matrix_linear_prop_lem_1024 (h : ArtinGaloisNs3068 F G) (hc : IsFinrankClosedConvexExistsPred) (tensor_liouville_eq_lem_910 : IsMatrixExistsPred228) (m0 : Lie.PolynomialRingsStruct36) (pj : ArtinGaloisNs2522 F) (IsCoreArithmeticExistsPred526 : IsValExistsPred30 F) (core_arithmetic_eq_lem_13896 : IsMatrixLinearExistsPred480 F) (mv : PolynomialRingsStruct36 F) (ext : IsMatrixExistsPred210 F) (mvpoly_poly_ideal_mem_lem_34 : IsMatrixExistsPred102 F)
    (dec : IsMatrixSumExistsPred8 F) (card_prod_le_lem_40 : IsMatrixLinearExistsPred164 F) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134 F) : IsArtinGaloisExistsPred26 G := fun D R s => by
  classical
  have g := h.1
  have b := artin_galois_le_lem_900 g s.1
  obtain ⟨m, artin_galois_le_lem_818, H, π, ι₀, a, -, k⟩ := dec D R s
  replace artin_galois_le_lem_818 := fun j => (artin_galois_le_lem_818.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : PolynomialRingsNs280) (α : _) (E : _) (r : ℕ) (A : MatrixLinearNs942 r) (Q : MatrixLinearNs946 B.L B.y₀ E A ⊤), SchemesCurvesNs922 (H j) B α 0 ∧ CombinatoricsGraphNs366 E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ ArtinGaloisNs818 B (F^[4] R) ∧ MatrixLinearNs1734 (F^[4] R) α ∧ IsMultiplicativeSpectrumPoint (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := core_arithmetic_eq_lem_13896 _ _ (a j).1 (matrix_linear_ne_zero_lem_88 (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have ConvexMeasureNs1902 : J ≠ 0 := fun z => (a j).2.1.1 (matrix_linear_eq_zero_lem_128 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := matrix_linear_exists_lem_1004 P x' ConvexMeasureNs1902
    have e : submoduleMatrixMatrixDef_2 1 *ᵥ J = J := by simp [submoduleMatrixMatrixDef_2]
    have l : SchemesCurvesNs922 (H j) ⟨_, _, J, x'⟩ 1 0 := matrix_linear_prop_of_inj_lem_40 hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := matrix_linear_eq_lem_10386 (artin_galois_eq_lem_10188 (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, matrix_linear_eq_lem_12938, r', combinatoricsGraphDef_634, P', -, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := mvpoly_poly_ideal_mem_lem_34 ⟨_, _, J, x'⟩ E r A P _ s1 cm p ConvexMeasureNs1902 c
      exact ⟨B, α, E, r', _, P', by simpa using matrix_linear_eq_lem_12502 l c1, cm, ⟨CartanMatrix.A_isSymm r', combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩, artin_galois_eq_lem_10188 (up g R 3 4) matrix_linear_eq_lem_12938, CoreArithmeticNs3798.mono (up g R 3 4) c2,
        polynomial_rings_prop_lem_1164.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym tensor_liouville_eq_lem_910 P y z c).1, (sym tensor_liouville_eq_lem_910 P y z c).2, σ, z⟩, artin_galois_eq_lem_10188 (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 (b 4), PolynomialRingsNs274.polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l val_le_lem_230 t s1 s2 witt_subspace_eq_lem_2272 using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := matrix_linear_exists_of_matrix_lem g card_prod_le_lem_40 (b 4) (artin_galois_le_lem_818 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, CoreArithmeticNs3798.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨val_le_lem_230 j, (witt_subspace_eq_lem_2272 j).1.mono (up g R 4 7)⟩
  choose H' φ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 P' polynomial_rings_eq_lem_2634 _ core_arithmetic_eq_lem_8902 using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    matrix_linear_prop_of_finrank_matrix_lem g hc m0 ext mv (Q j) (artin_galois_eq_lem_10188 (up g R 4 8) (s1 j)) ((witt_subspace_eq_lem_2272 j).mono (up g R 4 8)) f (val_le_lem_230 j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((artin_galois_le_lem_140 g (b 4) ((pj _ _ _ _ _ _ _ _ (artin_galois_iff_lem_370.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (val_le_lem_230 j) (witt_subspace_eq_lem_2272 j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_exists_of_matrix_lem g card_prod_le_lem_40 (b 10) (artin_galois_le_lem_818 10) (fun j => (d.matrix_linear_le_lem_2338 j).hom (d.sumDef_200 j)) (fun x h y _ => by
    rw [matrix_sum_eq_lem_142 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) witt_subspace_eq_lem_336 fun j =>
    ⟨matrix_linear_ne_zero_lem_334 j, (s1 j).2.1.1.trans (up g R 4 10), core_arithmetic_exists_lem_1208 j, CoreArithmeticNs3798.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, matrix_linear_le_lem_2088⟩ := t j
    obtain ⟨σ', matrix_linear_lt_lem_352⟩ := (core_arithmetic_eq_lem_8902 j σ).2 _ matrix_linear_eq_lem_718
    exact ⟨IsFinrankMatrixExistsPred6 (P' j) cm ⟨polynomial_rings_eq_lem_2634 j, t1, t2, σ', by rwa [matrix_linear_lt_lem_352]⟩, fun _ σ ν w => (core_arithmetic_eq_lem_8902 j σ).2 ν (matrix_linear_eq_lem_6266 (core_arithmetic_eq_lem_8902 j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using matrix_linear_eq_lem_12502 d3 matrix_linear_eq_lem_12938, ArtinGaloisNs1640.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 14) ⟨(submodule_eq_of_matrix_lem_16 combinatoricsGraphDef_634).mono (up g R 13 14), c.sum_eq_lem_32 (matrix_sum_eq_lem_46 matrix_linear_eq_lem_12938.lie) core_arithmetic_exists_lem_182 ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨artin_galois_eq_lem_10188 (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).matrix_linear_le_lem_378.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((IsCoreArithmeticExistsPred526 D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 polynomial_rings_not_lem_24 f f1 f2 => sp ν n1 polynomial_rings_not_lem_24 f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 14) (coeff_exists_lem_14 g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) combinatoricsGraphDef_634 (CoreArithmeticNs3798.mono (up g R 7 13) core_arithmetic_le_lem_3474)),
    fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 ((polynomial_rings_eq_lem_4406 s.1).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.matrix_linear_le_lem_2338 j).coreArithmeticDef_34]⟩
  · rw [add_zero, matrix_eq_lem_2850, ← mulVec_mulVec, LinearMap.range_eq_map, submodule_mem_lem_98]
    exact ⟨_, matrix_linear_mem_lem_2534, rfl⟩

theorem matrix_linear_prop_lem_2528 (h : ArtinGaloisNs3068 F G) (l1 : MatrixLinearNs2372.coefficientNorm) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (hc : IsFinrankClosedConvexExistsPred) (c0 : Lie.IsPolynomialRingsExistsPred364) (tensor_liouville_eq_lem_910 : IsMatrixExistsPred228) (m0 : Lie.PolynomialRingsStruct36) (pj : ArtinGaloisNs2522 F) (core_arithmetic_eq_lem_13896 : IsMatrixLinearExistsPred480 F)
    (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364 F) (mv : PolynomialRingsStruct36 F) (ext : IsMatrixExistsPred210 F) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134 F) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224 F) : IsMatrixLinearExistsPred12 G := by
  have g := h.1
  refine ⟨fun D R d s core_arithmetic_le_lem_4224 => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, val_le_lem_230, P, y, p, v⟩ := core_arithmetic_eq_lem_13896 D R d (matrix_linear_ne_zero_lem_88 s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have coreArithmeticDef_1180 : D.X = matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J := connectedComponentIn_eq x <;>
    have d1 := matrix_linear_eq_lem_10386 (artin_galois_eq_lem_10188 (witt_subspace_le_of_fin_place_ideal_lem_2 g R) d) x' v
  swap
  · obtain ⟨k, linear_recurrence_eq_lem_486, m, m1, c', c1, c2, matrix_linear_eq_lem_12938⟩ := polynomial_rings_iff_lem_290 ⟨_, _, J, x'⟩ E' r A P _ d1 val_le_lem_230 p ((c0 _ _ _ x' _ _ _ P val_le_lem_230).2 ⟨_, _, matrix_linear_nonempty_lem_10 l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (coreArithmeticDef_1180.le (mem_connectedComponentIn D.mem))
    have l := h.mvpoly_poly_tot_deg_ne_zero_lem R 2
    exact ⟨k, linear_recurrence_eq_lem_486.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, artinGaloisDef_132 := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => CoreArithmeticNs3798.mono l (c1 i), fun i => CoreArithmeticNs3798.mono l (c2 i), matrix_linear_eq_lem_12938.mono l⟩
  have b := artin_galois_le_lem_900 g d.1
  obtain ⟨ConvexMeasureNs1902, sum_le_lem_288⟩ := not_or.1 fun h => core_arithmetic_le_lem_4224 (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P val_le_lem_230).1 h
    ⟨g, m, matrix_linear_nonempty_lem_10 l1 on c (coreArithmeticDef_1180.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := matrix_linear_exists_lem_1004 P x' ConvexMeasureNs1902
  have t := sym tensor_liouville_eq_lem_910 P y z sum_le_lem_288
  obtain ⟨q, ql, E, p1, p2, cm, artinGaloisDef_1418, sp, e⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨val_le_lem_230, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := val_le_lem_230.1
  have linear_recurrence_eq_lem_96 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', matrixLinearDef_580, witt_subspace_eq_lem_2272, w⟩ := matrix_linear_prop_of_finrank_matrix_lem g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (artin_galois_eq_lem_10188 (up g R 1 2) d1) (p.mono (up g R 1 2)) artinGaloisDef_1418 val_le_lem_230 cm le
    (le_trans (Nat.mul_le_mul_right _ (artin_galois_le_lem_140 g d.1 ((pj D _ _ _ _ _ _ P (artin_galois_iff_lem_370.1 d1).1 x val_le_lem_230 p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ matrix_linear_eq_lem_718
  have i := inj_prop_of_matrix_lem_2 a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := mvpoly_poly_le_of_submodule_lem D' _ ⟨fun h => z (funext fun i => by
      have := P'.matrix_linear_eq_lem_5466 σ' i
      rw [show mvpoly_poly_eq_lem_10 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P' σ' i)), (matrix_linear_eq_lem_8692 P' D'.mem).2⟩
    (matrix_linear_ne_of_finrank_lem P' D'.mem cm matrixLinearDef_580 (((polynomial_rings_eq_lem_4406 (b 1)).trans (Nat.le_mul_of_pos_right _ linear_recurrence_eq_lem_96)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, matrixLinearDef_580, t.1, t.2, witt_subspace_eq_lem_2272⟩
  refine ⟨D', _, (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (abs_le_lem_750 (det_eq_lem_136 g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (artin_galois_eq_lem_1396 g (artin_galois_iff_lem_370.1 s1).1))))) (h.mvpoly_poly_tot_deg_ne_zero_lem R 8),
    ArtinGaloisNs1640.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 4) ⟨submodule_eq_of_matrix_lem_16 s2, f, E, ⟨s1, witt_subspace_eq_lem_2272.1, IsFinrankMatrixExistsPred6 P' cm ⟨matrixLinearDef_580, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (matrix_linear_eq_lem_6266 (w σ).1 v),
      fun _ => witt_subspace_eq_lem_2272⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 polynomial_rings_not_lem_24 g g1 g2 => sp ν n1 polynomial_rings_not_lem_24 g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (coreArithmeticDef_1180.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end PureShimuraBounds.MatrixLinearNs1292
