import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.ArtinGaloisNs3108MvpolyPolyLe
import Proofs.ArtinGalois.ArtinGaloisNs914Gen

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs976
open MvPolynomial IntermediateField DynamicalSetting Set
open UniformBounds.GeneralPosition (CutOutInWeight points_2)
open UniformBounds.ArtinGaloisNs3108 (IsMvpolyPolyIdealIffPred26 ideal_prime_iff_of_mvpoly_poly_lem prime_eq_lem_70 artin_galois_le_lem_734 artin_galois_subset_lem_18 tensor_liouville_le_lem_94 mvpoly_poly_le_of_ncard_lem)
variable {k : Type} [Field k] {N : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_476 {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : CoreArithmeticNs172 δ k K) : CoreArithmeticNs172 δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem IsWittSubspaceLtPred2 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (core_arithmetic_eq_lem_23628 : CoreArithmeticNs172 δ' k W) : Dominates δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, core_arithmetic_eq_lem_23628⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : Dominates δ X) : Dominates δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := c
  exact IsWittSubspaceLtPred2 h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (core_arithmetic_eq_of_matrix_lem_476 h core_arithmetic_eq_lem_23628)

theorem propIndicator {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ CutOutInWeight e Z ∧ (D e Z → CoreArithmeticNs198 (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (IsMvpolyPolyIdealIffPred26 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ CutOutInWeight e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.elim⟩
    obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z IsConvexMeasureExistsPred82).1).not_ge ?_).elim
    simpa using artin_galois_le_lem_734 (h3 Z IsConvexMeasureExistsPred82).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ points_2 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ CutOutInWeight e Y ∧ ¬ D e Y := fun Z IsConvexMeasureExistsPred82 => by
      obtain ⟨iZ, e, e1, e2, matrixLinearDef_836, t⟩ := matrix_linear_mem_lem_616 Z IsConvexMeasureExistsPred82
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := t q
        obtain ⟨𝒴, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixLinearDef_836
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := prime_eq_lem_70 iZ
            have := prime_eq_lem_70 iY
            have lt : IsMvpolyPolyIdealIffPred26 Z < IsMvpolyPolyIdealIffPred26 Y := ⟨fun A hA => ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => ideal_prime_iff_of_mvpoly_poly_lem.1 hA y (artin_galois_subset_lem_18 iY hy).1,
              fun le => p2 (ideal_prime_iff_of_mvpoly_poly_lem.1 (le (ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => (artin_galois_subset_lem_18 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, core_arithmetic_le_lem_1694, fun y hy => y2 ⟨⟨hy.1, core_arithmetic_ne_zero_lem_70 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, matrix_linear_eq_zero_lem_1192, abelianHeightsDef_244, coreArithmeticDef_1150⟩ := h_val_hyp_172 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, matrix_linear_eq_zero_lem_1192, abelianHeightsDef_244, coreArithmeticDef_1150⟩
        obtain ⟨T, -, hT⟩ := abelianHeightsDef_244
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨artin_galois_subset_lem_18 iZ (artin_galois_subset_lem_18 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, matrixLinearDef_836, q⟩
    choose! f f1 f2 linear_recurrence_eq_lem_228 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (mvpoly_poly_le_of_ncard_lem (finite_of_encard_le_coe matrix_linear_mem_lem_1776) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' matrix_linear_mem_lem_1776 le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, IsConvexMeasureExistsPred82, abelianHeightsDef_482⟩ := matrix_linear_ne_zero_lem_38.ge hx.1
      obtain ⟨Y, hY, coreArithmeticDef_2510⟩ := f2 Z IsConvexMeasureExistsPred82 ⟨abelianHeightsDef_482, hx.2⟩
      exact ⟨Y, mem_biUnion IsConvexMeasureExistsPred82 hY, coreArithmeticDef_2510⟩
    · obtain ⟨Z, IsConvexMeasureExistsPred82, hY⟩ := mem_iUnion₂.1 hY
      exact linear_recurrence_eq_lem_228 Z IsConvexMeasureExistsPred82 Y hY

theorem computable_eq_lem_826 {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem sum_eq_lem_2390 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (cmp : UniformPoints2.IsMatrixLinearEqPred1446) (threeSiteGhzOrWittVar : Uniform2) {μ : ℕ → ℕ} (val_fld_852 : Computable μ) : Uniformly fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ CutOutInWeight e Z ∧ ¬ Dominates (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := threeSiteGhzOrWittVar
  have c1 : Computable fun δ => δ + c δ := ((coreArithmeticDef_926 id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((coreArithmeticDef_926 _ fun δ => μ (δ + c δ)).2 c1 (val_fld_852.comp c1)).1
  have matrix_linear_eq_lem_12938 : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((coreArithmeticDef_926 _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, matrix_linear_eq_lem_12938, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((coreArithmeticDef_926 (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (computable_eq_lem_826 cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128 => ?_⟩
  obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := propIndicator (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => Dominates (μ e) Z) (K := (K : Set k)) (fun δ d Y abelianHeightsDef_244 => by
    obtain ⟨𝒴, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hc δ k N (l.trans d) Y abelianHeightsDef_244
    refine ⟨𝒴, core_arithmetic_le_lem_1694.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(h_val_hyp_172 Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      tensor_liouville_le_lem_94 (by omega) (h_val_hyp_172 Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (tensor_liouville_le_lem_94 (by omega) (h_val_hyp_172 Z m).2) (matrix_linear_prop_of_mvpoly_poly_lem_2 (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X mvpoly_poly_coeff_le_lem_128 fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun Z m => ⟨(matrix_linear_mem_lem_616 Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := (matrix_linear_mem_lem_616 Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), matrix_linear_eq_lem_9940⟩

theorem polynomial_rings_iff_lem_290 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : UniformPoints2.IsPolynomialRingsExistsPred364 := by
  intro cmp threeSiteGhzOrWittVar
  refine ⟨fun μ val_fld_852 => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := sum_eq_lem_2390 coreArithmeticDef_926 cmp threeSiteGhzOrWittVar val_fld_852
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128 => ?_⟩
    obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := h k σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128
    exact ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun Z m => ⟨(matrix_linear_mem_lem_616 Z m).1, (matrix_linear_mem_lem_616 Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := sum_eq_lem_2390 coreArithmeticDef_926 cmp threeSiteGhzOrWittVar Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128 hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128
  refine (UniformBounds.ArtinGaloisNs914.card_le_of_mvpoly_poly_lem_20 𝒵 _ hu fun Z IsConvexMeasureExistsPred82 => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z IsConvexMeasureExistsPred82
  obtain ⟨L, _, _, ξ, hξ⟩ := UniformBounds.ArtinGaloisNs914.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (IsWittSubspaceLtPred2 (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (core_arithmetic_eq_of_matrix_lem_476 e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (artin_galois_subset_lem_18 iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end UniformPoints2.MatrixLinearNs976
