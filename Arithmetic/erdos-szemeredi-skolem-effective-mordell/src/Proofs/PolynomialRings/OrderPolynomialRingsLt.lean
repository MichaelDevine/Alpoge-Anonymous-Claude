module
public import Proofs.ArtinGalois.OrderElementsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem polynomial_rings_lt_lem_68 {ι : Type} (w : ι → K) {x : K} (hx : x ∈ matrixLinearDef_1596 w) :
    ∃ M : ℕ, 0 < M ∧ (M : K) * x ∈ Subring.closure (Set.range w) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : K) * algebraMap ℚ K q = (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def]
      field_simp
    rw [h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, h_step_hyp_480⟩ := hx
    obtain ⟨M', hM', h_step_hyp_61512⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) h_step_hyp_480) (mul_mem (natCast_mem _ _) h_step_hyp_61512)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, h_step_hyp_480⟩ := hx
    obtain ⟨M', hM', h_step_hyp_61512⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem h_step_hyp_480 h_step_hyp_61512

theorem polynomial_rings_le_lem_376 {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ mvpolyPolyIdealDef_44 N w) : x ∈ matrixLinearDef_1596 w := by
  have h : mvpolyPolyIdealDef_44 N w ≤ (matrixLinearDef_1596 w).toSubring := by
    rw [mvpolyPolyIdealDef_44, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (matrixLinearDef_1596 w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem sum_mem_of_mvpoly_poly_lem_58 (hK : IsMvpolyPolySumExistsPred2 G) (E : ArtinGaloisNs758) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.ConvexMeasureNs1988 g w) (core_arithmetic_eq_lem_15176 : E.ConvexMeasureNs1988 g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, Bounded2 (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ matrixLinearDef_1596 w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ matrixLinearDef_1596 w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, h_exists_hyp_20, core_arithmetic_eq_lem_7230⟩ := hK E g ι κ μ w v hw core_arithmetic_eq_lem_15176 hκ
  refine ⟨b, hb, h_exists_hyp_20, fun a ha hs => ?_⟩
  choose M prop_fld_1538 hM using fun j => polynomial_rings_lt_lem_68 w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => prop_fld_1538 j
  have val_fld_4070 : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ mvpolyPolyIdealDef_44 ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h_sum_le_hyp_102 : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (prop_fld_1538 j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr val_fld_4070
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have polynomial_rings_eq_lem_1442 : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_7230 _ val_fld_4070 (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => polynomial_rings_le_lem_376 w _ (c i).2, hc⟩

end Arithmetic2.ArtinGaloisNs1256.Order
