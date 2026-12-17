module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem subring_lt_lem {ι : Type} (w : ι → K) {x : K} (hx : x ∈ subalgebraDef_35 w) :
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
    obtain ⟨M, hM, h_step_388⟩ := hx
    obtain ⟨M', hM', h_step_54427⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) h_step_388) (mul_mem (natCast_mem _ _) h_step_54427)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, h_step_388⟩ := hx
    obtain ⟨M', hM', h_step_54427⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem h_step_388 h_step_54427

theorem aux_lem_6392 {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ subringDef_8 N w) : x ∈ subalgebraDef_35 w := by
  have h : subringDef_8 N w ≤ (subalgebraDef_35 w).toSubring := by
    rw [subringDef_8, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (subalgebraDef_35 w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem mvpoly_aeval_eq_zero_of_card_lem (hK : auxDef_277 G) (E : AuxNs1828) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.AuxStruct302 g w) (aux_sym_6589 : E.AuxStruct302 g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, aux_sym_388 (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ subalgebraDef_35 w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ subalgebraDef_35 w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, h_step_2799, aux_sym_3246⟩ := hK E g ι κ μ w v hw aux_sym_6589 hκ
  refine ⟨b, hb, h_step_2799, fun a ha hs => ?_⟩
  choose M aux_sym_7333 hM using fun j => subring_lt_lem w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => aux_sym_7333 j
  have aux_sym_6804 : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ subringDef_8 ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h_step_38990 : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (aux_sym_7333 j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr aux_sym_6804
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have aux_sym_2439 : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := aux_sym_3246 _ aux_sym_6804 (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => aux_lem_6392 w _ (c i).2, hc⟩

end aux_sym_5167.AuxNs2876.Order
