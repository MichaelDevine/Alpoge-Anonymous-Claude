import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

namespace aux_sym_5167.AuxNs5459.AuxNs6708

open aux_sym_5167.AuxNs5459

theorem le_of_complex_lem_32 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem sum_eq_of_complex_lem_19 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    aux_sym_71 l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * aux_sym_14 B p.2) := by
  simp only [aux_sym_71, Fintype.sum_prod_type]

theorem norm_sum_eq_of_complex_lem_8 {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    aux_sym_1914 y * aux_sym_1914 (aux_sym_14 B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * aux_sym_14 B p.2‖ ^ 2 := by
  simp only [aux_sym_1914, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_sum_le_of_complex_lem_32 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖aux_sym_71 l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (aux_sym_1914 y * aux_sym_1914 (aux_sym_14 B)) := by
  rw [sum_eq_of_complex_lem_19, norm_sum_eq_of_complex_lem_8]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * aux_sym_14 B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * aux_sym_14 B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem lin_indep_complex_lem_13 (hG : sum_aux_7) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : AuxStruct22 (M + 1)}
    {aux_sym_6674 : Fin (n + 1) → AuxStruct22 (M + 1)}
    (h : aux_sym_71 c y aux_sym_6674 ≠ 0) : LinearIndependent ℂ aux_sym_6674 := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 aux_sym_6674
  by_contra hind
  have hg : aux_decl_156 aux_sym_6674 ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : aux_sym_1914 (aux_sym_14 aux_sym_6674) = 0 := by
    refine le_antisymm ?_ (le_of_complex_lem_32 _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, aux_sym_14 aux_sym_6674 α = 0 := by
    intro α
    unfold aux_sym_1914 at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [aux_sym_71, hz])

theorem complex_norm_le_lem_102 (hG : sum_aux_7) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : AuxStruct22 (M + 1)) (aux_sym_6674 : Fin (n + 1) → AuxStruct22 (M + 1)) (v : AuxStruct22 (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, aux_sym_71 (c i) y aux_sym_6674 = v i * z) →
      (∀ a α, ‖y a * aux_sym_14 aux_sym_6674 α‖ ^ 2 ≤ B a α * aux_sym_1914 fun i => v i * z) →
      aux_sym_1914 y * aux_decl_156 aux_sym_6674 ≤ B' * (‖aux_sym_71 (c 0) y aux_sym_6674‖ ^ 2 * aux_sym_1914 v) ∧
        ‖aux_sym_71 (c 0) y aux_sym_6674‖ ^ 2 * aux_sym_1914 v ≤ B' * (aux_sym_1914 y * aux_decl_156 aux_sym_6674) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y aux_sym_6674 v z aux_sym_10642 hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 aux_sym_6674
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : aux_sym_71 (c 0) y aux_sym_6674 = z := by rw [hc 0, aux_sym_10642, one_mul]
  have h_step_27208 : aux_sym_1914 (fun i => v i * z) = ‖z‖ ^ 2 * aux_sym_1914 v := by
    simp only [aux_sym_1914, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : aux_sym_1914 y * aux_sym_1914 (aux_sym_14 aux_sym_6674) = ((n + 1).factorial : ℝ) * (aux_sym_1914 y * aux_decl_156 aux_sym_6674) := by
    rw [← hfac]; ring
  have hy := le_of_complex_lem_32 y
  have h_step_8739 : 0 ≤ aux_decl_156 aux_sym_6674 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [le_of_complex_lem_32 (aux_sym_14 aux_sym_6674)]
  have hX : 0 ≤ ‖z‖ ^ 2 * aux_sym_1914 v := mul_nonneg (by positivity) (le_of_complex_lem_32 v)
  rw [hz]
  constructor
  · have h1 : aux_sym_1914 y * aux_sym_1914 (aux_sym_14 aux_sym_6674) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * aux_sym_1914 v) := by
      rw [norm_sum_eq_of_complex_lem_8, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [h_step_27208]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc aux_sym_1914 y * aux_decl_156 aux_sym_6674 ≤ ((n + 1).factorial : ℝ) * (aux_sym_1914 y * aux_decl_156 aux_sym_6674) :=
          le_mul_of_one_le_left (mul_nonneg hy h_step_8739) hK
      _ = aux_sym_1914 y * aux_sym_1914 (aux_sym_14 aux_sym_6674) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : aux_sym_1914 (fun i => v i * z) = ∑ i, ‖aux_sym_71 (c i) y aux_sym_6674‖ ^ 2 := by simp only [aux_sym_1914, hc]
    have h2 : ‖z‖ ^ 2 * aux_sym_1914 v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (aux_sym_1914 y * aux_sym_1914 (aux_sym_14 aux_sym_6674)) := by
      rw [← h_step_27208, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_sum_le_of_complex_lem_32 (c i) y aux_sym_6674
    calc ‖z‖ ^ 2 * aux_sym_1914 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (aux_sym_1914 y * aux_decl_156 aux_sym_6674) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy h_step_8739)

end aux_sym_5167.AuxNs5459.AuxNs6708
