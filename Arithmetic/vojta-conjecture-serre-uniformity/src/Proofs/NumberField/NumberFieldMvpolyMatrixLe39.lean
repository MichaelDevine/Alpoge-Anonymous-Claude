module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldMvpolyMatrix47

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417 aux_sym_5167.V.AuxNs417.NumberFieldMvpolyNs31

namespace AuxNs1745

theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem aux_lem_5506 (S : System) [IsEmpty S.σ] {ε : ℝ} (hε : 0 < ε) (e : ℕ) {C : ℕ → ℝ}
    (hC : ∀ d, 0 ≤ C d) : S.AuxNs203 ε e C := by
  intro F _ _ x v _
  right
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _))
    (mul_nonneg (hC _) (log_le_lem_338 F))

end AuxNs1745

open AuxNs1745

theorem aux_lem_28038 : AuxNs1745 := by
  intro S ε e C hε he hC hN
  by_cases hσ : IsEmpty S.σ
  · exact aux_lem_5506 S hε e hC
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.auxDef_12805 lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro F _ _ x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, aux_lem_12292 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_step_12036
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have aux_sym_2511 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_30 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (mvpoly_aeval_eq_lem_39 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_step_2684 : S.AuxNs327 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_eq_of_mvpoly_lem_13 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => prodDef_30 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, aux_sym_2511]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => aux_ne_zero_lem_1187 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_step_12338 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * prodDef_30 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [aux_sym_2511]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_step_12338 l, ← Finset.mul_sum, h4, mul_zero]
  have h_step_51424 : S.auxDef_3065 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_12036]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ h_step_2684 h_step_51424 with hE | hle
  ·
    obtain ⟨H, h_step_8519, hHs, h_step_21811⟩ := hE
    refine Or.inl ⟨H, h_step_8519, hHs, ?_⟩
    obtain ⟨aux_sym_1369, h_step_6777⟩ := hHs.1
    have hs := aeval_eq_of_mvpoly_lem_13 (β := S.β ∘ Sum.inl) h_step_6777 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_30 c aux_sym_1369 * aeval (x ∘ Sum.inl) H := hs
    rw [h_step_21811] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (aux_ne_zero_lem_1187 hc _)
  · right
    have hP : S.aux_decl_650 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.aux_decl_650 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.aux_decl_650]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, numberFieldDef_113 S.β (fun l => c (S.β l) * x l) b = numberFieldDef_113 S.β x b := fun b => by
      simp only [numberFieldDef_113]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
