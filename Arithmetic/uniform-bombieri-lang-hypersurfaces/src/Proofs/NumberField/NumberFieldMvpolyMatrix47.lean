module
public import Proofs.NumberField.NumberFieldPlaceMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417

open AuxNs2565 NumberField Height MvPolynomial Module

namespace NumberFieldMvpolyNs31

variable {ι B F : Type} [Fintype B] [Field F]

def prodDef_30 (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem aux_eq_lem_4606 (c : B → F) (k m : B → ℕ) : prodDef_30 c (k + m) = prodDef_30 c k * prodDef_30 c m := by
  simp [prodDef_30, pow_add, Finset.prod_mul_distrib]

theorem aux_eq_lem_3621 (c : B → F) : prodDef_30 c 0 = 1 := by
  simp [prodDef_30]

theorem aux_eq_lem_12586 (c : B → F) (n : ℕ) (k : B → ℕ) : prodDef_30 c (n • k) = prodDef_30 c k ^ n := by
  simp only [prodDef_30, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem sum_prod_eq_of_finset_lem_9 {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    prodDef_30 c (∑ i ∈ s, f i) = ∏ i ∈ s, prodDef_30 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_3621]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, aux_eq_lem_4606, ih]

theorem aux_eq_lem_10461 [DecidableEq B] (c : B → F) (b : B) : prodDef_30 c (Pi.single b 1) = c b := by
  rw [prodDef_30, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem finsupp_prod_eq_lem_2 [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    prodDef_30 c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_prod_eq_of_finset_lem_9]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [aux_eq_lem_12586, aux_eq_lem_10461]

theorem aeval_eq_of_mvpoly_lem_13 [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = prodDef_30 c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), finsupp_prod_eq_lem_2]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem mvpoly_lem_265 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem le_of_mvpoly_lem_123 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem mvpoly_aeval_eq_lem_39 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = prodDef_30 c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [aeval_eq_of_mvpoly_lem_13 (mvpoly_lem_265 hp l), ← mul_assoc, ← aux_eq_lem_10461 c (β l), ← aux_eq_lem_4606,
    add_tsub_cancel_of_le (le_of_mvpoly_lem_123 hp h0)]

theorem aux_ne_zero_lem_1187 {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : prodDef_30 c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end NumberFieldMvpolyNs31

open NumberFieldMvpolyNs31

theorem aux_lem_12409 {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : aux_sym_270 β e H) : aux_sym_270 β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem aux_lem_12292 {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : aux_sym_270 β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

theorem aux_lem_26300 : AuxNs4754 := by
  intro S ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_mul, add_zero]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.auxDef_12805 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, aux_lem_12292 _ (le_max_right e 1) s, by simp [hs]⟩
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
    refine Or.inl ⟨H, h_step_8519, aux_lem_12409 (le_max_left e 1) hHs, ?_⟩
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

end aux_sym_5167.V.AuxNs417
