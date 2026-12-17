module

public import Proofs.Galois.GaloisNumberFieldAlgHomEq7
public import Proofs.Finset.LogFinsetCard36
public import Proofs.Measure.MeasureIntegrableIntegralEq50

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure AuxNs6532 (F : Type) where
  aux_sym_2312 : ℕ → ℕ
  aux_sym_7990 : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (aux_sym_2312 n) → ℤ → ℕ
  g' : ∀ n, Fin (aux_sym_7990 n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (aux_sym_2312 n) × Fin (Q n) → F
  fld_1905 : ∀ n, Function.Injective (y n)

def aux_decl_442 (h_step_9047 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((h_step_9047 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def AuxNs6532.ρ (D : AuxNs6532 F) (n : ℕ) (u : F) : Option (Fin (D.aux_sym_2312 n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev auxDef_5289 (D : AuxNs6532 F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)))

abbrev auxDef_7959 (D : AuxNs6532 F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k)))

def auxDef_4218 (D : AuxNs6532 F) (e : ι → F) (num : ι → ℕ) : auxDef_5289 D num → auxDef_7959 D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def algHomDef_137 (D : AuxNs6532 F) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (h_step_9047 : ℕ) :
    auxDef_5289 D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = aux_sym_5829 k then aux_decl_442 h_step_9047 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => aux_decl_442 h_step_9047 (D.g' (num k) t (decide (τ = aux_sym_5829 k)))

def auxDef_1281 (D : AuxNs6532 F) (h_step_9047 : ℕ) (n : ℕ) (t : Fin (D.aux_sym_2312 n)) (j : ℕ) : ℝ :=
  (aux_decl_442 h_step_9047 (D.g n t) j : ℝ)

theorem of_alg_hom_lem_183 (D : AuxNs6532 F) (e : ι → F) (he : Function.Injective e) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (h_step_9047 : ℕ) (η : ℝ) (a b : F) :
    algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inl (a, b)) =
      sumDef_107 e (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start) (a, b) := by
  classical
  funext τ u
  simp only [algHomFinsetSumDef_9, sumDef_107, auxDef_5417, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold AuxNs6532.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.fld_1905 (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have h_step_26231 : auxDef_4218 D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [auxDef_4218, hp₀]
      rw [if_pos h_step_26231, hρ]
      by_cases hτ : τ = aux_sym_5829 k
      · subst hτ
        simp [algHomDef_137, optionDef_108]
        try rfl
      · have hτ' : ¬aux_sym_5829 k = τ := fun h => hτ h.symm
        simp [algHomDef_137, hτ, hτ', aux_sym_7892]
    · rintro ⟨a', r, x⟩ _ aux_sym_8036
      split_ifs with hb
      · exfalso
        apply aux_sym_8036
        rcases x with t | t
        · simp only [auxDef_4218, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.fld_1905 _ hy
          subst this
          rfl
        · simp [auxDef_4218] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold AuxNs6532.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [optionDef_108, aux_sym_7892]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [auxDef_4218, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [auxDef_4218] at hb
      · rfl

open Classical in
theorem eq_of_alg_hom_lem_70 (D : AuxNs6532 F) (e : ι → F) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (h_step_9047 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.aux_sym_7990 (num k))) :
    algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr ⟨k, a, r, t⟩) =
      fun τ u => aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 (D.g' (num k) t (decide (τ = aux_sym_5829 k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [algHomFinsetSumDef_9]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : auxDef_5289 D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn aux_sym_8036
    exfalso
    apply aux_sym_8036
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [auxDef_4218] at hn'
    · simp only [auxDef_4218, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem card_sum_lem_21 (D : AuxNs6532 F) (num : ι → ℕ) :
    Fintype.card (auxDef_5289 D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.aux_sym_2312 (num k) + D.aux_sym_7990 (num k))) := by
  simp [auxDef_5289, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem card_sum_lem_4 (D : AuxNs6532 F) (num : ι → ℕ) :
    Fintype.card (auxDef_7959 D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.aux_sym_7990 (num k)) := by
  simp [auxDef_7959, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem finset_card_le_lem_80 (D : AuxNs6532 F) (e : ι → F) (num : ι → ℕ) (b : auxDef_7959 D num) :
    (Finset.univ.filter fun n : auxDef_5289 D num => auxDef_4218 D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : auxDef_5289 D num, auxDef_4218 D e num n = auxDef_4218 D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [auxDef_4218, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.fld_1905 _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [auxDef_4218] at hb
          · simp [auxDef_4218] at hb
          · simp only [auxDef_4218, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem ne_of_alg_hom_lem_6 (D : AuxNs6532 F) (e : ι → F) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (h_step_9047 : ℕ)
    (n n' : auxDef_5289 D num) (aux_sym_8036 : n ≠ n') (hb : auxDef_4218 D e num n = auxDef_4218 D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j ≠ 0) (h2 : ∃ j, algHomDef_137 L D num aux_sym_5829 h_step_9047 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ aux_sym_5829 n.1 = τ ∧ aux_sym_5829 n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.aux_sym_2312 (num k))),
      (∃ j, algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → aux_sym_5829 k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra aux_sym_8036
    have : τ ≠ aux_sym_5829 k := fun h => aux_sym_8036 h.symm
    simp [algHomDef_137, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply aux_sym_8036
    simp only [auxDef_4218, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.fld_1905 _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [auxDef_4218] at hb
  · simp [auxDef_4218] at hb
  · simp only [auxDef_4218, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl aux_sym_8036

end aux_sym_10207.AuxNs404
