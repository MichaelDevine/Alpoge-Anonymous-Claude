import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_le_lem_10600 (d : ℕ → ℝ) (s C : ℝ) (h : ∀ j, 2 * d (j + 1) ≤ d j + d (j + 2)) (hb : ∀ j, d j ≤ j * s + C) :
    d 1 - d 0 ≤ s := by
  have h1 : ∀ j, d 1 - d 0 ≤ d (j + 1) - d j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => linarith [h j]
  have h2 : ∀ j : ℕ, d 0 + j * (d 1 - d 0) ≤ d j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [h1 j]
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - d 0) / (d 1 - d 0 - s))
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [h2 j, hb j]

theorem aux_lem_29739 : auxDef_4372 := by
  intro aux_sym_9179 h_step_7293 h_step_50447 h_step_18801 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l D a hl hm hP hH
  have := hx.closed
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨_, p, hp⟩ := hT.aux_sym_6678
  have hF := aux_sym_9179 L Ω K t x ht hx B hB
  set A := aux_decl_224 K ({1, u} : Finset F) with hA
  have eA : aux_sym_7037 L Ω A := of_finset_lem_227 (finset_lem_56 u)
  have aux_sym_2443 : listSumDef_10 K [u] = A := by simp [listSumDef_10, hA]
  rw [aux_sym_2443] at hH
  let E : ℕ → AuxNs190 K := fun j => D + (j : ℚ) • A
  have aux_sym_10280 : ∀ j, E (j + 1) = E j + A := fun j => by simp only [E]; push_cast; module
  have hpos : ∀ j i, AuxNs11 L t y B (N i + E j) := fun j i => by
    have e : N i + E j = N i + D + (j : ℚ) • A := (add_assoc _ _ _).symm
    refine ⟨e ▸ (hP i).1.add ((of_finset_lem_265 (finset_lem_56 u)).aux_lem_143 j), (hP i).2.trans ?_⟩
    have := hF.2.2.2.2 _ (aux_lem_22417 (q := j) (by positivity) eA)
    rw [e, aux_decl_262, aux_decl_262, map_add _ (N i + D)]
    gcongr; linarith
  let r : ℕ → ℝ := fun j => ∑ i, aux_sym_74 t y B (N i + E j)
  have hr : ∀ j, r j + r (j + 2) = 2 * r (j + 1) := fun j => by
    simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [aux_sym_10280, aux_sym_74, aux_decl_262, map_add]; ring
  let S : ℕ → Set ℝ := fun j => {z | ∃ (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y), AuxNs29 (Λ (E j)) ν U ∧
    (finrank Ω U : ℝ) = r j ∧ aux_sym_2348 ν U = z}
  choose C hC using fun i => h_step_18801 L Ω K t x ht hx B hB F y hy (N i + D) u (hP i) hm
  have hb : ∀ j, ∀ z ∈ S j, z ≤ j * (∑ i, aux_decl_262 Ω y B (N i + D) A) + ∑ i, C i := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨ν', U', -, e, aux_sym_5336, aux_sym_5555⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν U (hp (E j)) h1
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => hC i j _ _ ?_ ?_
    · rw [add_assoc]; exact (aux_sym_5336 i).1
    · rw [add_assoc]; exact (aux_sym_5555 (hpos j)).2 h2 i
  have hs : ∀ j, ∀ z ∈ S (j + 1), ∃ z₀ ∈ S j, ∃ z₂ ∈ S (j + 2), z₀ + z₂ = 2 * z := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨h_step_20693, ν₂, U₀, U₂, a₀, a₂, e1, e2, k₀, k₂⟩ := h_step_7293 L Ω t ht Y ν U
      ((LinearMap.lsmul F Y u).restrictScalars Ω) h1.1
    have i₀ : AuxNs29 (Λ (E j)) h_step_20693 U₀ := ⟨a₀, fun b V hV φ hφ hn => by
      obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := k₀ b φ hφ hn
      have n1 := h1.2 b V hV _ m1 aux_sym_1112
      have aux_sym_6544 := h1.2 b V hV _ aux_sym_9946 aux_sym_3185
      rw [aux_sym_10280] at n1 aux_sym_6544
      exact hT.down _ u V φ n1 aux_sym_6544⟩
    have i₂ : AuxNs29 (Λ (E (j + 2))) ν₂ U₂ := ⟨a₂, fun b V hV φ hφ hn => by
      obtain ⟨ψ, m1, χ, aux_sym_1112, aux_sym_9946, aux_sym_3185, rfl⟩ := k₂ b φ hφ hn
      rw [aux_sym_10280]
      exact hT.up _ u V ψ (h1.2 b V hV _ m1 aux_sym_9946) χ (h1.2 b V hV _ aux_sym_1112 aux_sym_3185)⟩
    obtain ⟨_, _, -, -, -, k⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy Y ι _ p _ h_step_20693 U₀ (hp _) i₀
    obtain ⟨_, _, -, -, -, k'⟩ := h_step_50447 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν₂ U₂ (hp _) i₂
    have b₀ : (finrank Ω U₀ : ℝ) ≤ r j := (k (hpos j)).1
    have b₂ : (finrank Ω U₂ : ℝ) ≤ r (j + 2) := (k' (hpos _)).1
    have h_step_44587 : (finrank Ω U₀ : ℝ) + finrank Ω U₂ = 2 * finrank Ω U := by exact_mod_cast e1
    exact ⟨_, ⟨h_step_20693, U₀, i₀, by linarith [hr j], rfl⟩, _, ⟨ν₂, U₂, i₂, by linarith [hr j], rfl⟩, e2⟩
  obtain ⟨ν, U, h1, h2, h3⟩ := hH
  have e1 : E 1 = D + A := by simp [E]
  have e0 : E 0 = D := by simp [E]
  have m1 : aux_sym_2348 ν U ∈ S 1 := ⟨ν, U, e1 ▸ h1, by simp only [r, e1]; exact h2, rfl⟩
  have aux_sym_6887 : ∀ j, (S (j + 1)).Nonempty := fun j => by
    induction j with
    | zero => exact ⟨_, m1⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨_, -, z₂, h, -⟩ := hs j z hz
      exact ⟨z₂, h⟩
  have ne : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := aux_sym_6887 j
    obtain ⟨z₀, h, -⟩ := hs j z hz
    exact ⟨z₀, h⟩
  have aux_sym_2926 : ∀ j, BddAbove (S j) := fun j => ⟨_, hb j⟩
  have key := aux_le_lem_10600 (fun j => sSup (S j)) _ _ (fun j => by
    have : sSup (S (j + 1)) ≤ (sSup (S j) + sSup (S (j + 2))) / 2 := csSup_le (ne _) fun z hz => by
      obtain ⟨z₀, h₀, z₂, h₂, e⟩ := hs j z hz
      linarith [le_csSup (aux_sym_2926 _) h₀, le_csSup (aux_sym_2926 _) h₂]
    linarith) fun j => csSup_le (ne j) (hb j)
  obtain ⟨_, ⟨h_step_20693, U₀, i₀, r₀, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (ne 0) (sub_one_lt (sSup (S 0)))
  refine ⟨h_step_20693, U₀, e0 ▸ i₀, by simpa only [r, e0] using r₀, ?_⟩
  have h4 := le_csSup (aux_sym_2926 1) m1
  have h5 : ∑ i, aux_decl_262 Ω y B (N i + D) (N i + D) / 2 + ∑ i, aux_decl_262 Ω y B (N i + D) A ≤
      ∑ i, aux_decl_262 Ω y B (N i + (D + A)) (N i + (D + A)) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank Ω⟮y⟯ F)) (le_of_finset_lem_93 hB (finset_lem_56 u) eA)
    rw [← add_assoc]
    generalize N i + D = M
    simp only [aux_decl_262, map_add, LinearMap.add_apply, hB.symm A M]
    linarith
  simp only [List.length_singleton, Nat.cast_one] at key ⊢
  linarith

theorem aux_lem_1555 : auxDef_6695 := by
  intro aux_sym_9179 h_step_14141 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l
  have := hx.closed
  have hF := aux_sym_9179 L Ω K t x ht hx B hB
  induction l with
  | nil => intro D a _ _ _ h; simpa [aux_sym_6194] using h
  | cons u l ih =>
    intro D a _ hm hP h
    rw [eq_of_list_lem_84, ← add_assoc] at h
    have h1 := ih _ a trivial (fun v aux_sym_6589 => hm v (by simp [aux_sym_6589])) (fun i => by
      rw [← add_assoc]
      refine ⟨(hP i).1.add (of_finset_lem_265 (finset_lem_56 u)), (hP i).2.trans ?_⟩
      have := hF.2.2.2.2 _ (of_finset_lem_227 (finset_lem_56 u))
      rw [aux_decl_262, aux_decl_262, map_add _ (N i + D)]
      gcongr; linarith) h
    have h2 := h_step_14141 L Ω K t x ht hx B hB F y hy Y ι Λ N hT [u] D (a + l.length) rfl
      (fun v aux_sym_6589 => hm v (by simp [List.mem_singleton.mp aux_sym_6589])) hP (by simpa [listSumDef_10] using h1)
    simpa [add_assoc] using h2

end aux_sym_5167.AuxNs6225.AuxNs4727
