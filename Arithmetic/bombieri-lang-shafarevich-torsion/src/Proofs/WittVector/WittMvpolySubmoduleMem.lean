import Proofs.MvPolynomial.MvpolyPrimeLe

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs69
open aux_sym_5167.V.aux_sym_309.AuxNs3557 aux_sym_5167.aux_sym_10678.AuxNs2143

variable {p : ℕ} [Fact p.Prime]

theorem mem_of_mvpoly_lem_97 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (aux_sym_7932 p)) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) F ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mvpoly_mem_lem_6 (p := p) (K := aux_sym_7932 p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem coeff_of_mvpoly_lem {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (AuxNs265 p)) :
    (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p (fun _ : α => n) (aux_sym_7932 p)) P).coeff 0 ^ p ^ (n - 1) =
      aux_sym_2528 p (fun _ : α => n) (aux_sym_7932 p) (map (wittRingHomDef_5 (aux_sym_7932 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_of_mvpoly_lem_4 (p := p) (K := aux_sym_7932 p) m (id : α → α) P
  rw [rename_id, coeff_eq_of_witt_lem_30] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem witt_eval_mem_of_mvpoly_lem {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (AuxNs265 p))
    (num : β → MvPolynomial α (AuxNs265 p)) (ρ : κ → MvPolynomial α (AuxNs265 p)) :
    aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p) (X (.inr true)) -
            (1 + aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p) (X (.inr false)) *
              aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittRingHomDef_5 (aux_sym_7932 p) (n - 1)) den))) ∈
      aux_sym_8787 p (aux_sym_7932 p) n k (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p))
        (mvpolyOptionDef_24 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_mem_of_mvpoly_lem_2 (p := p) (K := aux_sym_7932 p) m k hk (mvpolyOptionDef_24 den num ρ) (fun _ => id) none
  simp only [mvpolyOptionDef_24, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have h_step_4209 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_step_4209 + B * h2

end AuxNs69

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

open aux_sym_5167.V.aux_sym_309.AuxNs3557 aux_sym_5167.aux_sym_10678.AuxNs2143 AuxNs69 in
theorem aux_mem_lem_1223 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c) (h_step_10698 : B ∈ submoduleDef_45 p _ (aux_sym_7932 p) D.τ D.c)
    (h : D.aux_sym_8958 D.coeffDef_34 ^ E * B ∈ (D.aux_sym_8607 j ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 K) :
    B ∈ D.aux_sym_8607 (j + 1) := by
  classical
  have h_step_8279 := D.aux_le_lem_4077
  have h_step_54076 := D.aux_le_lem_3655
  have h_step_16341 : D.N + 1 ≤ D.c := by
    have h0 := D.aux_le_lem_9225
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.aux_sym_974
  have aux_sym_6640 : 1 ≤ D.k' := by nlinarith
  have h_step_34457 : (4 : ℝ) ≤ D.c := by exact_mod_cast h_step_8279
  have h_step_35197 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_step_54076
  have h_step_6700 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have h_step_11496 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_step_42370 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_step_16341
  have h_step_4308 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set aux_sym_6835 := aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X (.inr true)) with h_step_35108
  set aux_sym_1303 := aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, aux_sym_6835 ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - aux_sym_6835 ^ g) ^ i with hC
  have h_step_46571 : D.aux_sym_8958 D.coeffDef_34 = aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittRingHomDef_5 (aux_sym_7932 p) (D.n - 1)) D.den)) := by
    rw [aux_sym_8958, coeffDef_34, coeff_of_mvpoly_lem hn]
    exact (D.aux_sym_6574 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : aux_sym_6835 - (1 + aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34) ∈ D.submoduleDef_32 := by
    rw [h_step_46571]
    exact witt_eval_mem_of_mvpoly_lem hn aux_sym_6640 D.den D.num D.ρ
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X l) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 := fun l => by
    simpa using mem_of_mvpoly_lem_97 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (aux_sym_7932 p))
  have hDN : D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.N := by
    rw [h_step_46571]
    refine aux_le_lem_9650 ?_ (mem_of_mvpoly_lem_97 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvpoly_le_of_ring_hom_lem_4 _ D.den).trans D.mvpoly_fld_7)
  have hUg : aux_sym_6835 ^ g ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := by
    simpa using aux_mem_lem_1507 (hX1 (.inr true)) g
  have h_step_52683 : S ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => aux_le_lem_9650 ?_ (aux_mem_lem_1507 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have h_step_21196 : C ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (E * g) := by
    have hY : 1 - aux_sym_6835 ^ g ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := sub_mem (aux_mem_lem_2416 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => aux_le_lem_9650 ?_ (aux_mem_lem_1507 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - aux_sym_6835 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c :=
    sub_mem (aux_mem_lem_2416 (by positivity)) (aux_le_lem_9650 (by linarith) (hX1 _))
  have h_step_37703 : -aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c :=
    aux_le_lem_9650 (by linarith) (aux_sym_3570 (neg_mem (hX1 (.inr false))) hDN)
  have h_step_52882 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - aux_sym_6835) * S = 1 - aux_sym_6835 ^ g := by
    have := geom_sum_mul aux_sym_6835 g
    linear_combination (-1 : AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - aux_sym_6835 ^ g) ^ E = aux_sym_6835 ^ g * C := by
    have := geom_sum_mul (1 - aux_sym_6835 ^ g) E
    rw [← hC] at this
    linear_combination this
  have aux_sym_7039 : D.aux_sym_195 j = .inr true := by simp [aux_sym_195, hj]
  have hex : D.aux_sym_10904 j = D.c + 1 := by simp [aux_sym_10904, hj]
  have aux_sym_7917 : D.bound j = D.c := by simp [bound, hj]
  unfold aux_sym_8607 wittMvpolySubmoduleDef_24
  refine aux_sym_5167.aux_sym_10678.AuxNs2143.mem_of_submodule_lem_63 (aux_le_lem_9650 ?_ hB) (by rw [aux_sym_7917]; exact h_step_10698) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_7932 p) (X (D.aux_sym_195 j)) ^ D.aux_sym_10904 j} ⊔ D.submoduleDef_32 ⊔ D.aux_sym_8607 j) *
    submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k'
  rw [aux_sym_7039, hex, split B S C aux_sym_6835 (-aux_sym_1303) (D.aux_sym_8958 D.coeffDef_34) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mem_of_submodule_lem_61 h (aux_sym_3570 (aux_mem_lem_1507 h_step_52683 E) (aux_mem_lem_1507 (neg_mem (hX1 (.inr false))) E))
    refine mem_of_submodule_lem_71 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_step_52882]
    nlinarith
  ·
    have hxy : (1 - aux_sym_6835) - -aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34 ∈ D.submoduleDef_32 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mem_of_submodule_lem_61 (aux_mem_lem_1730 (by positivity) h1U h_step_37703 hxy E) (aux_sym_3570 (aux_mem_lem_1507 h_step_52683 E) hB)
    refine mem_of_submodule_lem_71 (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_step_52882]
    nlinarith
  ·
    have hCB := aux_sym_3570 h_step_21196 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (aux_le_lem_9650 ?_ hCB)
    rw [h_step_52882]
    nlinarith

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
