import Proofs.WittVector.WittMvpolySubmoduleEq40
import Proofs.MvPolynomial.MvpolyMatrixAlgHom14
import Proofs.General.AuxLtLemmas19

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def mvpolyDef_193 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
  if j ≤ (i : ℕ) then mvpolyAevalDef_27 K d r h i else auxDef_666 K d r κ δ i

private theorem prod_eq_of_mvpoly_lem_4 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvpolyProdDef_7 K d r h κ δ j = ∏ i, mvpolyDef_193 (r := r) h κ δ j i := by
  simp only [mvpolyProdDef_7, mvpolyDef_193, Finset.prod_ite, not_le]

private theorem finset_prod_eq_of_mvpoly_lem (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    mvpolyProdDef_7 K d r h κ δ j = mvpolyAevalDef_27 K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyDef_193 (r := r) h κ δ j i ∧
      mvpolyProdDef_7 K d r h κ δ (j + 1) = auxDef_666 K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyDef_193 (r := r) h κ δ j i := by
  simp only [prod_eq_of_mvpoly_lem_4]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [mvpolyDef_193], ?_⟩
  congr 1
  · simp [mvpolyDef_193]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have aux_sym_8036 : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [mvpolyDef_193]
  split_ifs <;> first | rfl | omega

private theorem mvpoly_prod_le_of_finset_lem_3 (s : Finset (Fin d)) (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem mvpoly_le_lem_59 (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (mvpolyAevalDef_27 K d r h i).totalDegree ≤ δ := by
  have H : (mvpolyAevalDef_27 K d r h i).IsHomogeneous (1 * δ) := by
    rw [mvpolyAevalDef_27, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem mvpoly_le_lem_193 (κ δ : ℕ) (i : Fin d) :
    (auxDef_666 K d r κ δ i).totalDegree ≤
      δ + auxDef_9970 d κ i + auxDef_9970 d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (mvpoly_prod_le_of_finset_lem_3 _ _)

end Factors

private theorem mem_of_mvpoly_prime_lem_5 {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    aux_sym_3449 (mem_of_mvpoly_lem_95 h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem aux_le_lem_7493 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : aux_sym_5167.aux_sym_349.aux_sym_4202 d κ i ≤
    aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem aux_le_lem_2936 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j) + aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) * d + 3 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j +
        1) + κ ≤
      aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2 := by
  have hG : aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) = 8 * d * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j := by unfold aux_sym_5167.aux_sym_349.aux_sym_4202; ring
  have hκ : κ + 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have aux_sym_1561 : 8 * d * (κ + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have h_step_21523 := Nat.mul_le_mul_left (50 * d) (aux_le_lem_7493 hd κ (show j + 1 ≤ d + 1 by omega))
  have h_step_54914 : 50 * d * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), aux_sym_5167.aux_sym_349.aux_sym_5822]
    calc 50 * d * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) * 2 = 100 * d * 1 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1) + aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j ≤ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) ≤ d * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem submodule_prod_mem_of_mvpoly_lem_2 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ (j + 1)) ∈
      (Submodule.span (aux_sym_7932 p)
          {(∏ i, aux_sym_2528 p (auxDef_6823 d r m) _ (X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i))) ^ aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j +
              1)} ⊔
              submoduleDef_135 p (aux_sym_7932 p) d r m k ⊔
        Submodule.span (aux_sym_7932 p)
          {aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ j)}) *
      submoduleDef_45 p (auxDef_6823 d r m) _ 1 ((aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := aux_le_lem_2936 hd hr s l m κ hj
  obtain ⟨h_step_28428, h_step_41658⟩ := finset_prod_eq_of_mvpoly_lem (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    mvpoly_le_lem_39 (aux_sym_7932 p) d r h δ (aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, mvpolyDef_193 (K := aux_sym_7932 p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r ×
      Fin d) (aux_sym_7932 p))) ^ G
  have aux_sym_4071 :
      (X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i₀) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) (aux_sym_7932 p)) ^ G * C = (∏ i, X
          (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)) (Finset.mem_univ i₀)]
  have key : mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ (j + 1) =
      mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ j * (C * Q₁) + (∏ i, X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)) ^ G * (R * Q₂) +
        mvpolyDef_320 (aux_sym_7932 p) d r 4 i₀ * (R * C * Q₃) + mvpolyDef_320 (aux_sym_7932 p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : auxDef_666 (aux_sym_7932 p) d r κ δ i₀ = X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i₀) ^ δ * X
        (aux_sym_5167.aux_sym_349.AuxStruct24.m, i₀) ^ G * C := rfl
    rw [h_step_41658, h_step_28428, hm, hE, ← aux_sym_4071]
    ring
  have aux_sym_6640 : 1 ≤ k := by have := (aux_le_lem_7309 s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyDef_320 (aux_sym_7932 p) d r t i₀) ∈
      submoduleDef_135 p (aux_sym_7932 p) d r m k := by
    have := le_of_prime_lem_31 p d r m k i₀
      (Submodule.mem_map_of_mem (mem_of_prime_lem_2 p r m k t aux_sym_6640))
    rwa [AlgHom.toLinearMap_apply, of_mvpoly_lem_98] at this
  have h_step_9798 (i : Fin d) :
      (mvpolyDef_193 (K := aux_sym_7932 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j :=
          by
    unfold mvpolyDef_193
    split_ifs with hji
    · exact (mvpoly_le_lem_59 h hh i).trans (by omega)
    · refine (mvpoly_le_lem_193 κ δ i).trans ?_
      have := aux_le_lem_7493 hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold auxDef_9970
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h_step_9798 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (mvpoly_prod_le_of_finset_lem_3 _ _))
  have hD (y : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) (aux_sym_7932 p)) (hy : y.totalDegree ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d
      r s l m κ / 2) :
      aux_sym_2528 p (auxDef_6823 d r m) _ y ∈
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 ((aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ) :=
    mem_of_mvpoly_prime_lem_5 (fun _ ↦ Nat.succ_pos m) y hy
  have h_step_51366 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end aux_sym_4781.AuxNs2318
