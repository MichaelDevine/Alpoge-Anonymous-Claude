import Proofs.MvPolynomial.MvpolySubmodulePrime10
import Proofs.Finset.FinsetSumLe3

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

section alg
variable {K : Type} [Field K] {d r : ℕ}

def aux_decl_463 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (AuxStruct24 r × Fin d) K :=
  if j ≤ (i : ℕ) then aux_sym_4367 K d r h i else auxDef_666 K d r κ δ i

theorem prod_eq_of_mvpoly_lem_3 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvpolyProdDef_7 K d r h κ δ j = ∏ i, aux_decl_463 (r := r) h κ δ j i := by
  unfold mvpolyProdDef_7 aux_decl_463
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem finset_prod_eq_of_mvpoly_lem_2 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    mvpolyProdDef_7 K d r h κ δ j = aux_sym_4367 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, aux_decl_463 (r := r) h κ δ j i ∧
    mvpolyProdDef_7 K d r h κ δ (j + 1) = auxDef_666 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, aux_decl_463 (r := r) h κ δ j i := by
  constructor
  · rw [prod_eq_of_mvpoly_lem_3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [aux_decl_463]
  · rw [prod_eq_of_mvpoly_lem_3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [aux_decl_463]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have aux_sym_8036 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [aux_decl_463]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem mvpoly_card_le_of_finset_lem_4 (s : Finset (Fin d)) (y : AuxStruct24 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (AuxStruct24 r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem mvpoly_le_lem_145 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (aux_sym_4367 K d r h i).totalDegree ≤ δ := by
  have H : (aux_sym_4367 K d r h i).IsHomogeneous (1 * δ) := by
    unfold aux_sym_4367
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem mvpoly_le_lem_328 (κ δ : ℕ) (i : Fin d) :
    (auxDef_666 K d r κ δ i).totalDegree ≤ δ + auxDef_9664 d κ i + auxDef_9664 d κ i * d := by
  unfold auxDef_666
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvpoly_card_le_of_finset_lem_4 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem mem_of_mvpoly_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine aux_sym_6919.2 fun b hb => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem aux_le_lem_4140 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * aux_sym_4202 d κ j) + aux_sym_4202 d κ (j + 1) * d + 3 * aux_sym_4202 d κ (j + 1) + κ ≤ aux_sym_5822 d r s l m κ / 2 := by
  have hG : aux_sym_4202 d κ (j + 1) = 8 * d * aux_sym_4202 d κ j := by unfold aux_sym_4202; ring
  have aux_sym_1561 := aux_le_lem_10192 hd κ j
  have hmono := aux_le_lem_1517 hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_step_54914 : 50 * d * aux_sym_4202 d κ (d + 1) ≤ aux_sym_5822 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (aux_sym_4202 d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * aux_sym_4202 d κ (d + 1) ≤ aux_sym_5822 d r s l m κ := by
      unfold aux_sym_5822
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * aux_sym_4202 d κ (d + 1) * 2 = 100 * d * 1 * aux_sym_4202 d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * aux_sym_4202 d κ j ≤ aux_sym_4202 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : aux_sym_4202 d κ (j + 1) ≤ d * aux_sym_4202 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have h_step_21523 := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem aux_lem_22240 : mvpolySubmodulePrimeDef := by
  intro aux_sym_9300 h_step_50783 h_step_14704 s l m κ d r k hd hr hl hk p _ hkp h δ aux_sym_8602 hh hδ j hj
  have hB := aux_le_lem_4140 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    h_step_14704 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h δ (aux_sym_4202 d κ (j + 1)) ⟨j, hj⟩ aux_sym_8602 hh
  obtain ⟨h_step_28428, h_step_41658⟩ := finset_prod_eq_of_mvpoly_lem_2 (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with aux_sym_8999
  set G := aux_sym_4202 d κ (j + 1) with h_step_15761
  set R := ∏ i ∈ Finset.univ.erase i0, aux_decl_463 (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (AuxStruct24.c, i') : MvPolynomial (AuxStruct24 r × Fin d) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))) ^ G with hC'
  have hmi : auxDef_666 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r κ δ i0 = X (AuxStruct24.c, i0) ^ δ * X (AuxStruct24.m, i0) ^ G * C' := rfl
  have aux_sym_4071 : (X (AuxStruct24.c, i0) : MvPolynomial (AuxStruct24 r × Fin d) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) ^ G * C' =
      (∏ i, X (AuxStruct24.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (AuxStruct24.c, i) : MvPolynomial (AuxStruct24 r × Fin d) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))) (Finset.mem_univ i0))
  have key : mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ (j + 1) =
      mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ j * (C' * Q₁) + (∏ i, X (AuxStruct24.c, i)) ^ G * (R * Q₂) +
      mvpolyDef_315 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r 4 i0 * (R * C' * Q₃) + mvpolyDef_315 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r 5 i0 * (R * C' * Q₄) := by
    rw [h_step_41658, h_step_28428, hmi, hE, ← aux_sym_4071]; ring
  have aux_sym_6640 : 1 ≤ k := by
    have := (aux_le_lem_9070 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyDef_315 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r t i0) ∈
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k := by
    intro t
    have a1 := aux_sym_9300 p r m k t aux_sym_6640
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := h_step_50783 p d r m k i0
    have a2 := aux_sym_8407 (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, aux_sym_6691] at a2
    exact a2
  have h_step_9798 : ∀ i : Fin d, (aux_decl_463 (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * aux_sym_4202 d κ j := by
    intro i
    unfold aux_decl_463
    split_ifs with hji
    · exact (mvpoly_le_lem_145 h hh i).trans (by omega)
    · refine (mvpoly_le_lem_328 κ δ i).trans ?_
      have : auxDef_9664 d κ i ≤ aux_sym_4202 d κ j := aux_le_lem_1517 hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold auxDef_9664 at *
      nlinarith
  have h_step_29834 : R.totalDegree ≤ d * (κ + (d + 1) * aux_sym_4202 d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h_step_9798 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_step_41877 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvpoly_card_le_of_finset_lem_4 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : AuxStruct24 r × Fin d, 1 ≤ auxDef_3531 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (AuxStruct24 r × Fin d) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
      y.totalDegree ≤ aux_sym_5822 d r s l m κ / 2 →
      aux_sym_2528 p (auxDef_3531 d r m) _ y ∈ submoduleDef_45 p (auxDef_3531 d r m) _ 1 ((aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => mem_of_mvpoly_lem_29 h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end aux_sym_5167.A
