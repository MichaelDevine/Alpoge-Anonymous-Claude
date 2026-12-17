module
public import Proofs.MvPolynomial.MvpolySubmodulePrime9

public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs5599

section AuxNs5246
variable {K : Type} [Field K] {d r : ℕ}

def aux_sym_37 (aux_sym_1474 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (AuxNs4792 r × Fin d) K :=
  if j ≤ (i : ℕ) then mvpolyDef_316 K d r aux_sym_1474 h i else auxDef_666 K d r aux_sym_1474 (E ((i : ℕ) + 1)) δ i

theorem prod_eq_of_mvpoly_lem_4 (aux_sym_1474 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    mvpolyProdDef_7 K d r aux_sym_1474 E h δ j = ∏ i, aux_sym_37 (r := r) aux_sym_1474 E h δ j i := by
  unfold mvpolyProdDef_7 aux_sym_37
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem finset_prod_eq_of_mvpoly_lem_3 (aux_sym_1474 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    mvpolyProdDef_7 K d r aux_sym_1474 E h δ j = mvpolyDef_316 K d r aux_sym_1474 h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, aux_sym_37 (r := r) aux_sym_1474 E h δ j i ∧
      mvpolyProdDef_7 K d r aux_sym_1474 E h δ (j + 1) = auxDef_666 K d r aux_sym_1474 (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, aux_sym_37 (r := r) aux_sym_1474 E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [prod_eq_of_mvpoly_lem_4, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [aux_sym_37]
  · congr 1
    · simp [aux_sym_37]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have aux_sym_8036 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [aux_sym_37]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem mvpoly_le_lem_109 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem mvpoly_le_lem_260 {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem mvpoly_le_lem_150 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (aux_sym_4367 K d r h i).totalDegree ≤ δ i := by
  have e : aux_sym_4367 K d r h i = rename ![(AuxNs4792.aux_sym_1845, i), (AuxNs4792.aux_decl_84, i)] (h i) := by
    unfold aux_sym_4367
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem mvpoly_prod_le_of_finset_lem (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (AuxNs4792.aux_sym_1845, i) : MvPolynomial (AuxNs4792 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem mvpoly_le_lem_167 (aux_sym_1474 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (mvpolyDef_316 K d r aux_sym_1474 h i).totalDegree ≤ aux_sym_1474 + δ i :=
  mvpoly_le_lem_109 (totalDegree_X_pow _ _).le (mvpoly_le_lem_150 h δ i hh)

theorem mvpoly_le_lem_243 (aux_sym_1474 e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (auxDef_666 K d r aux_sym_1474 e δ i).totalDegree ≤ aux_sym_1474 + δ i + e * d :=
  mvpoly_le_lem_109 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_prod_le_of_finset_lem _)))

end AuxNs5246

theorem aux_mem_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine aux_sym_6919.2 fun b hb => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem aux_le_lem_6101 (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    auxDef_10147 q s l m ≤ auxDef_9390 q s l m κ ∧ κ + 1 ≤ auxDef_9390 q s l m κ ∧
      auxDef_9390 q s l m κ ≤ auxDef_4798 d q s l m κ (j + 1) ∧
      (∀ i < j, auxDef_4798 d q s l m κ (i + 1) ≤ auxDef_4798 d q s l m κ (j + 1)) ∧
      8 * d * auxDef_4798 d q s l m κ (j + 1) ≤ auxDef_4798 d q s l m κ (d + 1) ∧
      50 * d * auxDef_4798 d q s l m κ (d + 1) ≤ aux_decl_644 d q r s l m κ / 2 := by
  have h_step_21241 : 1 ≤ 8 * d := by omega
  refine ⟨by unfold auxDef_9390; omega, by unfold auxDef_9390; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [auxDef_4798]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h_step_21241)
  · simp only [auxDef_4798]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_step_21241 (by omega))
  · simp only [auxDef_4798]
    calc 8 * d * ((8 * d) ^ (j + 1) * auxDef_9390 q s l m κ) = (8 * d) ^ (j + 2) * auxDef_9390 q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_step_21241 (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold aux_decl_644
    calc 50 * d * auxDef_4798 d q s l m κ (d + 1) * 2 = 100 * d * 1 * auxDef_4798 d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem mem_of_prime_lem_41 (aux_sym_9300 : AuxNs4567) (h_step_36222 : AuxNs6052) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : AuxNs3964 p (aux_sym_1256.aux_sym_7932 p) d q) (i : Fin d) :
    aux_sym_2528 p (auxDef_654 d r m) _ (mvpolyDef_27 (aux_sym_1256.aux_sym_7932 p) d r (aux_decl_96 p (aux_sym_1256.aux_sym_7932 p) m (L.witt_fld i 2)) i) ∈
      submoduleDef_59 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r K') := by
  obtain ⟨aux_sym_5060, h_step_36098, -⟩ := h_step_36222 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r K') i
  have e : mvpolyDef_27 (aux_sym_1256.aux_sym_7932 p) d r (aux_decl_96 p (aux_sym_1256.aux_sym_7932 p) m (L.witt_fld i 2)) i =
      rename (fun y => (y, i)) (map (aux_decl_96 p (aux_sym_1256.aux_sym_7932 p) m) (L.aux_decl_31 r K' i 4)) := by
    simp [mvpolyDef_27, AuxNs3964.aux_decl_31, aux_sym_282]
  rw [e, ← h_step_36098]
  exact aux_sym_5060 (Submodule.mem_map_of_mem (aux_sym_9300 p (aux_sym_1256.aux_sym_7932 p) r m k (L.aux_decl_31 r K' i) 4 hk))

end AuxNs5599

open AuxNs5599 in
theorem aux_lem_8370 : AuxNs5599 := by
  intro aux_sym_9300 h_step_36222 h_step_14704 q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨h_step_41356, h_step_24110, h_step_27561, h_step_53596, h_step_35702, hN⟩ := aux_le_lem_6101 q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set aux_sym_7932 := aux_sym_1256.aux_sym_7932 p
  set aux_sym_7430 := auxDef_10147 q s l m
  set E := auxDef_4798 d q s l m κ (j + 1)
  set G' := auxDef_4798 d q s l m κ (d + 1)
  set B := auxDef_9390 q s l m κ
  set N := aux_decl_644 d q r s l m κ / 2
  set c := aux_decl_96 p aux_sym_7932 m (L.witt_fld i0 2)
  have hc : c ≠ 0 := ((L.aux_sym_6100 i0 2).map (aux_decl_96 p aux_sym_7932 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_step_14704 aux_sym_7932 d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨h_step_28428, h_step_41658⟩ := finset_prod_eq_of_mvpoly_lem_3 (K := aux_sym_7932) (r := r) aux_sym_7430 (auxDef_4798 d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, aux_sym_37 (K := aux_sym_7932) (r := r) aux_sym_7430 (auxDef_4798 d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (AuxNs4792.aux_sym_1845, i) : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932) with hP
  set a := (X (AuxNs4792.aux_sym_1845, i0) : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932) with hu
  have aux_sym_8200 : (∏ i, (X (AuxNs4792.aux_sym_1845, i) : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : mvpolyProdDef_7 aux_sym_7932 d r aux_sym_7430 (auxDef_4798 d q s l m κ) h δ (j + 1) =
      mvpolyProdDef_7 aux_sym_7932 d r aux_sym_7430 (auxDef_4798 d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (AuxNs4792.aux_sym_1845, i) : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932)) ^ E * (u * a ^ aux_sym_7430 * R * Q₂) +
        mvpolyDef_27 aux_sym_7932 d r c i0 * (u * a ^ aux_sym_7430 * P ^ E * R * Q₃) := by
    rw [h_step_41658, h_step_28428, aux_sym_8200]
    simp only [auxDef_666, mvpolyDef_316]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ aux_sym_7430 * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ aux_sym_7430 * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (aux_sym_37 (K := aux_sym_7932) (r := r) aux_sym_7430 (auxDef_4798 d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold aux_sym_37
    split_ifs with hji
    · have := mvpoly_le_lem_167 (r := r) aux_sym_7430 h δ i (hh i).2.1
      nlinarith
    · have e1 := mvpoly_le_lem_243 (K := aux_sym_7932) (r := r) aux_sym_7430 (auxDef_4798 d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (h_step_53596 i (by omega))
      omega
  have h_step_29834 : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_step_28935 : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_prod_le_of_finset_lem _))
  have haK : (a ^ aux_sym_7430).totalDegree ≤ aux_sym_7430 := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := mvpoly_le_lem_260 _ _
  have h_step_30280 : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans h_step_35702
  have h_step_7473 : B ≤ G' := h_step_27561.trans h_step_30280
  have h_step_24047 : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans h_step_35702
  have h_step_21523 : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d h_step_24047
  have h_step_33835 : d * B ≤ d * G' := Nat.mul_le_mul_left d h_step_7473
  have h_step_35182 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : AuxNs4792 r × Fin d, 1 ≤ auxDef_654 d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (AuxNs4792 r × Fin d) aux_sym_7932, y.totalDegree ≤ N →
      aux_sym_2528 p (auxDef_654 d r m) _ y ∈ submoduleDef_45 p (auxDef_654 d r m) _ 1 (N : ℝ) := fun y hy => aux_mem_lem_212 h0 y hy
  have aux_sym_6640 : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ aux_decl_644 d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 h_step_28935) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h_step_29834) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem_of_prime_lem_41 aux_sym_9300 h_step_36222 p d q r m k _ aux_sym_6640 L i0))
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 (mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h_step_28935) h_step_29834) h3
    omega

end aux_sym_5167.AuxNs477.aux_sym_9507
