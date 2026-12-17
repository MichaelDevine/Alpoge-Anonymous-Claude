import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d → ℝ)

private theorem aux_mem_lem_2213 (x : aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) :
    aux_sym_2528 p (auxDef_6823 d r m) K (X x) ∈ submoduleDef_45 p (auxDef_6823 d r m) K ω (ω x) := by
  rw [aux_sym_2528, aeval_X, AuxNs5079.coeff_eq_lem_45 (dep := auxDef_6823 d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, submoduleDef_45, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change aux_sym_377 p ω (Finsupp.single _ _) ≤ ω x
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, AuxNs5079.auxDef_156, auxDef_6823, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem mem_of_mvpoly_lem_96 {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (aux_sym_5167.aux_sym_349.AuxStruct24.a, i) ≤ M) (hc : ω
        (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ≤ M) :
    aux_sym_2528 p (auxDef_6823 d r m) K (mvpolyAevalDef_27 K d r h i) ∈
      submoduleDef_45 p (auxDef_6823 d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := aux_sym_3449 (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω x) hx
  rw [mvpolyAevalDef_27, ← AlgHom.comp_apply]
  refine mem_of_mvpoly_alg_hom_lem_3 _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem finset_sum_mem_lem_6 (κ δ : ℕ) (i : Fin d) :
    aux_sym_2528 p (auxDef_6823 d r m) K (auxDef_666 K d r κ δ i) ∈
      submoduleDef_45 p (auxDef_6823 d r m) K ω (δ * ω (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) + auxDef_9970 d κ i *
        (ω (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (aux_sym_5167.aux_sym_349.AuxStruct24.c, i'))) :=
            by
  have hX (x) := aux_mem_lem_2213 (p := p) (K := K) (m := m) ω x
  simp only [auxDef_666, map_mul, map_pow, map_prod]
  convert aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 (hX _) δ) (aux_mem_lem_1507 (hX _) _))
    (aux_mem_lem_1507 (prod_mem_lem_31 _ _ _
        fun i' _ => hX (aux_sym_5167.aux_sym_349.AuxStruct24.c, i')) (auxDef_9970 d κ i)) using 2
  ring

private theorem finset_sum_mem_of_mvpoly_lem_2 {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (h_step_4516 : j ≤ d) (ha : ∀ i, ω (aux_sym_5167.aux_sym_349.AuxStruct24.a, i) ≤ M)
    (hc : ∀ i, ω (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ≤ M)
    (hE : ∀ i, ω (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (aux_sym_5167.aux_sym_349.AuxStruct24.c,
        i') ≤ E) :
    aux_sym_2528 p (auxDef_6823 d r m) K (mvpolyProdDef_7 K d r h κ δ j) ∈
      submoduleDef_45 p (auxDef_6823 d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (k + 1) : ℝ)) := by
  rw [mvpolyProdDef_7, map_mul, map_prod, map_prod]
  refine aux_sym_3449 (aux_sym_3570
    (prod_mem_lem_31 _ _ (fun _ => δ * M) fun i _ => mem_of_mvpoly_lem_96 ω hh i (ha i) (hc i))
    (prod_mem_lem_31 _ _ (fun i => δ * M + auxDef_9970 d κ i * E) fun i _ =>
      aux_sym_3449 (finset_sum_mem_lem_6 ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (auxDef_9970 d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h_step_24792 : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * h_step_24792

end Weights

private theorem finset_sum_lem_5 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem mem_of_mvpoly_prime_lem_4 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (h_step_4516 : j ≤ d) :
    aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ j) ∈
            submoduleDef_45 p (auxDef_6823 d r m) _ 1 (aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ : ℝ) ∧
      aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ j) ∈
        submoduleDef_45 p (auxDef_6823 d r m) _ (fun x => τ x.1) (aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h_step_31234 (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine aux_sym_3449 (finset_sum_mem_of_mvpoly_lem_2 (M := 1) (E := d) 1 hh κ (j + 1) h_step_4516
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [h_step_31234]) ?_
    have h1 := finset_sum_le_lem_90 hd κ (j + 1)
    have h2 := aux_le_lem_10137 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := aux_le_lem_1672 hd κ d
    have h4 : 2 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) ≤ 100 * d * r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (k + 1) ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ aux_sym_5167.aux_sym_349.AuxStruct24.a) (max (τ aux_sym_5167.aux_sym_349.AuxStruct24.b) (τ aux_sym_5167.aux_sym_349.AuxStruct24.c)) := (hτ
      _).trans (le_max_left _ _)
    refine aux_sym_3449 (finset_sum_mem_of_mvpoly_lem_2 (M := max (τ aux_sym_5167.aux_sym_349.AuxStruct24.a) (max (τ
        aux_sym_5167.aux_sym_349.AuxStruct24.b) (τ aux_sym_5167.aux_sym_349.AuxStruct24.c)))
      (E := (d - 1) * τ aux_sym_5167.aux_sym_349.AuxStruct24.c + τ aux_sym_5167.aux_sym_349.AuxStruct24.m) (fun x => τ x.1) hh
      κ (j + 1) h_step_4516 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [h_step_31234]; linarith) ?_
    rw [aux_sym_5167.aux_sym_349.aux_sym_9676]
    gcongr

theorem prod_of_mvpoly_lem_5 (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    mvpolyProdDef_7 K d r h κ δ d =
      ∏ i, X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ finsetSumDef_36 d κ δ i * X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) ^
          auxDef_6273 d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [mvpolyProdDef_7, h0, h1, Finset.prod_empty, one_mul, auxDef_666, finsetSumDef_36,
    auxDef_6273, Finset.prod_mul_distrib, pow_add, finset_sum_lem_5]
  ring

end aux_sym_4781.AuxNs2318
