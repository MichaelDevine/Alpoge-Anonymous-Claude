import Proofs.MvPolynomial.MvpolySubmodulePrime9
import Proofs.WittVector.WittMvpolyRingHom7

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs854

section AuxNs1889
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_2416 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem prod_mem_lem_31 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ submoduleDef_45 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using aux_mem_lem_2416 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_of_mvpoly_alg_hom_lem_3 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] AuxStruct4 K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ submoduleDef_45 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ submoduleDef_45 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have aux_sym_8921 : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← aux_sym_8921, Finset.sum_mul]
  exact prod_mem_lem_31 _ _ _ fun i _ => by rw [map_pow]; exact aux_mem_lem_1507 (hX i) (e i)

omit [Fact p.Prime] in
theorem finsupp_eq_lem_38 (ω : ι → ℝ) (v : aux_sym_384 dep) (k : ℕ) :
    aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem aux_mem_lem_2213 (ω : ι → ℝ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p (fun _ : ι => m + 1) K ω (ω l) := by
  have aux_sym_6589 : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : aux_sym_2528 p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), aux_sym_6589⟩ : aux_sym_384 (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [aux_sym_2528, aeval_X, AuxNs5079.coeff_eq_lem_45 (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) aux_sym_6589]
    rfl
  rw [e]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (finsupp_eq_lem_38 (p := p) ω _ _).trans ?_
  simp only [aux_sym_3308, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end AuxNs1889

section AuxNs5246
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem mem_of_mvpoly_lem_51 (ω : AuxNs4792 r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (AuxNs4792.aux_sym_1845, i) ≤ M) (hb : ω (AuxNs4792.aux_decl_84, i) ≤ M) :
    aux_sym_2528 p (auxDef_654 d r m) K (aux_sym_4367 K d r h i) ∈ submoduleDef_45 p (auxDef_654 d r m) K ω (δ * M) := by
  refine mem_of_mvpoly_alg_hom_lem_3
    ((aux_sym_2528 p (auxDef_654 d r m) K).comp (aeval ![X (AuxNs4792.aux_sym_1845, i), X (AuxNs4792.aux_decl_84, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using aux_sym_6652 ha (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω (AuxNs4792.aux_sym_1845, i))
  · simpa using aux_sym_6652 hb (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω (AuxNs4792.aux_decl_84, i))

theorem mem_of_mvpoly_lem_99 (ω : AuxNs4792 r × Fin d → ℝ) {M : ℝ} (aux_sym_1474 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (AuxNs4792.aux_sym_1845, i) ≤ M)
    (hb : ω (AuxNs4792.aux_decl_84, i) ≤ M) :
    aux_sym_2528 p (auxDef_654 d r m) K (mvpolyDef_316 K d r aux_sym_1474 h i) ∈
      submoduleDef_45 p (auxDef_654 d r m) K ω (((aux_sym_1474 : ℝ) + δ) * M) := by
  rw [mvpolyDef_316, map_mul, map_pow]
  refine aux_sym_6652 (le_of_eq (by ring)) (aux_sym_3570 (aux_mem_lem_1507 (aux_sym_6652 ha
    (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω (AuxNs4792.aux_sym_1845, i))) aux_sym_1474) (mem_of_mvpoly_lem_51 ω h i hh ha hb))

theorem aux_mem_lem_230 (ω : AuxNs4792 r × Fin d → ℝ) {M : ℝ} (aux_sym_1474 E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (AuxNs4792.aux_sym_1845, i') ≤ M) :
    aux_sym_2528 p (auxDef_654 d r m) K (auxDef_666 K d r aux_sym_1474 E δ i) ∈
      submoduleDef_45 p (auxDef_654 d r m) K ω (((aux_sym_1474 : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [auxDef_666, map_mul, map_pow, map_pow, map_prod]
  have hP := prod_mem_lem_31 (p := p) (Finset.univ.erase i)
    (fun i' => aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.aux_sym_1845, i'))) (fun _ => M)
    fun i' _ => aux_sym_6652 (ha i') (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω (AuxNs4792.aux_sym_1845, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := aux_sym_3570 (aux_mem_lem_1507 (aux_sym_6652 (ha i) (aux_mem_lem_2213 (p := p) (K := K) (m := m) ω (AuxNs4792.aux_sym_1845, i)))
    (aux_sym_1474 + δ i)) (aux_mem_lem_1507 hP E)
  refine aux_sym_6652 (le_of_eq ?_) H
  push_cast
  ring

theorem finset_sum_lt_lem_2 {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem finset_sum_le_lem_141 {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem finset_sum_mem_of_mvpoly_lem_5 (ω : AuxNs4792 r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (aux_sym_1474 κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (AuxNs4792.aux_sym_1845, i) ≤ M) (hb : ∀ i, ω (AuxNs4792.aux_decl_84, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    aux_sym_2528 p (auxDef_654 d r m) K (mvpolyProdDef_7 K d r aux_sym_1474 E h δ j) ∈ submoduleDef_45 p (auxDef_654 d r m) K ω
      (((d : ℝ) * ((aux_sym_1474 : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((aux_sym_1474 : ℝ) + δ i) * M ≤ ((aux_sym_1474 : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 aux_sym_1474) hM
  rw [mvpolyProdDef_7, map_mul, map_prod, map_prod]
  have h1 := prod_mem_lem_31 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => aux_sym_2528 p (auxDef_654 d r m) K (mvpolyDef_316 K d r aux_sym_1474 h i)) (fun _ => ((aux_sym_1474 : ℝ) + κ) * M)
    fun i _ => aux_sym_6652 (hδ i) (mem_of_mvpoly_lem_99 ω aux_sym_1474 h i (hh i).1 (ha i) (hb i))
  have h2 := prod_mem_lem_31 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => aux_sym_2528 p (auxDef_654 d r m) K (auxDef_666 K d r aux_sym_1474 (E ((i : ℕ) + 1)) δ i))
    (fun i => ((aux_sym_1474 : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => aux_sym_6652 (add_le_add_left (hδ i) _) (aux_mem_lem_230 ω aux_sym_1474 (E ((i : ℕ) + 1)) δ i ha)
  refine aux_sym_6652 (le_of_eq ?_) (aux_sym_3570 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, finset_sum_le_lem_141,
    finset_sum_lt_lem_2 hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end AuxNs5246

theorem finset_sum_le_lem_5 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (auxDef_10147 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1) ≤
      aux_decl_644 d q r s l m κ := by
  set P := (8 * d) ^ d * auxDef_9390 q s l m κ with h_step_45036
  have aux_sym_5406 : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : auxDef_10147 q s l m + κ ≤ P := by
    have : auxDef_10147 q s l m + κ ≤ auxDef_9390 q s l m κ := by unfold auxDef_9390; omega
    exact this.trans (Nat.le_mul_of_pos_left _ aux_sym_5406)
  have h_step_12338 : ∀ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ h_step_12338).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : auxDef_4798 d q s l m κ (d + 1) = 8 * d * P := by
    simp only [auxDef_4798, h_step_45036, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have h_step_34892 : 100 * d * q * r ^ 4 * auxDef_4798 d q s l m κ (d + 1) ≤ aux_decl_644 d q r s l m κ := by
    unfold aux_decl_644
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have aux_sym_7858 : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := aux_sym_7858
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at h_step_34892
  calc d * (auxDef_10147 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans h_step_34892

end AuxNs854

open AuxNs854 in
theorem aux_lem_3087 : AuxNs854 := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 h_step_4516
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := finset_sum_mem_of_mvpoly_lem_5 (p := p) (K := K) (r := r) (m := m) (1 : AuxNs4792 r × Fin d → ℝ) zero_le_one
      (auxDef_10147 q s l m) κ (auxDef_4798 d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) h_step_4516
    refine aux_sym_6652 ?_ H
    have hN := finset_sum_le_lem_5 (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) h_step_4516
    have hR : ((d * (auxDef_10147 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), auxDef_4798 d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (aux_decl_644 d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ auxDef_3049 q r τ := (hτ _).trans (le_max_left _ _)
    have H := finset_sum_mem_of_mvpoly_lem_5 (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (auxDef_10147 q s l m) κ (auxDef_4798 d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) h_step_4516
    refine aux_sym_6652 (le_of_eq ?_) H
    simp only [auxDef_13068]

end aux_sym_5167.AuxNs477.aux_sym_9507
