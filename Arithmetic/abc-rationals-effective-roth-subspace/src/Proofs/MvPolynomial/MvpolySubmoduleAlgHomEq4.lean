import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyRingHom7

noncomputable section

namespace aux_sym_4781.aux_sym_9450

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem sum_eq_lem_382 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem aux_sym_3449 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_3449 hQ h

theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_le_lem_786 (x y : ℝ) :
    submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_of_submodule_lem_27 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (h : x ≤ y) : P ∈ M * submoduleDef_45 p dep K ω y :=
  mul_le_mul' le_rfl (aux_sym_6652 h) hP

theorem mem_of_submodule_lem_94 (M : Submodule K (AuxStruct4 K dep)) {P : AuxStruct4 K dep} (hP : P ∈ M) :
    P ∈ M * submoduleDef_45 p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP aux_mem_lem_2416

theorem mem_of_submodule_lem_88 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (hQ : Q ∈ submoduleDef_45 p dep K ω y) :
    P * Q ∈ M * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (aux_le_lem_786 x y) h1

theorem mem_of_submodule_lem_15 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ submoduleDef_45 p dep K ω x) (hQ : Q ∈ M * submoduleDef_45 p dep K ω y) :
    P * Q ∈ M * submoduleDef_45 p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact mem_of_submodule_lem_88 M hQ hP

theorem mem_of_submodule_lem_86 (A B : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ A * submoduleDef_45 p dep K ω x) (hQ : Q ∈ B * submoduleDef_45 p dep K ω y) :
    P * Q ∈ (A * B) * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDef_45 p dep K ω x * (B * submoduleDef_45 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (aux_le_lem_786 x y) h1

theorem card_prod_le_of_submodule_lem_2 {α : Type} (M : Submodule K (AuxStruct4 K dep))
    (A : α → Submodule K (AuxStruct4 K dep)) (y : α → AuxStruct4 K dep) {a b c e β : ℝ} (h_step_10953 : e + a ≤ β)
    (h_step_6493 : b ≤ β) (h_step_49435 : c ≤ β) (hA : ∀ i, A i ≤ submoduleDef_45 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDef_45 p dep K ω a ⊔ M * submoduleDef_45 p dep K ω b)
    (hc : ∀ i, y i ∈ submoduleDef_45 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDef_45 p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDef_45 p dep K ω (S.card * a) ⊔
        M * submoduleDef_45 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 aux_mem_lem_2416,
      Submodule.mem_sup_left (mem_of_submodule_lem_94 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨h_step_34693, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) h_step_34693).trans ((aux_le_lem_786 _ _).trans (aux_sym_6652 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' h_step_34693 le_rfl).trans (aux_le_lem_786 _ _) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + y j * aux_sym_9368 := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_88 M hy2 h_step_24964)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_15 M (hc j) hx2) (by push_cast; nlinarith)

private theorem aeval_eq_lem_118 (U : Fin 2 → AuxStruct4 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem aux_le_lem_2215 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem aux_mem_lem_1730 (M : Submodule K (AuxStruct4 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : AuxStruct4 K dep}
    (hu : u ∈ submoduleDef_45 p dep K ω e) (hu' : u' ∈ submoduleDef_45 p dep K ω e) (hd : u - u' ∈ M * submoduleDef_45 p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * submoduleDef_45 p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ submoduleDef_45 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hu i) (aux_mem_lem_1507 hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using mem_of_submodule_lem_88 M hd hs

theorem aeval_mem_lem_6 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → AuxStruct4 K dep)
    (hU : ∀ i, U i ∈ submoduleDef_45 p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ submoduleDef_45 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_eq_lem_118]
  refine Submodule.smul_mem _ _ (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (hU 0) _) (aux_mem_lem_1507 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast aux_le_lem_2215 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aeval_mem_lem_20 (M : Submodule K (AuxStruct4 K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → AuxStruct4 K dep) (hU : ∀ i, U i ∈ submoduleDef_45 p dep K ω e) (hU' : ∀ i, U' i ∈ submoduleDef_45 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * submoduleDef_45 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * submoduleDef_45 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_eq_lem_118, aeval_eq_lem_118, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast aux_le_lem_2215 hh hs
  refine add_mem (mem_of_submodule_lem_27 M (mem_of_submodule_lem_88 M
      (aux_mem_lem_1730 M he (hU 0) (hU' 0) (hd 0) _) (aux_mem_lem_1507 (hU 1) _)) ?_)
    (mem_of_submodule_lem_27 M (mem_of_submodule_lem_15 M (aux_mem_lem_1507 (hU' 0) _)
      (aux_mem_lem_1730 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem mem_of_mvpoly_alg_hom_lem_3 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] AuxStruct4 K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ submoduleDef_45 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ submoduleDef_45 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have aux_sym_8921 : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← aux_sym_8921, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (prod_mem_lem_31 _ _ _ fun i _ => by rw [map_pow]; exact aux_mem_lem_1507 (hX i) _)

private theorem aux_mem_lem_2213 {l : ι} (hl : 1 ≤ dep l) : aux_sym_2528 p dep K (X l) ∈ submoduleDef_45 p dep K 1 1 := by
  rw [aux_sym_2528, aeval_X, AuxNs5079.coeff_eq_lem_45 hl, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, AuxNs5079.auxDef_156, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem mem_of_mvpoly_lem_95 (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 δ := by
  simpa using mem_of_mvpoly_alg_hom_lem_3 (aux_sym_2528 p dep K) (fun l => aux_mem_lem_2213 (h0 l)) hf

end aux_sym_4781.aux_sym_9450

end
