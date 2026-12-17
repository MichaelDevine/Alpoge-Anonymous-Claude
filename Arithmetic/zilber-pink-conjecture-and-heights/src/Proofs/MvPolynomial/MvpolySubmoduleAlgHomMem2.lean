import Proofs.MvPolynomial.MvpolySubmodulePrime10
import Proofs.Finset.FinsetSumLe3
import Proofs.WittVector.WittMvpolyRingHom50

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_1093 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_mem_lem_1783 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem sum_prod_mem_of_finset_lem_43 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ submoduleDef_45 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using aux_mem_lem_1093 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self a s)) (ih fun i aux_sym_4367 => h i (Finset.mem_insert_of_mem aux_sym_4367))

theorem mem_of_mvpoly_alg_hom_lem_8 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] AuxStruct4 K dep) {ω : ι → ℝ} {M : ℝ}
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
  exact sum_prod_mem_of_finset_lem_43 _ _ _ fun i _ => by rw [map_pow]; exact aux_mem_lem_1507 (hX i) (e i)

omit [Fact p.Prime] in
theorem finsupp_eq_lem_67 (ω : ι → ℝ) (v : aux_sym_384 dep) (k : ℕ) :
    aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem aux_mem_lem_315 (ω : ι → ℝ) (l : ι) :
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
  refine (finsupp_eq_lem_67 (p := p) ω _ _).trans ?_
  simp only [aux_sym_3308, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem mem_of_mvpoly_lem_36 (ω : AuxStruct24 r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (AuxStruct24.a, i) ≤ M) (hc : ω (AuxStruct24.c, i) ≤ M) :
    aux_sym_2528 p (auxDef_3531 d r m) K (aux_sym_4367 K d r h i) ∈ submoduleDef_45 p (auxDef_3531 d r m) K ω (δ * M) := by
  refine mem_of_mvpoly_alg_hom_lem_8 ((aux_sym_2528 p (auxDef_3531 d r m) K).comp (aeval ![X (AuxStruct24.a, i), X (AuxStruct24.c, i) - X (AuxStruct24.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using aux_mem_lem_1783 ha (aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.a, i))
  · simpa using Submodule.sub_mem _ (aux_mem_lem_1783 hc (aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.c, i)))
      (aux_mem_lem_1783 ha (aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.a, i)))

theorem finset_sum_mem_lem_14 (ω : AuxStruct24 r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    aux_sym_2528 p (auxDef_3531 d r m) K (auxDef_666 K d r κ δ i) ∈ submoduleDef_45 p (auxDef_3531 d r m) K ω
      (δ * ω (AuxStruct24.c, i) + (auxDef_9664 d κ i : ℝ) * (ω (AuxStruct24.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (AuxStruct24.c, i'))) := by
  simp only [auxDef_666, map_mul, map_pow, map_prod]
  have hP := sum_prod_mem_of_finset_lem_43 (p := p) (Finset.univ.erase i) (fun i' => aux_sym_2528 p (auxDef_3531 d r m) K (X (AuxStruct24.c, i')))
    (fun i' => ω (AuxStruct24.c, i')) fun i' _ => aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.c, i')
  have := aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.c, i)) δ)
    (aux_mem_lem_1507 (aux_mem_lem_315 (p := p) (K := K) (m := m) ω (AuxStruct24.m, i)) (auxDef_9664 d κ i))) (aux_mem_lem_1507 hP (auxDef_9664 d κ i))
  convert this using 2
  ring

theorem finset_sum_lt_lem_6 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem finset_sum_eq_lem_6 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem finset_sum_le_lem_22 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem finset_sum_lt_of_mvpoly_lem (ω : AuxStruct24 r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (AuxStruct24.a, i) ≤ M) (hc : ∀ i, ω (AuxStruct24.c, i) ≤ M)
    (hE : ∀ i, ω (AuxStruct24.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (AuxStruct24.c, i') ≤ E) (j : ℕ) :
    aux_sym_2528 p (auxDef_3531 d r m) K (mvpolyProdDef_7 K d r h κ δ j) ∈ submoduleDef_45 p (auxDef_3531 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (auxDef_9664 d κ i : ℝ)) := by
  rw [mvpolyProdDef_7, map_mul, map_prod, map_prod]
  have h1 := sum_prod_mem_of_finset_lem_43 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => aux_sym_2528 p (auxDef_3531 d r m) K (aux_sym_4367 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => mem_of_mvpoly_lem_36 ω h hh i (ha i) (hc i)
  have h2 := sum_prod_mem_of_finset_lem_43 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => aux_sym_2528 p (auxDef_3531 d r m) K (auxDef_666 K d r κ δ i)) (fun i => (δ : ℝ) * M + (auxDef_9664 d κ i : ℝ) * E)
    fun i _ => aux_mem_lem_1783 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (finset_sum_mem_lem_14 ω κ δ i)
  refine aux_mem_lem_1783 (le_of_eq ?_) (aux_sym_3570 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, finset_sum_le_lem_22, ← Finset.sum_mul]
  ring

end F

theorem aux_lem_20479 : mvpolyPrimeDef_28 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 h_step_4516
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (auxDef_9664 d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (aux_sym_4202 d κ (k + 1) : ℝ) :=
    finset_sum_lt_lem_6 h_step_4516 (fun k => (aux_sym_4202 d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := finset_sum_lt_of_mvpoly_lem (p := p) (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (r := r) (m := m) (1 : AuxStruct24 r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [finset_sum_eq_lem_6 hd]; linarith) (j + 1)
    refine aux_mem_lem_1783 ?_ H
    rw [hsum]
    have h1 := finset_sum_le_lem_11 hd κ (j + 1)
    have h2 := aux_le_lem_1517 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := aux_le_lem_10192 hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * aux_sym_4202 d κ (d + 1) ≤ aux_sym_5822 d r s l m κ := by
      have aux_sym_10106 : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1)) aux_sym_10106
      unfold aux_sym_5822
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), aux_sym_4202 d κ (k + 1) ≤ aux_sym_5822 d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), aux_sym_4202 d κ (k + 1) : ℕ) : ℝ) ≤ (aux_sym_5822 d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ AuxStruct24.a) (max (τ AuxStruct24.b) (τ AuxStruct24.c)) := (hτ _).trans (le_max_left _ _)
    have H := finset_sum_lt_of_mvpoly_lem (p := p) (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ AuxStruct24.a) (max (τ AuxStruct24.b) (τ AuxStruct24.c))) (E := ((d : ℝ) - 1) * τ AuxStruct24.c + τ AuxStruct24.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [finset_sum_eq_lem_6 hd i]; linarith) (j + 1)
    refine aux_mem_lem_1783 ?_ H
    simp only [aux_sym_9676]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ AuxStruct24.a) (max (τ AuxStruct24.b) (τ AuxStruct24.c)) ≤ d * κ * max (τ AuxStruct24.a) (max (τ AuxStruct24.b) (τ AuxStruct24.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end aux_sym_5167.A
