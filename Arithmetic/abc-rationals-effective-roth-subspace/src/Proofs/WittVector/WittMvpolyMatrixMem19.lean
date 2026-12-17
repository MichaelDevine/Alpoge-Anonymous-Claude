import Proofs.WittVector.WittMvpolyMatrix74
import Proofs.WittVector.WittMvpolyAlgHom5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs5226
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aux_mem_lem_966 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤
    y) : Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y := fun _ hQ =>
    aux_mem_lem_966 hQ h

theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_mem_lem_2473 {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω x := by
  rw [← mul_one (C c : AuxStruct4 K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (aux_mem_lem_966 aux_mem_lem_2416 hx)

theorem aux_le_lem_6839 (x y : ℝ) : submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : AuxStruct4 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_of_submodule_lem_88 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (hQ : Q ∈ submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (x +
        y) := by
  have h1 : P * Q ∈ M * submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_6839 x y) h1

theorem mem_of_submodule_lem_15 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ submoduleDef_45 p dep K ω x) (hQ : Q ∈ M * submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (y +
        x) := by
  rw [mul_comm P Q]; exact mem_of_submodule_lem_88 M hQ hP

theorem mem_of_submodule_lem_86 (A B : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ A * submoduleDef_45 p dep K ω x) (hQ : Q ∈ B * submoduleDef_45 p dep K ω y) : P * Q ∈ (A *
        B) * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDef_45 p dep K ω x * (B * submoduleDef_45 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_6839 x y) h1

theorem mem_of_submodule_lem_71 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ M * submoduleDef_45 p
    dep K ω x)
    (h : x ≤ y) : P ∈ M * submoduleDef_45 p dep K ω y :=
  mem_of_submodule_lem_58 le_rfl (aux_sym_6652 h) hP

theorem mem_of_submodule_lem_53 (M : Submodule K (AuxStruct4 K dep)) {x : ℝ} (hx : 0 ≤ x) {P : AuxStruct4 K dep} (hP : P
    ∈ M) :
    P ∈ M * submoduleDef_45 p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (aux_mem_lem_966 (aux_mem_lem_2416 (p := p) (ω := ω)) hx)

theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

theorem card_prod_le_of_submodule_lem {α : Type} [DecidableEq α] (M : Submodule K (AuxStruct4 K dep)) (A : α → Submodule K
    (AuxStruct4 K dep))
    (y : α → AuxStruct4 K dep) {a b c e β : ℝ} (h_step_10953 : e + a ≤ β) (h_step_6493 : b ≤ β) (h_step_49435 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDef_45 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDef_45 p dep K ω a ⊔ M * submoduleDef_45 p dep K ω b) (hc : ∀ i, y i ∈ submoduleDef_45 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDef_45 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDef_45 p dep K ω (S.card * a) ⊔ M * submoduleDef_45 p dep K ω (S.card *
        β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact aux_mem_lem_2416
    · have h1 : (1 : AuxStruct4 K dep) ∈ (1 : Submodule K (AuxStruct4 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (aux_mem_lem_2416 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_step_34693, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => aux_mem_lem_966 (aux_sym_3570 (hA j hx) (h_step_34693 hz)) (by
        push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v aux_sym_6589 => aux_sym_3570 (h_step_34693 hu) aux_sym_6589) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + y j * aux_sym_9368 := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
        ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_88 M hy2 h_step_24964)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_15 M (hc j) hx2) (by push_cast; nlinarith)

theorem prod_mem_lem_6 {α : Type} [DecidableEq α] (M : Submodule K (AuxStruct4 K dep)) (x y : α → AuxStruct4 K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * submoduleDef_45 p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ submoduleDef_45 p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ submoduleDef_45 p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * submoduleDef_45 p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have h_step_47315 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi)) (fun i hi => hx i
        (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_15 M (hx j h_step_47315) ih') (by linarith)
    · exact mem_of_submodule_lem_71 _ (mem_of_submodule_lem_88 M (hxy j h_step_47315)
        (prod_mem_lem_31 S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem aux_mem_lem_1730 (M : Submodule K (AuxStruct4 K dep)) {x y : AuxStruct4 K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * submoduleDef_45 p dep K ω b) (hx : x ∈ submoduleDef_45 p dep K ω c) (hy : y ∈ submoduleDef_45 p dep K ω c) (n :
        ℕ) :
    x ^ n - y ^ n ∈ M * submoduleDef_45 p dep K ω (b + n * c) := by
  have key := prod_mem_lem_6 M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => mem_of_submodule_lem_71 M hxy (by linarith)) (fun _ _ => hx) (fun _ _
        => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section aux_sym_4531
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_mem_lem_20 (M : Submodule K (AuxStruct4 K dep)) (x y : Fin 2 → AuxStruct4 K dep) {b c : ℝ} (hc : 0
    ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * submoduleDef_45 p dep K ω b) (hx : ∀ j, x j ∈ submoduleDef_45 p dep K ω c)
    (hy : ∀ j, y j ∈ submoduleDef_45 p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤
        δ) :
    aeval x h - aeval y h ∈ M * submoduleDef_45 p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := prod_mem_lem_6 M (fun j => x j ^ s j) (fun j => y j ^ s j) b (fun j => (s j : ℝ)
      * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => aux_mem_lem_1730 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => aux_mem_lem_1507 (hx j) (s j))
    (fun j _ => aux_mem_lem_1507 (hy j) (s j))
  refine mem_of_submodule_lem_71 M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aeval_lem_22 {S : Type} [CommRing S] [Algebra K S] {h : MvPolynomial (Fin 2)
    K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v
        j) h = g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def mvpolyAevalDef_6 (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem alg_hom_aeval_eq_of_mvpoly_lem_5 {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2)
    K) (v : Fin 2 → S) :
    aeval v (mvpolyAevalDef_6 j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [mvpolyAevalDef_6, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem ne_zero_of_mvpoly_lem_28 (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠
    0) : mvpolyAevalDef_6 j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [alg_hom_aeval_eq_of_mvpoly_lem_5, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K) j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial
            (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem of_mvpoly_lem_167 (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous
    δ) :
    (mvpolyAevalDef_6 j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [mvpolyAevalDef_6, aeval_def]
  exact this

end aux_sym_4531

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem aux_mem_lem_2213 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    aux_sym_2528 p (fun _ : κ => n + 1) K (X l) ∈ submoduleDef_45 p (fun _ : κ => n + 1) K 1 1 := by
  simpa using AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem aux_mem_lem_552 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l :
    κ)
    (e : ℕ) : aux_sym_2528 p (fun _ : κ => n + 1) K (X l) ^ e ∈ submoduleDef_45 p (fun _ : κ => n + 1) K 1 e := by
  simpa using aux_mem_lem_1507 (aux_mem_lem_2213 (p := p) (K := K) n l) e

theorem mem_of_witt_lem_13 (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleDef_85 p _ _ 1 γ) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
        a) P ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  have hz : ∀ j, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (aux_sym_1256.aux_sym_7932 p)
      (aux_sym_10064 N q t + 1) Finset.univ) 1 (aux_sym_10064 N q t) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a j) := by
    intro j
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ => ?_
    have h1 : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
        (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_10064 N q t + 1) Finset.univ) 0 (aux_sym_10064 N q t)
        (WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
          fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact AuxNs2270.alg_hom_mem_lem_33 _
    have h2 := mem_of_finset_lem_39 (p := p) (K := aux_sym_1256.aux_sym_7932 p)
      (dep := fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (n := aux_sym_10064 N q t +
          1) Finset.univ
      (AuxNs4022.y b j, i) (aux_sym_10064 N q t)
    exact (h1.mul h2).aux_lem_439 (by simp)
  simpa using AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz (AuxNs2270.aux_mem_lem_382 hP)

theorem mem_of_witt_lem_5 (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleDef_85 p _ _ 1 γ) :
    wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a P ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 (aux_decl_672 N q d
              t + γ) :=
  aux_sym_3570 (aux_mem_lem_552 (aux_sym_10064 N q t) _ _) (mem_of_witt_lem_13 i a hP)

end aux_sym_5050

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem prod_mem_of_witt_matrix_lem_2 (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {aux_sym_9779 : ℝ} (hDs : 0 ≤ aux_sym_9779)
    (aux_sym_6640 : (d : ℝ) * auxDef_13912 N q d t ≤ aux_decl_965 N q d t u)
    (aux_sym_969 : (d : ℝ) * (aux_decl_672 N q d t + auxDef_13912 N q d t) ≤ aux_decl_965 N q d t u)
    (x r : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
    (hr1 : ∀ i, r i ∈ submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t))
    (aux_sym_4352 : ∀ i, r i ∈ submoduleDef_45 p _ _ (fun x => sumDef_52 N q d t c h' x.1) (aux_sym_3734 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_decl_26, i))
        ^ aux_decl_672 N q d t} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t))
    (hxg : ∀ i, x i ∈ submoduleDef_45 p _ _ 1 (aux_decl_672 N q d t + aux_sym_9779)) :
    ∏ i, x i ∈ (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785
        M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) *
        submoduleDef_45 p _ _ 1 (d * (aux_decl_672 N q d t + aux_sym_9779 + auxDef_13912 N q d t)) := by
  classical
  have aux_sym_4786 : (0 : ℝ) ≤ aux_decl_672 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ auxDef_13912 N q d t := Nat.cast_nonneg _
  have aux_sym_6653 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_decl_26, i)) ^ aux_decl_672 N q d t} ≤
        submoduleDef_45 p _ _ 1 (aux_decl_672 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact aux_mem_lem_552 (aux_sym_10064 N q t) _ (aux_decl_672 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
          (AuxNs4022.aux_decl_26, i)) ^ aux_decl_672 N q d t} *
        submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t : ℝ) ⊔ (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t
                u) (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q
                    d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (card_prod_le_of_submodule_lem (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (wittMatrixRingHomDef_12 p N
      q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) _ r (a := (auxDef_13912 N q d t : ℝ)) (b := (auxDef_13912 N q
          d t : ℝ)) (c := (auxDef_13912 N q d t : ℝ)) (e := (aux_decl_672 N q d t : ℝ)) (β := (aux_decl_672 N q d t : ℝ) +
              (auxDef_13912 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have aux_sym_5944 : ∏ i, r i ∈ wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t
      R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 := by
    simp only [wittMvpolySubmoduleDef_30, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => (auxDef_13912 N q d t : ℝ)) fun i _ => hr1 i) (by
        simpa using aux_sym_6640)
    · refine aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => aux_sym_3734 N q d t u h' 0 / d) fun i _ => aux_sym_4352 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (aux_sym_6652 aux_sym_6640 aux_sym_6589))
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (aux_sym_6652 aux_sym_969 aux_sym_6589))) key
  have hdiff := prod_mem_lem_6 (aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
      (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) x r 0 (fun _ => (aux_decl_672 N q d t : ℝ)
          + aux_sym_9779 + (auxDef_13912 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_of_submodule_lem_71 _ (hxr i) (by linarith)) (fun i _ => aux_mem_lem_966 (hxg i) (by
        linarith))
    (fun i _ => aux_mem_lem_966 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_of_submodule_lem_53 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Submodule.mem_sup_left aux_sym_5944)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem mvpoly_prod_mem_of_submodule_lem {AuxStruct76 : Type} (V : Submodule K (AuxStruct4 K dep)) (adm : AuxStruct76 → Prop) (ψ : Fin d → AuxStruct4 K
    dep)
    (x : Fin d → AuxStruct76 → AuxStruct4 K dep) (aux_sym_8606 : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → AuxStruct4 K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → AuxStruct76, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * submoduleDef_45 p dep K 1 δ₀)
    (aux_sym_8036 : ∃ c, adm c) (h_step_24100 : ∀ i (aux_sym_8611 : Submodule K (AuxStruct4 K dep)), (∀ c, adm c → x i c ∈ aux_sym_8611) →
      ∃ h ∈ aux_sym_8606 i, form i h ∈ aux_sym_8611 * submoduleDef_45 p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ aux_sym_8606 i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * submoduleDef_45 p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ aux_sym_8606 i) ∧
      ∀ ch : Fin d → AuxStruct76, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * submoduleDef_45 p dep K 1 (δ₀ + s.card *
            b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → AuxStruct76) → Fin d → AuxStruct4 K dep := fun ch i => if i ∈ s then form i (h
          i) else x i (ch i)
      let coef : (Fin d → AuxStruct76) → AuxStruct4 K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → AuxStruct76) (z : AuxStruct4 K dep) (g : Fin d → AuxStruct4 K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi h_step_9107
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_step_9107]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let aux_sym_8611 : Submodule K (AuxStruct4 K dep) := ⨅ (ch : Fin d → AuxStruct76) (_ : ∀ i, adm (ch i)),
        (V * submoduleDef_45 p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ aux_sym_8611 := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i (Function.update ch j
            c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨aux_sym_4852, h_step_52986, hjm⟩ := h_step_24100 j aux_sym_8611 hNN
      refine ⟨Function.update h j aux_sym_4852, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using h_step_52986
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j aux_sym_4852) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : aux_sym_8611 * submoduleDef_45 p dep K 1 b ≤
            (V * submoduleDef_45 p dep K 1 (δ₀ + (insert j s).card * b)).comap (LinearMap.mulLeft K (coef
                ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine mem_of_submodule_lem_71 _ (mem_of_submodule_lem_88 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := aux_sym_8036
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aeval_mem_lem_6 (x : Fin 2 → AuxStruct4 K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ submoduleDef_45 p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) : aeval x h ∈ submoduleDef_45 p dep K ω (δ *
        c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun j => (s j : ℝ) * c)
    fun j _ => aux_mem_lem_1507 (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aux_mem_lem_1489 [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (j :
    Fin N) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j) ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((N - 1 : ℕ) :
            ℝ) := by
  have e : aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => aux_sym_2528 p (fun _ : ι => m + 1) K (X (y b (auxDef_7887 j
          i)))).det := by
    simp only [aux_sym_7919, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : AuxStruct4 K fun _ : ι => m + 1) ∈ submoduleDef_45 p _ K 1 0 := by
    simpa using aux_mem_lem_1507 (neg_mem (aux_mem_lem_2416 (p := p) (ω := (1 : ι → ℝ)) (dep := fun _ : ι => m +
        1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) => aux_sym_2528 p (fun _ : ι => m + 1) K (X (y b (auxDef_7887 j
      i)))).det ∈
      submoduleDef_45 p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prod_mem_lem_31 (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        aux_sym_2528 p (fun _ : ι => m + 1) K (X (y b (auxDef_7887 j i)))) (s i) i) (fun _ => 1)
      (fun i _ => aux_mem_lem_2213 (p := p) (K := K) m _)
    simpa using this
  simpa using aux_sym_3570 h1 h2

end pair

end aux_sym_4781.AuxNs4098.AuxNs5226
