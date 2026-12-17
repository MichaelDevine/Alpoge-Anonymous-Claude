import Proofs.MvPolynomial.MvpolySubmodulePrime19

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs4818
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem aux_sym_3449 {Q : AuxStruct4 K dep} {a b : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K ω a) (h : a ≤ b) :
    Q ∈ submoduleDef_45 p dep K ω b :=
  aux_sym_6919.2 fun x hx => (aux_sym_6919.1 hQ x hx).trans h

theorem aux_mem_lem_1404 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, map_zero]

theorem aux_mem_lem_748 {Q : AuxStruct4 K dep} {a : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K ω a) (n : ℕ) :
    Q ^ n ∈ submoduleDef_45 p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_mem_lem_1404
  | succ n ih =>
    rw [pow_succ]
    exact aux_sym_3449 (aux_sym_3570 ih hQ) (le_of_eq (by push_cast; ring))

theorem prod_mem_lem_31 {ι : Type} (s : Finset ι) (f : ι → AuxStruct4 K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (a i)) : ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact aux_mem_lem_1404
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_lem_6 {τ : Type} (y : τ → AuxStruct4 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ submoduleDef_45 p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ submoduleDef_45 p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ submoduleDef_45 p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    prod_mem_lem_31 _ _ _ fun i _ => aux_mem_lem_748 (hy i) (a i)
  refine Submodule.smul_mem _ _ (aux_sym_3449 hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h_step_48525 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h_step_48525 hw

end degrees

section aux_sym_6286
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem aux_mem_lem_2213 (l : σ) :
    aux_sym_2528 p (fun _ : σ => m + 1) K (X l) ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : aux_sym_2528 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [aux_sym_2528, aeval_X, ← X_pow_eq_monomial]
    simp only [aux_sym_3790, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine aux_sym_6919.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : aux_sym_384 (fun _ : σ => m + 1) => ω v.1.1 * aux_sym_3308 p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem aeval_eq_lem_115 :
    aux_sym_2528 p (fun _ : σ => m + 1) K = aeval fun l => aux_sym_2528 p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem aux_lem_7092 (c : K) : aux_sym_2528 p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (aux_sym_2528 p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem aux_mem_lem_212 {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    aux_sym_2528 p (fun _ : σ => m + 1) K f ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [aeval_eq_lem_115]
  exact aeval_mem_lem_6 _ hw (fun v => aux_sym_3449 (aux_mem_lem_2213 v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem mvpoly_mem_lem_38 {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    aux_sym_2528 p (fun _ : σ => m + 1) K (rename f P) ∈
      submoduleDef_45 p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [aeval_eq_lem_115, aeval_rename]
  exact aeval_mem_lem_6 _ hw (fun v => aux_sym_3449 (aux_mem_lem_2213 (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem mem_of_mvpoly_lem_97 (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    aux_sym_2528 p (fun _ : σ => m + 1) K f ∈ submoduleDef_45 p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine aux_sym_3449 (aux_mem_lem_212 zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end aux_sym_6286

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n}

theorem le_of_submodule_lem_48 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem mem_of_submodule_lem_63 {j : ℕ} {x : AuxStruct4 K fun _ : ι => n} (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U j) *
      submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem mem_of_submodule_lem_62 {d aux_sym_2730 : ℕ} (F : ℕ → AuxStruct4 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * aux_sym_2730 ≤ k)
    (h0 : F 0 ∈
      (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔
      Submodule.span K {F j}) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (aux_sym_8921 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ aux_sym_5167.null p K n k rr τ γ U (d + 1) := by
  have h_step_3248 : (aux_sym_2730 : ℝ) ≤ k := by exact_mod_cast (by omega : aux_sym_2730 ≤ k)
  have h2 : (aux_sym_2730 : ℝ) + aux_sym_2730 ≤ k := by exact_mod_cast (by omega : aux_sym_2730 + aux_sym_2730 ≤ k)
  have hD : submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤ submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => aux_sym_3449 hx h_step_3248
  have h_step_3639 : submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤
      submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => aux_sym_3449 (aux_sym_3570 hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_step_4516
      obtain ⟨aux_sym_1538, aux_sym_5488⟩ := aux_sym_8921 (j + 1) (by omega) h_step_4516
      refine mem_of_submodule_lem_63 aux_sym_1538 aux_sym_5488 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : aux_sym_8787 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : aux_sym_5167.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1)) *
            submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) *
                submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ)
              ≤ (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) *
                  submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) :=
                le_of_submodule_lem_48 hs0 le_rfl
            _ = (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) *
                  (submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := le_of_submodule_lem_48 (sup_le hC hB) h_step_3639
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔
                aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact le_of_submodule_lem_48 hs1 hD
      have aux_sym_3246 : (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ Submodule.span K {F j}) *
          submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1)) *
            submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (le_of_submodule_lem_48 hA hD) (le_of_submodule_lem_48 hB hD)) hF
      exact aux_sym_3246 (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end aux_sym_4781.AuxNs4098.AuxNs4818
