module
public import Proofs.MvPolynomial.Mvpoly11
public import Proofs.WittVector.WittMvpolyAlgHom12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs1623

section aux_sym_2811
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aux_sym_3449 {x y : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDef_45 p dep K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2416 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_le_lem_786 (x y : ℝ) : submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

theorem mem_of_submodule_lem_58 {M M' N N' : Submodule K (AuxStruct4 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : AuxStruct4 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem aux_sym_6652 {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y := fun _ hQ => aux_sym_3449 hQ h

theorem mem_of_submodule_lem_88 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ M * submoduleDef_45 p dep K ω x) (hQ : Q ∈ submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_786 x y) h1

theorem mem_of_submodule_lem_15 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ submoduleDef_45 p dep K ω x) (hQ : Q ∈ M * submoduleDef_45 p dep K ω y) : P * Q ∈ M * submoduleDef_45 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mem_of_submodule_lem_88 M hQ hP

theorem mem_of_submodule_lem_86 (A B : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P Q : AuxStruct4 K dep}
    (hP : P ∈ A * submoduleDef_45 p dep K ω x) (hQ : Q ∈ B * submoduleDef_45 p dep K ω y) : P * Q ∈ (A * B) * submoduleDef_45 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDef_45 p dep K ω x * (B * submoduleDef_45 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_786 x y) h1

theorem mem_of_submodule_lem_27 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ M * submoduleDef_45 p dep K ω x)
    (h : x ≤ y) : P ∈ M * submoduleDef_45 p dep K ω y :=
  mem_of_submodule_lem_58 le_rfl (aux_sym_6652 h) hP

theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem card_prod_le_of_submodule_lem_2 {α : Type} [DecidableEq α] (M : Submodule K (AuxStruct4 K dep)) (A : α → Submodule K (AuxStruct4 K dep))
    (y : α → AuxStruct4 K dep) {a b c e β : ℝ} (h_step_10953 : e + a ≤ β) (h_step_6493 : b ≤ β) (h_step_49435 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDef_45 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDef_45 p dep K ω a ⊔ M * submoduleDef_45 p dep K ω b) (hc : ∀ i, y i ∈ submoduleDef_45 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDef_45 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDef_45 p dep K ω (S.card * a) ⊔ M * submoduleDef_45 p dep K ω (S.card * β) := by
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => aux_sym_3449 (aux_sym_3570 (hA j hx) (h_step_34693 hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v aux_sym_6589 => aux_sym_3570 (h_step_34693 hu) aux_sym_6589) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + y j * aux_sym_9368 := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_88 M hy2 h_step_24964)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_15 M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_eq_lem_118 (U : Fin 2 → AuxStruct4 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem aux_le_lem_2215 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_lem_6 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → AuxStruct4 K dep) (hU : ∀ i, U i ∈ submoduleDef_45 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ submoduleDef_45 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_eq_lem_118]
  refine Submodule.smul_mem _ _ (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (hU 0) _) (aux_mem_lem_1507 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast aux_le_lem_2215 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end aux_sym_2811

theorem aux_sym_4266 {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem mem_of_submodule_alg_hom_lem_4 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_mem_lem_2213 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X y) ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def submoduleDef_68 (r m k G : ℕ) (c γ : ℝ) (τ : AuxNs4792 r → ℝ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    Set (AuxStruct4 K (auxDef_994 r m)) :=
  {Q | Q ∈ (Submodule.span K {auxDef_8307 p K r m AuxNs4792.lead ^ G} ⊔ submoduleDef_98 p K r m k ρ) *
      submoduleDef_45 p (auxDef_994 r m) K 1 c ∧ Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 c ∧ Q ∈ submoduleDef_45 p (auxDef_994 r m) K τ γ}

theorem submodule_mem_of_witt_mvpoly_lem {r m k G g : ℕ} {c γ κ : ℝ} {τ : AuxNs4792 r → ℝ}
    {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)} {y β : AuxStruct4 K (auxDef_994 r m)}
    (hβ : β ∈ submoduleDef_45 p (auxDef_994 r m) K 1 1) {n : ℕ} (aux_sym_3628 A : Fin n → AuxStruct4 K (auxDef_994 r m))
    (h1 : y - ∑ j, β ^ g * aux_sym_3628 j * A j ∈ submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 c)
    (h2 : ∀ j, A j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 κ ∧ aux_sym_3628 j ∈ submoduleDef_68 p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (submoduleDef_68 p K r m k G c γ τ ρ) * submoduleDef_45 p (auxDef_994 r m) K 1 (g + κ) ⊔
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * aux_sym_3628 j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * aux_sym_3628 j * A j = aux_sym_3628 j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hβ g) (h2 j).1) (by simp))

theorem aeval_mem_of_mvpoly_lem_24 {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] f) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 ((δ : ℝ) * 1) := by
  rw [aux_sym_4266]
  refine aeval_mem_lem_6 zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact aux_mem_lem_2213 m AuxNs4792.aux_sym_1845
  · exact aux_mem_lem_2213 m AuxNs4792.aux_decl_84

theorem aeval_of_mvpoly_lem_9 (h_step_50783 : AuxNs6052) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    auxDef_2077 p K d r m i (auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ A *
        aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (h i))) =
      aux_sym_2528 p (auxDef_654 d r m) K (mvpolyDef_316 K d r A h i) := by
  have e1 : auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ A * aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (h i)) =
      aux_sym_2528 p (auxDef_994 r m) K (X AuxNs4792.aux_sym_1845 ^ A * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (h_step_50783 p K d r m 0 (fun _ _ => 0) i).2.1, mvpolyDef_316, aux_sym_4367, map_mul, map_pow, rename_X,
    aux_sym_4266]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end aux_sym_5050

section matrix_trace_eq_zero_of_intermediate_field_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_le_lem_5364 (h_step_50783 : AuxNs6052) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (submoduleDef_45 p (auxDef_994 r m) K 1 x).map (auxDef_2077 p K d r m i).toLinearMap ≤ submoduleDef_45 p (auxDef_654 d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_step_50783 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem submodule_mem_of_witt_mvpoly_lem_4 (h_step_50783 : AuxNs6052) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (i : Fin d) (S : Set (AuxStruct4 K (auxDef_994 r m))) (a b : ℝ) {x : AuxStruct4 K (auxDef_994 r m)}
    (hx : x ∈ Submodule.span K S * submoduleDef_45 p (auxDef_994 r m) K 1 a ⊔ submoduleDef_98 p K r m k (ρ i) * submoduleDef_45 p (auxDef_994 r m) K 1 b) :
    auxDef_2077 p K d r m i x ∈ Submodule.span K ((auxDef_2077 p K d r m i).toLinearMap '' S) * submoduleDef_45 p (auxDef_654 d r m) K 1 a ⊔
      submoduleDef_59 p K d r m k ρ * submoduleDef_45 p (auxDef_654 d r m) K 1 b := by
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := mem_of_submodule_alg_hom_lem_4 (auxDef_2077 p K d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_5364 h_step_50783 d r m i a) this
  · exact mem_of_submodule_lem_58 (h_step_50783 p K d r m k ρ i).1 (aux_le_lem_5364 h_step_50783 d r m i b) (mem_of_submodule_alg_hom_lem_4 _ aux_sym_6589)

theorem submodule_mem_of_witt_mvpoly_lem_2 (h_step_50783 : AuxNs6052) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : AuxStruct4 K (auxDef_994 r m)}
    (hQ : Q ∈ (Submodule.span K {auxDef_8307 p K r m AuxNs4792.lead ^ G} ⊔ submoduleDef_98 p K r m k (ρ i)) *
      submoduleDef_45 p (auxDef_994 r m) K 1 x) :
    auxDef_2077 p K d r m i Q ∈ (Submodule.span K {aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.lead, i)) ^ G} ⊔
      submoduleDef_59 p K d r m k ρ) * submoduleDef_45 p (auxDef_654 d r m) K 1 x := by
  refine mem_of_submodule_lem_58 ?_ (aux_le_lem_5364 h_step_50783 d r m i x) (mem_of_submodule_alg_hom_lem_4 (auxDef_2077 p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_step_50783 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, auxDef_8307, (h_step_50783 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem mem_of_submodule_lem_63 {ι κ φ : Type} {n k : ℕ} {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} {j : ℕ} {x : AuxStruct4 K fun _ : ι => n}
    (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U j) *
      submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem prod_mem_of_witt_mvpoly_lem {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (τ : AuxNs4792 r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → AuxStruct4 K (auxDef_654 d r m))
    (hg : ∀ i, g i ∈ submoduleDef_45 p (auxDef_654 d r m) K 1 c ∧ g i ∈ submoduleDef_45 p (auxDef_654 d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.lead, i)) ^ E 0} ⊔ submoduleDef_59 p K d r m k ρ) *
        submoduleDef_45 p (auxDef_654 d r m) K 1 c) :
    ∏ i, g i ∈ wittMvpolySubmoduleDef_25 p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.lead, i)) ^ E 0} ≤
      submoduleDef_45 p (auxDef_654 d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (aux_sym_3449 (aux_mem_lem_1507 (aux_mem_lem_2213 m (AuxNs4792.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.lead, i)) ^ E 0} *
        submoduleDef_45 p (auxDef_654 d r m) K 1 c ⊔ submoduleDef_59 p K d r m k ρ * submoduleDef_45 p (auxDef_654 d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_59 p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, aux_sym_2528 p (auxDef_654 d r m) K (X (AuxNs4792.lead, i)) ^ E 0 =
      (∏ i, aux_sym_2528 p (auxDef_654 d r m) K (X (aux_sym_195 r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_of_submodule_lem_63 (j := 0) ?_ ?_ fun f => ?_
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg aux_sym_6653 hG]
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_of_submodule_lem_58 ?_ (aux_sym_6652 (by nlinarith [mul_nonneg aux_sym_6653 hG])) hu)
      (mem_of_submodule_lem_58 (le_sup_right.trans le_sup_left) (aux_sym_6652 (by linarith)) aux_sym_6589)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end matrix_trace_eq_zero_of_intermediate_field_lem

theorem aux_le_lem_6101 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * aux_decl_644 1 q r s l m κ ≤ aux_decl_644 d q r s l m κ ∧
    2 * auxDef_2477 q r s l m κ + auxDef_7454 r s l m + κ + auxDef_10147 q s l m ≤ aux_decl_644 1 q r s l m κ / 2 ∧
    auxDef_11499 s l m + 2 * auxDef_2477 q r s l m κ ≤ aux_decl_644 1 q r s l m κ := by
  have hB : auxDef_4798 1 q s l m κ (1 + 1) ≤ auxDef_4798 d q s l m κ (d + 1) := by
    simp only [auxDef_4798]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ auxDef_4798 1 q s l m κ (1 + 1) := by
    simp only [auxDef_4798, auxDef_9390]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : auxDef_11499 s l m ≤ auxDef_10147 q s l m := by
    unfold auxDef_10147 auxDef_2895; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_29826 : auxDef_7454 r s l m ≤ r * auxDef_12073 s l m := by
    have h1 : auxDef_7454 r s l m ≤ r * (aux_sym_4230 m * l) := by
      unfold auxDef_7454
      calc aux_sym_4230 m * ((r - 1) * l - (s + 1) * r) ≤ aux_sym_4230 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (aux_sym_4230 m * l) := by ring
    have h2 : aux_sym_4230 m * l ≤ auxDef_12073 s l m := by
      unfold auxDef_12073 auxDef_79
      have e : 2 * aux_sym_4230 m * (l + s) = aux_sym_4230 m * l + (aux_sym_4230 m * l + 2 * aux_sym_4230 m * s) := by ring
      calc aux_sym_4230 m * l ≤ 2 * aux_sym_4230 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * aux_sym_4230 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) with hX₁
  have h_step_45546 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_step_29513 : auxDef_7454 r s l m ≤ r ^ 4 * X₁ := h_step_29826.trans (Nat.mul_le_mul h_step_45546 (by omega))
  have h_step_52942 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_8840 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : aux_decl_644 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [aux_decl_644, hX₁]; ring
  have hSd : aux_decl_644 d q r s l m κ = 100 * d * q * r ^ 4 *
      (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold auxDef_2477; rw [hS1]; omega
  · unfold auxDef_2477; rw [hS1]; omega

end AuxNs1623

open AuxNs1623 in
theorem aux_lem_15182 : AuxNs1623 := by
  intro _ _ _ _ _ _ _ _ h_step_17529 h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_50783 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, aux_sym_6639⟩ := aux_le_lem_6101 (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have aux_sym_6640 : aux_decl_644 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.aux_decl_31 r (auxDef_2895 q m)
  set c : ℝ := 2 * (auxDef_2477 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta
  let y : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m) := fun i => auxDef_8307 p _ r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
    aux_sym_2528 p (auxDef_994 r m) _ (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (h i))
  let S : Fin d → Set (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) := fun i =>
    submoduleDef_68 p (aux_sym_1256.aux_sym_7932 p) r m k (auxDef_11499 s l m) c γ₀ τ (ρ i)
  have aux_sym_3753 : ∀ i, y i ∈ Submodule.span _ (S i) * submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_7454 r s l m + (κ : ℝ)) ⊔
      submoduleDef_98 p _ r m k (ρ i) * submoduleDef_45 p (auxDef_994 r m) _ 1 c := by
    intro i
    obtain ⟨n, aux_sym_3628, A, h1, h2⟩ := h_step_17529 h_step_37681 h_step_39765 h_step_33449 h_step_22260 q s l m κ r k hq hr hl aux_sym_6640 p (aux_sym_1256.aux_sym_7932 p) (L.lead i)
      (L.root i) (L.witt_fld i 0) (L.witt_fld i 1) (L.witt_fld i 2) (L.aux_sym_10551 i) (L.coeff_fld_2 i)
      (L.aux_sym_6100 i 0) (L.aux_sym_6100 i 1) (L.aux_sym_6100 i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact submodule_mem_of_witt_mvpoly_lem (aux_mem_lem_2213 m AuxNs4792.beta) aux_sym_3628 A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have aux_sym_8921 : ∀ i, y i ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_10147 q s l m + (κ : ℝ)) := by
    intro i
    refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 m AuxNs4792.aux_sym_1845) _)
      (aeval_mem_of_mvpoly_lem_24 (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have h_step_17527 : ∀ i, auxDef_2077 p _ d r m i (y i) ∈
      Submodule.span _ ((auxDef_2077 p _ d r m i).toLinearMap '' S i) *
        submoduleDef_45 p (auxDef_654 d r m) _ 1 (auxDef_7454 r s l m + (κ : ℝ)) ⊔
      submoduleDef_59 p _ d r m k ρ * submoduleDef_45 p (auxDef_654 d r m) _ 1 c := fun i =>
    submodule_mem_of_witt_mvpoly_lem_4 h_step_50783 d r m k ρ i (S i) _ _ (aux_sym_3753 i)
  have hF : aux_sym_2528 p (auxDef_654 d r m) _ (mvpolyProdDef_7 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ 0) =
      ∏ i, auxDef_2077 p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => aeval_of_mvpoly_lem_9 h_step_50783 d r m (auxDef_10147 q s l m) h i, ← map_prod]
    congr 1
    simp [mvpolyProdDef_7]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ auxDef_7454 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDef_10147 q s l m := Nat.cast_nonneg _
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_51209 : ∀ i, Submodule.span (aux_sym_1256.aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' S i) ≤
      submoduleDef_45 p (auxDef_654 d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_step_50783 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_59 p _ d r m k ρ)
    (fun i => Submodule.span (aux_sym_1256.aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' S i))
    (fun i => auxDef_2077 p _ d r m i (y i)) (β := c + auxDef_7454 r s l m + κ + auxDef_10147 q s l m)
    (by linarith) (by linarith) (by linarith) h_step_51209 h_step_17527
    (fun i => (h_step_50783 p _ d r m k ρ i).2.2 1 _ _ (aux_sym_8921 i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have aux_sym_6767 : ∏ i, Submodule.span (aux_sym_1256.aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' S i) ≤
      wittMvpolySubmoduleDef_25 p (aux_sym_1256.aux_sym_7932 p) d r m k ρ τ (auxDef_13068 d q r s l m κ τ) (auxDef_4798 d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (auxDef_11499 s l m + 2 * auxDef_2477 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d aux_sym_6639).trans (hS.trans hk)
    refine prod_mem_of_witt_mvpoly_lem ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((auxDef_11499 s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, h_step_47964⟩ := hg (Finset.mem_univ i)
      rw [← h_step_47964]
      exact ⟨(h_step_50783 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (h_step_50783 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        submodule_mem_of_witt_mvpoly_lem_2 h_step_50783 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * auxDef_2477 q r s l m κ + auxDef_7454 r s l m + κ + auxDef_10147 q s l m) ≤ aux_decl_644 d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + auxDef_7454 r s l m + κ + auxDef_10147 q s l m) ≤ ((aux_decl_644 d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (mem_of_submodule_lem_58 (aux_sym_6767.trans le_sup_left) (aux_sym_6652 ?_) hu)
    (mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 hR) aux_sym_6589)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653) hR

end aux_sym_5167.AuxNs477.aux_sym_9507
