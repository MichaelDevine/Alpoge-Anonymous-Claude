import Proofs.MvPolynomial.MvpolySubmodulePrime10
import Proofs.WittVector.WittMvpolyAlgHom12

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

namespace MvpolyPrimeNs

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem sum_eq_lem_382 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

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

theorem mem_of_submodule_lem_27 (M : Submodule K (AuxStruct4 K dep)) {x y : ℝ} {P : AuxStruct4 K dep} (hP : P ∈ M * submoduleDef_45 p dep K ω x) (h : x ≤ y) :
    P ∈ M * submoduleDef_45 p dep K ω y :=
  mem_of_submodule_lem_58 le_rfl (aux_sym_6652 h) hP

theorem mem_of_submodule_lem_94 (M : Submodule K (AuxStruct4 K dep)) {P : AuxStruct4 K dep} (hP : P ∈ M) : P ∈ M * submoduleDef_45 p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (aux_mem_lem_2416 (p := p) (ω := ω))

theorem prod_mem_lem_31 {α : Type} (S : Finset α) (f : α → AuxStruct4 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_sym_3570 (h j (Finset.mem_insert_self _ _)) (ih fun i aux_sym_4367 => h i (Finset.mem_insert_of_mem aux_sym_4367))

end gen

section aux_sym_10162
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => aux_sym_3449 (aux_sym_3570 (hA j hx) (h_step_34693 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, aux_sym_9368, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨aux_sym_2778, hy1, y2, hy2, h_step_17688⟩ := Submodule.mem_sup.1 (hy j)
    have h_step_24964 : x1 ∈ submoduleDef_45 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v aux_sym_6589 => aux_sym_3570 (h_step_34693 hu) aux_sym_6589) hx1
    have e1 : y j * (x1 + aux_sym_9368) = aux_sym_2778 * x1 + y2 * x1 + y j * aux_sym_9368 := by rw [← h_step_17688]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_86 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_of_submodule_lem_27 _ (mem_of_submodule_lem_88 M hy2 h_step_24964) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_step_10953 hn])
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
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_eq_lem_118]
  refine Submodule.smul_mem _ _ (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (hU 0) _) (aux_mem_lem_1507 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast aux_le_lem_2215 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aux_mem_lem_1730 (M : Submodule K (AuxStruct4 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : AuxStruct4 K dep}
    (hu : u ∈ submoduleDef_45 p dep K ω e) (hu' : u' ∈ submoduleDef_45 p dep K ω e) (hd : u - u' ∈ M * submoduleDef_45 p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * submoduleDef_45 p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ submoduleDef_45 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i aux_sym_4367 => aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hu i) (aux_mem_lem_1507 hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 aux_sym_4367
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mem_of_submodule_lem_88 M hd hs

theorem aeval_mem_lem_20 (M : Submodule K (AuxStruct4 K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → AuxStruct4 K dep)
    (hU : ∀ i, U i ∈ submoduleDef_45 p dep K ω e) (hU' : ∀ i, U' i ∈ submoduleDef_45 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * submoduleDef_45 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * submoduleDef_45 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_eq_lem_118, aeval_eq_lem_118, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast aux_le_lem_2215 hh hs
  refine add_mem (mem_of_submodule_lem_27 M (mem_of_submodule_lem_88 M (aux_mem_lem_1730 M he (hU 0) (hU' 0) (hd 0) _) (aux_mem_lem_1507 (hU 1) _)) ?_)
    (mem_of_submodule_lem_27 M (mem_of_submodule_lem_15 M (aux_mem_lem_1507 (hU' 0) _) (aux_mem_lem_1730 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end aux_sym_10162

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mem_of_mvpoly_lem_95 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 δ :=
  AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 h0 hf)

theorem aux_sym_4266 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem witt_coeff_eq_lem_3 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem coeff_eq_lem_20 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : aux_sym_3628 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_eq_lem_139 {r m : ℕ} (l : AuxStruct24 r) : aux_sym_2528 p (auxDef_994 r m) K (X l) = (aux_sym_3790 p (auxDef_994 r m) K l).coeff 0 ^ p ^ m := by
  rw [aux_sym_2528, aeval_X]
  show (aux_sym_3790 p (auxDef_994 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def mvpolyDef_96 (r : ℕ) : Fin 2 → MvPolynomial (AuxStruct24 r) K := ![X AuxStruct24.a, X AuxStruct24.c - X AuxStruct24.a]
variable (K) in
def mvpolyDef_241 (r : ℕ) : Fin 2 → MvPolynomial (AuxStruct24 r) K := ![X AuxStruct24.aux_decl_274 ^ r * X AuxStruct24.aux_decl_275, X AuxStruct24.aux_sym_246 ^ r * X AuxStruct24.aux_sym_3389]

theorem aeval_eq_of_mvpoly_lem_76 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (auxDef_2553 2 (m + 1)) (auxDef_6950 p K r m) (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K h) = aux_sym_2528 p (auxDef_994 r m) K (aeval (mvpolyDef_241 K r) h) := by
  have key : (ev K (auxDef_2553 2 (m + 1)) (auxDef_6950 p K r m)).comp (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K) =
      (aux_sym_2528 p (auxDef_994 r m) K).comp (aeval (mvpolyDef_241 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, coeff_eq_lem_20]
    fin_cases i
    · simp only [auxDef_6950, mvpolyDef_241, Fin.zero_eta, Matrix.cons_val_zero]
      rw [witt_coeff_eq_lem_3, map_mul, map_pow, ← witt_coeff_eq_lem_3, ← witt_coeff_eq_lem_3, map_mul, map_pow, coeff_eq_lem_139, coeff_eq_lem_139]
      ring
    · simp only [auxDef_6950, mvpolyDef_241, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [witt_coeff_eq_lem_3, map_mul, map_pow, ← witt_coeff_eq_lem_3, ← witt_coeff_eq_lem_3, map_mul, map_pow, coeff_eq_lem_139, coeff_eq_lem_139]
      ring
  exact DFunLike.congr_fun key h

theorem mvpoly_eq_lem_137 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (AuxStruct24 r) K) = mvpolyDef_96 K r 0 - mvpolyDef_241 K r 0 := by
  simp [rel, mvpolyDef_96, mvpolyDef_241]

theorem mvpoly_eq_lem_106 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (AuxStruct24 r) K) = mvpolyDef_96 K r 1 - mvpolyDef_241 K r 1 := by
  simp [rel, mvpolyDef_96, mvpolyDef_241]
  ring

theorem aeval_eq_of_mvpoly_lem_151 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    aux_sym_4367 K d r h i = rename (fun y => (y, i)) (aeval (mvpolyDef_96 K r) h) := by
  rw [aux_sym_4266, aux_sym_4367]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [mvpolyDef_96]

theorem aux_lem_18225 {r : ℕ} (j : Fin 2) : (mvpolyDef_96 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem aux_lem_31848 {r : ℕ} (j : Fin 2) : (mvpolyDef_241 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem aux_mem_lem_2089 {r m : ℕ} (j : Fin 2) : aux_sym_2528 p (auxDef_994 r m) K (mvpolyDef_96 K r j) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 1 := by
  simpa using mem_of_mvpoly_lem_95 (p := p) (dep := auxDef_994 r m) (fun _ => Nat.le_add_left 1 m) (aux_lem_18225 (K := K) (r := r) j)

theorem aux_mem_lem_2488 {r m : ℕ} (j : Fin 2) : aux_sym_2528 p (auxDef_994 r m) K (mvpolyDef_241 K r j) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 ((r : ℝ) + 1) := by
  simpa using mem_of_mvpoly_lem_95 (p := p) (dep := auxDef_994 r m) (fun _ => Nat.le_add_left 1 m) (aux_lem_31848 (K := K) (r := r) j)

end copy

section aux_sym_1352
variable {p : ℕ} [Fact p.Prime]

theorem aeval_mem_of_mvpoly_lem_19 (hR : AuxNs4567) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h) - aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_241 _ r) h) ∈
      submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k * submoduleDef_45 p (auxDef_994 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [aux_sym_4266, aux_sym_4266]
  refine aeval_mem_lem_20 _ (by positivity) _ _ (fun i => aux_sym_3449 (aux_mem_lem_2089 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => aux_mem_lem_2488 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show mvpolyDef_96 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r ((fun i => i) ⟨0, by omega⟩) - mvpolyDef_241 _ r ((fun i => i) ⟨0, by omega⟩) =
      mvpolyDef_96 _ r 0 - mvpolyDef_241 _ r 0 from rfl, ← mvpoly_eq_lem_137]
    exact mem_of_submodule_lem_94 _ (hR p r m k 2 hk)
  · rw [show mvpolyDef_96 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r ((fun i => i) ⟨1, by omega⟩) - mvpolyDef_241 _ r ((fun i => i) ⟨1, by omega⟩) =
      mvpolyDef_96 _ r 1 - mvpolyDef_241 _ r 1 from rfl, ← mvpoly_eq_lem_106, map_add]
    exact mem_of_submodule_lem_94 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end aux_sym_1352

section aux_mem_lem_2132
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem aux_mem_lem_2132 {Q : AuxStruct4 K (auxDef_994 r m)} (ω : AuxStruct24 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_275}) A) (h2 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_sym_3389}) A)
    (h3 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_274}) B) (h4 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_sym_246}) B)
    (h5 : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) 0) :
    Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω (ω AuxStruct24.aux_decl_275 * A + ω AuxStruct24.aux_sym_3389 * A + ω AuxStruct24.aux_decl_274 * B + ω AuxStruct24.aux_sym_246 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω AuxStruct24.aux_decl_275 * aux_sym_5845 {AuxStruct24.aux_decl_275} x + ω AuxStruct24.aux_sym_3389 * aux_sym_5845 {AuxStruct24.aux_sym_3389} x + ω AuxStruct24.aux_decl_274 * aux_sym_5845 {AuxStruct24.aux_decl_274} x +
      ω AuxStruct24.aux_sym_246 * aux_sym_5845 {AuxStruct24.aux_sym_246} x + (∑ y, ω y) * aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω AuxStruct24.aux_decl_275) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_decl_275} x)
    have aux_sym_6544 := mul_nonneg (hω AuxStruct24.aux_sym_3389) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_sym_3389} x)
    have aux_sym_1186 := mul_nonneg (hω AuxStruct24.aux_decl_274) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_decl_274} x)
    have aux_sym_9071 := mul_nonneg (hω AuxStruct24.aux_sym_246) (AuxNs2270.aux_le_lem_303 {AuxStruct24.aux_sym_246} x)
    have aux_sym_9878 := mul_nonneg hS (AuxNs2270.aux_le_lem_303 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x)
    by_cases hx : x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246} : Finset (AuxStruct24 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : aux_sym_5845 {AuxStruct24.aux_decl_275} (AuxStruct24.aux_decl_275 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at n1 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_sym_3389} (AuxStruct24.aux_sym_3389 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_6544 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_decl_274} (AuxStruct24.aux_decl_274 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_1186 ⊢; linarith
      · have : aux_sym_5845 {AuxStruct24.aux_sym_246} (AuxStruct24.aux_sym_246 : AuxStruct24 r) = 1 := by simp [aux_sym_5845]
        rw [this] at aux_sym_9071 ⊢; linarith
    · have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x = 1 := by
        show (if x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ : Finset (AuxStruct24 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at aux_sym_9878 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine aux_sym_6919.2 fun a ha => ?_
  have e : aux_sym_377 p (fun x => ω AuxStruct24.aux_decl_275 * aux_sym_5845 {AuxStruct24.aux_decl_275} x + ω AuxStruct24.aux_sym_3389 * aux_sym_5845 {AuxStruct24.aux_sym_3389} x + ω AuxStruct24.aux_decl_274 * aux_sym_5845 {AuxStruct24.aux_decl_274} x +
      ω AuxStruct24.aux_sym_246 * aux_sym_5845 {AuxStruct24.aux_sym_246} x + (∑ y, ω y) * aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) x) a =
      ω AuxStruct24.aux_decl_275 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_275}) a + ω AuxStruct24.aux_sym_3389 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_sym_3389}) a + ω AuxStruct24.aux_decl_274 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_274}) a +
      ω AuxStruct24.aux_sym_246 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_sym_246}) a + (∑ y, ω y) * aux_sym_377 p (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) a := by
    simp only [sum_eq_lem_382, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have aux_sym_5336 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h1 a ha) (hω AuxStruct24.aux_decl_275)
  have aux_sym_5555 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h2 a ha) (hω AuxStruct24.aux_sym_3389)
  have aux_sym_3657 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h3 a ha) (hω AuxStruct24.aux_decl_274)
  have aux_sym_9236 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h4 a ha) (hω AuxStruct24.aux_sym_246)
  have aux_sym_4183 := mul_le_mul_of_nonneg_left (aux_sym_6919.1 h5 a ha) hS
  have := aux_lem_31732 (p := p) hle a
  rw [e] at this
  linarith

end aux_mem_lem_2132

theorem aux_le_lem_3530 {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (aux_sym_4230 m * (l + s)) + 2 * (aux_sym_4230 m * (l + 2 * s * r)) ≤ auxDef_13374 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : aux_sym_4230 m * (l + 2 * s * r) ≤ aux_sym_4230 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (aux_sym_4230 m * (l + s)) + 2 * (aux_sym_4230 m * (l + 2 * s * r))
      ≤ 2 * (aux_sym_4230 m * (l + s)) + 2 * (aux_sym_4230 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (aux_sym_4230 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (aux_sym_4230 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = auxDef_13374 r s l m := by unfold auxDef_13374; ring

def auxDef_4202 (r s l m : ℕ) (τ : AuxStruct24 r → ℝ) : ℝ :=
  τ AuxStruct24.aux_decl_275 * ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) + τ AuxStruct24.aux_sym_3389 * ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) +
    τ AuxStruct24.aux_decl_274 * ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) + τ AuxStruct24.aux_sym_246 * ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ)

def submoduleDef_68 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : AuxStruct24 r → ℝ) : Set (AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) :=
  {Q | Q ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {auxDef_8307 p _ r m AuxStruct24.aux_sym_18 ^ (aux_sym_4230 m * (l - (2 * s + 1)))} ⊔
      submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) * submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_13374 r s l m) ∧
    Q ∈ submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_13374 r s l m) ∧ Q ∈ submoduleDef_45 p (auxDef_994 r m) _ τ (auxDef_4202 r s l m τ)}

section h_step_31380
variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_32182 (r m : ℕ) (j : Fin 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (auxDef_6950 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m j) := by
  have hu : ∀ y : AuxStruct24 r, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y) := fun y =>
    (mem_of_finset_lem_39 (n := m + 1) Finset.univ y m).aux_lem_439 (by simp)
  fin_cases j
  · exact (((hu AuxStruct24.aux_decl_274).pow r).mul (hu AuxStruct24.aux_decl_275)).aux_lem_439 (by push_cast; ring)
  · exact (((hu AuxStruct24.aux_sym_246).pow r).mul (hu AuxStruct24.aux_sym_3389)).aux_lem_439 (by push_cast; ring)

theorem submodule_mem_lem_23 (h_step_53365 : primeDef_53) (h_step_7753 : submodulePrimeDef_5) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : auxDef_13374 r s l m ≤ k) (τ : AuxStruct24 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1))}
    (hx : x ∈ submoduleDef_110 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p _ r m) x ∈
      Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (submoduleDef_68 p r s l m k τ) *
        submoduleDef_45 p (auxDef_994 r m) _ 1 (2 * auxDef_3050 r s l m + ((r : ℝ) + 1) * δ) := by
  have aux_sym_2720 : submoduleDef_110 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (submoduleDef_68 p r s l m k τ) *
        submoduleDef_45 p (auxDef_994 r m) _ 1 (2 * auxDef_3050 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨aux_sym_3628, hE, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := h_step_53365 p r s l m P hr hl hp hP
    have hK := h_step_7753 p r s l m k P aux_sym_3628 hr hl hp hk hP hE
    have h_step_25190 := aux_mem_lem_2132 (p := p) 1 (fun _ => zero_le_one) aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089
    have h_step_54400 := aux_le_lem_3530 s l m hr
    have h_step_26073 : aux_sym_3628 ∈ submoduleDef_68 p r s l m k τ := by
      refine ⟨hK, aux_sym_3449 h_step_25190 ?_, aux_mem_lem_2132 τ hτ aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (aux_sym_4230 m * (l + s)) + 2 * (aux_sym_4230 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (auxDef_13374 r s l m : ℝ) := by
        exact_mod_cast h_step_54400
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : AuxStruct24 r, auxDef_8307 p _ r m y ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 1 := fun y => by
      show aux_sym_2528 p (auxDef_994 r m) _ (X y) ∈ _
      simpa using mem_of_mvpoly_lem_95 (p := p) (dep := auxDef_994 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y)
    have hab : auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246 ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (1 + 1) :=
      aux_sym_3570 (hX AuxStruct24.aux_decl_274) (hX AuxStruct24.aux_sym_246)
    have h_step_22370 := AuxNs2270.aux_mem_lem_1242 (p := p) (dep := auxDef_994 r m) (K := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := auxDef_6950 p _ r m) (aux_lem_32182 r m) hA
    rw [show (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ auxDef_3050 r s l m * aux_sym_3628 *
        ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p _ r m) A =
        aux_sym_3628 * ((auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ auxDef_3050 r s l m *
          ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span h_step_26073) (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 hab _) h_step_22370) ?_)
    push_cast; linarith
  exact aux_sym_2720 hx

end h_step_31380

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime]

theorem mem_of_submodule_alg_hom_lem_4 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem mem_of_submodule_lem_63 {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} {j : ℕ} {x : AuxStruct4 K fun _ : ι => n}
    (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U j) *
      submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem aux_le_lem_9996 (h_step_50783 : AuxNs6052) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 x).map (auxDef_2077 p _ d r m i).toLinearMap ≤
      submoduleDef_45 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_step_50783 p d r m k i).2.2 1 x Q hQ

theorem submodule_mem_lem_9 (h_step_50783 : AuxNs6052) (d r m k : ℕ) (i : Fin d) (S : Set (AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)))
    (a b : ℝ) {x : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)}
    (hx : x ∈ Submodule.span _ S * submoduleDef_45 p (auxDef_994 r m) _ 1 a ⊔ submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k * submoduleDef_45 p (auxDef_994 r m) _ 1 b) :
    auxDef_2077 p _ d r m i x ∈ Submodule.span _ ((auxDef_2077 p _ d r m i).toLinearMap '' S) * submoduleDef_45 p (auxDef_3531 d r m) _ 1 a ⊔
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k * submoduleDef_45 p (auxDef_3531 d r m) _ 1 b := by
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := mem_of_submodule_alg_hom_lem_4 (auxDef_2077 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_of_submodule_lem_58 le_rfl (aux_le_lem_9996 h_step_50783 d r m k i a) this
  · exact mem_of_submodule_lem_58 (h_step_50783 p d r m k i).1 (aux_le_lem_9996 h_step_50783 d r m k i b) (mem_of_submodule_alg_hom_lem_4 _ aux_sym_6589)

theorem submodule_mem_lem_3 (h_step_50783 : AuxNs6052) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)}
    (hQ : Q ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {auxDef_8307 p _ r m AuxStruct24.aux_sym_18 ^ G} ⊔ submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) *
      submoduleDef_45 p (auxDef_994 r m) _ 1 x) :
    auxDef_2077 p _ d r m i Q ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (auxDef_3531 d r m) _ (X (AuxStruct24.aux_sym_18, i)) ^ G} ⊔
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k) * submoduleDef_45 p (auxDef_3531 d r m) _ 1 x := by
  refine mem_of_submodule_lem_58 ?_ (aux_le_lem_9996 h_step_50783 d r m k i x) (mem_of_submodule_alg_hom_lem_4 (auxDef_2077 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_step_50783 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, auxDef_8307, (h_step_50783 p d r m k i).2.1, rename_X]

theorem aux_mem_lem_2213 (d r m : ℕ) (y : AuxStruct24 r × Fin d) :
    aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X y) ∈ submoduleDef_45 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 1 := by
  simpa using mem_of_mvpoly_lem_95 (p := p) (dep := auxDef_3531 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y)

theorem prod_mem_of_submodule_lem {d r s l m κ k : ℕ} (τ : AuxStruct24 r → ℝ)
    (hk : d * (auxDef_13374 r s l m + aux_sym_4230 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_3531 d r m))
    (hg : ∀ i, g i ∈ submoduleDef_45 p (auxDef_3531 d r m) _ 1 (auxDef_13374 r s l m) ∧
      g i ∈ submoduleDef_45 p (auxDef_3531 d r m) _ (fun x => τ x.1) (auxDef_4202 r s l m τ) ∧
      g i ∈ (Submodule.span _ {aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (AuxStruct24.aux_sym_18, i)) ^ (aux_sym_4230 m * (l - (2 * s + 1)))} ⊔
        submoduleDef_59 p _ d r m k) * submoduleDef_45 p (auxDef_3531 d r m) _ 1 (auxDef_13374 r s l m)) :
    ∏ i, g i ∈ submodulePrimeAevalDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k τ (aux_sym_9676 d r s l m κ τ) (aux_sym_157 d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((aux_sym_4230 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (auxDef_13374 r s l m : ℝ) := Nat.cast_nonneg _
  have h_step_53081 : (d : ℝ) * ((auxDef_13374 r s l m : ℝ) + ((aux_sym_4230 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (AuxStruct24.aux_sym_18, i)) ^ (aux_sym_4230 m * (l - (2 * s + 1)))} ≤
      submoduleDef_45 p (auxDef_3531 d r m) _ 1 ((aux_sym_4230 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (aux_sym_3449 (aux_mem_lem_1507 (aux_mem_lem_2213 d r m (AuxStruct24.aux_sym_18, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (AuxStruct24.aux_sym_18, i)) ^ (aux_sym_4230 m * (l - (2 * s + 1)))} *
        submoduleDef_45 p (auxDef_3531 d r m) _ 1 (auxDef_13374 r s l m) ⊔ submoduleDef_59 p _ d r m k * submoduleDef_45 p (auxDef_3531 d r m) _ 1 (auxDef_13374 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_59 p _ d r m k) _ g (β := ((aux_sym_4230 m * (l - (2 * s + 1)) : ℕ) : ℝ) + auxDef_13374 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (AuxStruct24.aux_sym_18, i)) ^ (aux_sym_4230 m * (l - (2 * s + 1))) =
      (∏ i, aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (aux_sym_734 r 0, i))) ^ aux_sym_157 d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_of_submodule_lem_63 (rr := aevalDef_32 p _ d r m) (τ := fun x => τ x.1) (γ := aux_sym_9676 d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (aux_sym_734 r j, i))) ^ aux_sym_157 d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg aux_sym_6653 hG]
  · refine aux_sym_3449 (prod_mem_lem_31 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_9676, auxDef_4202]
    push_cast; ring
  · obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_of_submodule_lem_58 ?_ (aux_sym_6652 (by nlinarith [mul_nonneg aux_sym_6653 hG])) hu)
      (mem_of_submodule_lem_58 (le_sup_right.trans le_sup_left) (aux_sym_6652 (by linarith)) aux_sym_6589)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end aux_sym_5050

theorem aux_le_lem_3345 {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (auxDef_13374 r s l m + 2 * auxDef_3050 r s l m + (r + 1) * δ) ≤ aux_sym_5822 d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : auxDef_13374 r s l m = 36 * (r ^ 4 * (aux_sym_4230 m * (l + s))) := by unfold auxDef_13374; ring
  have hg : auxDef_3050 r s l m ≤ r ^ 4 * (aux_sym_4230 m * l) := by
    unfold auxDef_3050
    calc aux_sym_4230 m * ((r - 1) * l - s * r) ≤ aux_sym_4230 m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (aux_sym_4230 m * l) := by ring
      _ ≤ r ^ 4 * (aux_sym_4230 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (aux_sym_4230 m * l) ≤ r ^ 4 * (aux_sym_4230 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (aux_sym_4230 m * (l + s)) ≤ r ^ 4 * (aux_sym_4230 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h_step_35702 : κ + 1 ≤ aux_sym_4202 d κ (d + 1) := by
    unfold aux_sym_4202
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * aux_sym_4202 d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) h_step_35702)
  have e2 : aux_sym_5822 d r s l m κ / 2 = d * (50 * (r ^ 4 * (aux_sym_4230 m * (l + s + 1))) + 50 * r ^ 4 * aux_sym_4202 d κ (d + 1)) := by
    unfold aux_sym_5822
    rw [show 100 * d * r ^ 4 * (aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (aux_sym_4230 m * (l + s + 1))) + 50 * r ^ 4 * aux_sym_4202 d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem aux_le_lem_8924 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (auxDef_13374 r s l m + aux_sym_4230 m * (l - (2 * s + 1))) ≤ aux_sym_5822 d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : auxDef_13374 r s l m = 36 * (r ^ 4 * (aux_sym_4230 m * (l + s))) := by unfold auxDef_13374; ring
  have h0 : aux_sym_4230 m * (l - (2 * s + 1)) ≤ r ^ 4 * (aux_sym_4230 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (aux_sym_4230 m * (l + s)) ≤ r ^ 4 * (aux_sym_4230 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : aux_sym_5822 d r s l m κ = d * (100 * (r ^ 4 * (aux_sym_4230 m * (l + s + 1))) + 100 * (r ^ 4 * aux_sym_4202 d κ (d + 1))) := by
    unfold aux_sym_5822; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end MvpolyPrimeNs

open MvpolyPrimeNs in
theorem aux_lem_3216 : primeDef_193 := by
  intro h_step_41356 hR h_step_50783 h_step_53365 h_step_7753 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ h_step_35614 τ hτ
  obtain ⟨aux_sym_4352, -, h_step_52621⟩ := h_step_41356 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have h_step_54400 : auxDef_13374 r s l m ≤ k := by omega
  have aux_sym_6640 : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have aux_sym_3753 : aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h) ∈
      Submodule.span _ (submoduleDef_68 p r s l m k τ) * submoduleDef_45 p (auxDef_994 r m) _ 1 (2 * auxDef_3050 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleDef_98 p _ r m k * submoduleDef_45 p (auxDef_994 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := submodule_mem_lem_23 h_step_53365 h_step_7753 hr hl hrp h_step_54400 τ hτ δ h_step_35614
    rw [aeval_eq_of_mvpoly_lem_76] at hE
    rw [← sub_add_cancel (aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h)) (aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_241 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (aeval_mem_of_mvpoly_lem_19 hR r m k aux_sym_6640 h δ htd)) (Submodule.mem_sup_left hE)
  have h_step_40436 : aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h) ∈ submoduleDef_45 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (δ * 1) := by
    rw [aux_sym_4266]; exact aeval_mem_lem_6 zero_le_one _ (fun j => aux_mem_lem_2089 j) h δ htd
  have hyi : ∀ i, aux_sym_2528 p (auxDef_3531 d r m) _ (aux_sym_4367 _ d r h i) =
      auxDef_2077 p _ d r m i (aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h)) := fun i => by
    rw [aeval_eq_of_mvpoly_lem_151]; exact ((h_step_50783 p d r m k i).2.1 _).symm
  have h_step_36822 : aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ 0) =
      ∏ i, auxDef_2077 p _ d r m i (aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [mvpolyProdDef_7]
  rw [h_step_36822]
  have hg0 : (0 : ℝ) ≤ auxDef_3050 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxDef_13374 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_11070 := mul_nonneg hr0 aux_sym_6035
  have h_step_51209 : ∀ i, Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ) ≤
      submoduleDef_45 p (auxDef_3531 d r m) _ 1 (auxDef_13374 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_step_50783 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (card_prod_le_of_submodule_lem_2 (submoduleDef_59 p _ d r m k) (fun i => Submodule.span _ ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ))
    (fun i => auxDef_2077 p _ d r m i (aux_sym_2528 p (auxDef_994 r m) _ (aeval (mvpolyDef_96 _ r) h)))
    (β := (auxDef_13374 r s l m : ℝ) + (2 * auxDef_3050 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) h_step_51209
    (fun i => submodule_mem_lem_9 h_step_50783 d r m k i _ _ _ aux_sym_3753) (fun i => (h_step_50783 p d r m k i).2.2 1 _ _ h_step_40436) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_3345 s l m κ δ hd hr hδ)
  push_cast at hb
  have aux_sym_6767 : ∏ i, Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ((auxDef_2077 p _ d r m i).toLinearMap '' submoduleDef_68 p r s l m k τ) ≤
      submodulePrimeAevalDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k τ (aux_sym_9676 d r s l m κ τ) (aux_sym_157 d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prod_mem_of_submodule_lem τ ((aux_le_lem_8924 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_step_47964⟩ := hg (Finset.mem_univ i)
    rw [← h_step_47964]
    exact ⟨(h_step_50783 p d r m k i).2.2 1 _ Q hQ.2.1, (h_step_50783 p d r m k i).2.2 τ _ Q hQ.2.2, submodule_mem_lem_3 h_step_50783 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, aux_sym_6589, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_of_submodule_lem_58 (aux_sym_6767.trans le_sup_left) (aux_sym_6652 ?_) hu) (mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 ?_) aux_sym_6589)
  · nlinarith [mul_nonneg aux_sym_6653 hK0]
  · nlinarith

end aux_sym_5167.A
