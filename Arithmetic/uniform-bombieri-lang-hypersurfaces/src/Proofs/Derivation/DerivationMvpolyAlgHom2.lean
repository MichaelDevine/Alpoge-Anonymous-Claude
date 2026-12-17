import Proofs.Galois.GaloisIntermediateFieldDerivationNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq3
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : aux_sym_9762 k Φ} {a b x y : Φ} {c d : k}

def aux_sym_9184 (v : aux_sym_9762 k Φ) (a : Φ) (c : k) : Prop := v.aux_sym_10637 (a - algebraMap k Φ c) 1
theorem aux_sym_9184.aux_decl_218 (h : aux_sym_9184 v a c) : v.aux_sym_10637 a 0 := by simpa using (h.mono zero_le_one).add (v.aux_sym_1816 c)
theorem aux_lem_23390 (v : aux_sym_9762 k Φ) (c : k) : aux_sym_9184 v (algebraMap k Φ c) c := by simp [aux_sym_9184]
theorem aux_lem_19101 : aux_sym_9184 v a 0 ↔ v.aux_sym_10637 a 1 := by simp [aux_sym_9184]
theorem aux_sym_9184.add (h : aux_sym_9184 v a c) (h' : aux_sym_9184 v b d) : aux_sym_9184 v (a + b) (c + d) := by
  simpa only [aux_sym_9184, map_add, add_sub_add_comm] using aux_sym_9762.aux_sym_10637.add h h'
theorem aux_sym_9184.aux_sym_60 (h : aux_sym_9184 v a c) (h' : aux_sym_9184 v b d) : aux_sym_9184 v (a - b) (c - d) := by
  simpa only [aux_sym_9184, map_sub, sub_sub_sub_comm a b] using aux_sym_9762.aux_sym_10637.aux_sym_60 h h'
theorem aux_sym_9184.mul (h : aux_sym_9184 v a c) (h' : aux_sym_9184 v b d) : aux_sym_9184 v (a * b) (c * d) := by
  have h1 := aux_sym_9762.aux_sym_10637.add (aux_sym_9762.aux_sym_10637.mul h h'.aux_decl_218) ((v.aux_sym_1816 c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem aux_sym_9184.pow (h : aux_sym_9184 v a c) (n : ℕ) : aux_sym_9184 v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [aux_sym_9184]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem aux_sym_9184.eq (h : aux_sym_9184 v a c) (h' : aux_sym_9184 v a d) : c = d := by
  have h1 := aux_sym_9762.aux_sym_10637.aux_sym_60 h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.alg_hom_iff_lem_12, sub_eq_zero] at h1
theorem aux_sym_9184.aux_sym_303 (h : aux_sym_9184 v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.aux_sym_61 a = 0 := by
  have h1 : ¬ v.aux_sym_10637 a 1 := fun e => c0 (h.eq (aux_lem_19101.2 e))
  have h2 := (aux_lem_1161 v le_rfl).1 h.aux_decl_218
  rw [v.aux_sym_6017, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem aux_ne_zero_lem_861 (a0 : a ≠ 0) (h : v.aux_sym_10637 b (v.aux_sym_61 a + 1)) : a + b ≠ 0 ∧ v.aux_sym_61 (a + b) = v.aux_sym_61 a := by
  have h1 : ¬ v.aux_sym_10637 (a + b) (v.aux_sym_61 a + 1) := fun e => by simpa [v.aux_iff_lem_29 a0] using e.aux_sym_60 h
  have h2 := (v.aux_lem_9524 a).add (h.mono (by omega))
  rw [v.aux_sym_6017, not_or] at h1
  rw [v.aux_iff_lem_29 h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem aux_sym_6874 {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.aux_sym_10637 (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.aux_sym_10637 (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.aux_sym_1816 (p i)))
    have h2 := (v.aux_sym_1816 (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem sum_eq_of_derivation_lem_19 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ]
theorem exists_of_finset_lem_2 (S : Finset (aux_sym_9762 k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : aux_sym_9762 k Φ) (aux_sym_6589 : v.aux_sym_10637 t 0) => v.aux_lem_9818 aux_sym_6589
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, aux_sym_6589, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [IntermediateFieldDerivationNs41.aux_lem_22815]; exact_mod_cast (aux_lem_386 ht).ne'))
  have e : aux_sym_9184 v t c := v.aux_sym_6017.2 (.inr ((t1 v).1 aux_sym_6589))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, aux_sym_9184.eq (hr v e.aux_decl_218) e⟩)⟩

theorem aux_le_lem_9525 (P : aux_sym_3628 k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ aux_sym_4076 k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.aux_exists_lem_296
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using aux_sym_725.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := IntermediateFieldDerivationNs41.aux_lem_33268 hi
  have H0 := (P.aux_iff_lem_739 P.aux_lem_14657.2).2 dvd_rfl
  have hg := fun l => P.aux_lem_14657.2.pderiv (i := l)
  have r1 := sum_eq_of_derivation_lem_19 D P.y P.H
  have r2 := congrArg (aeval P.y) P.aux_lem_14657.2.sum_X_mul_pderiv
  rw [H0, map_zero, aux_sym_725, Finset.sum_insert aux_sym_7167, Finset.sum_pair aux_sym_4350, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have aux_sym_6713 : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := mvpoly_lem_4 P.prime_lem_28 P.prime_lem_28.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [aux_sym_725, Finset.sum_insert aux_sym_7167, Finset.sum_pair aux_sym_4350] at r2
    refine hl ((P.aux_iff_lem_739 (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, aux_sym_1112, aux_sym_9946⟩ : ∃ μ : aux_sym_9762 k P.Φ → ℤ, (∀ v : aux_sym_9762 k P.Φ, v.AuxNs6466 P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : aux_sym_9762 k P.Φ, v.aux_sym_10637 (D (P.y j)) (-μ v) :=
    ⟨fun v => v.aux_sym_61 (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.aux_decl_853 P.y,
      fun v => (aux_sym_9762.aux_iff_lem_1017 (hg j)).2 ((v.aux_lem_9524 _).mono (by linarith)),
      fun v => by linarith [(v.aux_iff_lem_29 aux_sym_6713).1 ((aux_sym_9762.aux_iff_lem_1017 (hg j)).1 (v.aux_lem_30857 _ _))],
      fun v => ((aux_sym_9762.aux_iff_lem_531 aux_sym_6713).1 (r1 ▸ ((aux_sym_9762.aux_iff_lem_1017 (hg i)).1 (v.aux_lem_30857 _ _)).aux_sym_191)).mono (by linarith)⟩
  have aux_sym_4684 : ∀ (v : aux_sym_9762 k P.Φ) l (c : k), v.aux_sym_10637 (D (P.y l)) (-μ v) → v.aux_sym_61 (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.aux_sym_61 (P.y l - algebraMap k _ c) - μ v ≤ v.derivation_aux D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.aux_lem_29044 d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.aux_iff_lem_29 s] at a
    omega
  have aux_sym_3185 : ∀ v : aux_sym_9762 k P.Φ, v.aux_sym_10637 (D (P.y i)) (-μ v) := fun v => d1 ▸ v.aux_sym_6020.mono (neg_nonpos.2 (aux_sym_1112 v))
  have nu : ∀ v : aux_sym_9762 k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.derivation_aux D ∧
      ∀ (A : aux_sym_7951 k 2) r, A.IsHomogeneous r → v.AuxNs6466 P.y A 1 → v.AuxNs6466 P.y A n := fun v => by
    by_cases e : ∀ l, v.aux_sym_10637 (P.y l) 0
    · choose p hp using fun l => v.aux_lem_9818 (e l)
      have z : v.aux_decl_853 P.y = 0 := aux_sym_9762.aux_eq_lem_7032 (i := P.b) e (by simp [P.one, aux_sym_9762.aux_sym_6017])
      have aux_sym_3129 : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        aux_iff_lem_63.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, aux_sym_7933, l1⟩ := v.aux_ne_zero_lem_939 aux_sym_3129
      have aux_sym_1247 := (v.aux_iff_lem_29 aux_sym_7933).1 (hp l)
      refine ⟨_, aux_sym_4684 v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.aux_sym_9741 _, aux_sym_3185 v, aux_sym_9946 v]
      rw [aux_sym_9762.aux_iff_lem_1017 hA, z, mul_zero, zero_add] at s ⊢
      have := aux_sym_6874 (by omega) (fun s => l1 ▸ v.aux_lem_13899 (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [aux_sym_9184.eq (aux_sym_6874 zero_le_one hp A) (aux_lem_19101.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := aux_sym_4684 v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.aux_sym_9741 _, aux_sym_3185 v, aux_sym_9946 v])
      rw [aux_lem_1161 v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 aux_sym_6544 using nu
  rw [aux_sym_3310 d0, finsum_eq_sum_of_support_subset _ (s := (ne_zero_of_derivation_lem_8 D).toFinset) fun v aux_sym_6589 => by simpa using aux_sym_6589]
  generalize (ne_zero_of_derivation_lem_8 D).toFinset = S
  obtain ⟨O, hO⟩ := exists_of_finset_lem_2 S
  have e0 := P.aux_sym_1729
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v aux_sym_6589 => ne_of_mem_of_not_mem aux_sym_6589 hO
  obtain ⟨A, a1, a2, a3⟩ := aux_sym_7754 P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v aux_sym_6589 => if_neg (ne v aux_sym_6589), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := sum_le_of_finset_aeval_lem a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v aux_sym_6589 => by
    have := a3 v aux_sym_6589
    split_ifs at this ⊢
    exacts [this, aux_sym_6544 v A _ a1 this]
  have h2 := sum_le_of_finset_aeval_lem (hg j) aux_sym_6713 S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v aux_sym_6589 => if_neg (ne v aux_sym_6589), ← P.aux_sym_3761] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.aux_sym_3761] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem aux_sym_5056 (hx : aux_sym_567 O x) (h2 : O.aux_sym_61 x = -2) (hy : aux_sym_8954 O y) (h3 : O.aux_sym_61 y = -3) : ∃ (y : Φ) (p q r : k), aux_sym_8954 O y ∧
    O.aux_sym_61 y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have aux_sym_3129 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨aux_sym_6327, aux_sym_8197⟩ := aux_sym_27 (O := O) (a := x ^ 3) (pow_ne_zero 2 aux_sym_3129) ((O.aux_lem_9524 _).mono (by simp [h2, h3]))
  have c0 : aux_sym_6327 ≠ 0 := fun e => by simp [e, O.aux_iff_lem_29 (pow_ne_zero 3 x0), h2, h3] at aux_sym_8197
  obtain ⟨aux_sym_4544, aux_sym_6595⟩ := aux_sym_27 (mul_ne_zero x0 aux_sym_3129) (aux_sym_8197.mono (by simp [O.aux_lem_136 x0 aux_sym_3129, h2, h3]))
  obtain ⟨aux_sym_10046, aux_sym_755⟩ := aux_sym_27 (pow_ne_zero 2 x0) (aux_sym_6595.mono (by simp [O.aux_lem_136 x0 aux_sym_3129, h2, h3]))
  obtain ⟨aux_sym_10146, aux_sym_7858⟩ := aux_sym_27 aux_sym_3129 (aux_sym_755.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.aux_sym_378 (fun v aux_sym_6589 => ((((hx.reg.pow 3 v aux_sym_6589).aux_sym_60 ((hy.pow 2 v aux_sym_6589).smul aux_sym_6327)).aux_sym_60
    ((hx.reg.mul hy v aux_sym_6589).smul aux_sym_4544)).aux_sym_60 ((hx.reg.pow 2 v aux_sym_6589).smul aux_sym_10046)).aux_sym_60 ((hy v aux_sym_6589).smul aux_sym_10146))
    ((aux_lem_1161 O hx.neg.le).1 (aux_sym_7858.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq aux_sym_6327 two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨aux_sym_4544, rfl⟩ : ∃ t, aux_sym_4544 = 2 * s * t := ⟨aux_sym_4544 / (2 * s), by field_simp⟩
  obtain ⟨aux_sym_10146, rfl⟩ : ∃ t, aux_sym_10146 = 2 * s * t := ⟨aux_sym_10146 / (2 * s), by field_simp⟩
  have s1 : O.aux_sym_61 (s • y) = -3 := by rw [Algebra.smul_def, O.aux_lem_136 ((map_ne_zero _).2 s0) aux_sym_3129, O.alg_hom_eq_zero_lem_20, h3, zero_add]
  refine ⟨s • y + (aux_sym_4544 • x + algebraMap k Φ aux_sym_10146), aux_sym_4544 ^ 2 - aux_sym_10046, 2 * aux_sym_4544 * aux_sym_10146 - α, aux_sym_10146 ^ 2 - β,
    fun v aux_sym_6589 => ((hy v aux_sym_6589).smul s).add (hx.reg.aux_sym_3151 _ _ v aux_sym_6589), (aux_ne_zero_lem_861 (smul_ne_zero s0 aux_sym_3129)
      ((((O.aux_lem_9524 x).mono (by omega)).smul aux_sym_4544).add ((O.aux_sym_1816 aux_sym_10146).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [AuxNs699 k E]
theorem eq_of_alg_hom_lem_254 (φ : E →ₐ[k] Φ) {P Q : aux_sym_9762 k Φ} {h : Φ} {z : E} (hh : aux_sym_567 P h) (hz : aux_sym_567 (aux_sym_81 φ P) z)
    (le : (aux_sym_81 φ P).aux_sym_61 z ≤ P.aux_sym_61 h) (e : aux_sym_81 φ O = aux_sym_81 φ P) (h1 : O.aux_sym_10637 h 1) (h2 : Q.aux_sym_10637 h 1) : aux_sym_81 φ Q = aux_sym_81 φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, aux_sym_1175⟩ := (aux_sym_302 φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : aux_sym_9762 k Φ) (γ : ℕ → k), v.aux_sym_10637 h 1 →
      aux_sym_9184 v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [aux_sym_9184, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact aux_sym_9762.aux_sym_10637.aux_sym_39 fun i _ => ((v.aux_sym_1816 _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have aux_sym_6025 := fun (v : aux_sym_9762 k Φ) (s : v.aux_sym_10637 h 1) =>
    r ▸ (aux_lem_19101.2 (v.aux_sym_9741 1)).aux_sym_60 (((aux_lem_19101.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := aux_sym_9762.aux_sym_10637.aux_lem_43 (m := 0) (n := 0) (aux_sym_6025 O h1).aux_decl_218 fun t => n ((ev O α h1).eq (aux_lem_19101.2 t))
    rw [iff_of_alg_hom_lem_22, e, aux_lem_1161 _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (aux_sym_6025 Q h2).eq (aux_lem_19101.2 ((aux_lem_19101.1 (a0 ▸ ev Q α h2)).mul ((iff_of_alg_hom_lem_22 φ Q z).2 (hz.reg _ n))))
  exact aux_sym_1175 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem aux_decl_394 (aux_sym_10648 : ∀ (O : aux_sym_9762 k Φ) a, aux_sym_8954 O a → O.aux_sym_61 a ≠ -1) (hx : aux_sym_567 O x) (h2 : O.aux_sym_61 x = -2) (hy : aux_sym_8954 O y)
    (h3 : O.aux_sym_61 y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : aux_sym_9762 k Φ}
    (ha : aux_sym_9184 P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : aux_sym_9762 k Φ) (a' : k), aux_sym_567 P h ∧
      P.aux_sym_61 h = -2 ∧ O.aux_sym_10637 h 1 ∧ Q.aux_sym_10637 h 1 ∧ aux_sym_9184 Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have aux_sym_3129 : y ≠ 0 := fun e => by simp [e] at h3
  have h_step_21536 : P ≠ O := fun s => ((aux_lem_1161 O le_rfl).1 (s ▸ ha.aux_decl_218)).not_gt hx.neg
  obtain ⟨b, hb : aux_sym_9184 P y b⟩ := P.aux_lem_9818 (hy P h_step_21536)
  have aux_sym_8407 := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((aux_lem_23390 P p).mul (ha.pow 2))).add ((aux_lem_23390 P q).mul ha)).add (aux_lem_23390 P r))
  have aux_sym_3389 : b ≠ 0 := fun s => c0 (by rw [← aux_sym_8407, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero aux_sym_3389)⟩
  have aux_sym_10729 := congrArg (algebraMap k Φ) aux_sym_8407
  have aux_sym_7296 := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at aux_sym_10729 aux_sym_7296
  obtain ⟨aux_sym_8729, aux_sym_5471, aux_sym_2679⟩ := hx.aux_sym_60 a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : aux_sym_8954 O t := fun v aux_sym_6589 => ht ▸ (v.aux_sym_1816 b).add ((v.aux_sym_1816 l).mul (aux_sym_8729.reg v aux_sym_6589))
  have t2 : O.aux_sym_10637 t (O.aux_sym_61 y + 1) :=
    ht ▸ ((O.aux_sym_1816 b).mono (by omega)).add (((O.aux_sym_1816 l).mul (O.aux_lem_9524 _)).mono (by omega))
  have aux_sym_9222 : ∀ v, aux_sym_9184 v x a → aux_sym_9184 v t b := fun v s => by
    simpa [ht] using (aux_lem_23390 v b).add ((aux_lem_23390 v l).mul (s.aux_sym_60 (aux_lem_23390 v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 aux_sym_2679), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - aux_sym_10729 - (x - algebraMap k Φ a) * aux_sym_7296
  obtain ⟨u0, u1⟩ := aux_ne_zero_lem_861 aux_sym_3129 t2
  obtain ⟨aux_sym_6643, aux_sym_3055⟩ := aux_ne_zero_lem_861 aux_sym_3129 t2.aux_sym_191
  rw [← sub_eq_add_neg] at aux_sym_6643 aux_sym_3055
  have h_step_13632 := fun v : aux_sym_9762 k Φ => v.aux_eq_lem_10546 u0 (pow_ne_zero 2 aux_sym_2679)
  simp only [aux_sym_9762.aux_lem_108, Nat.cast_ofNat] at h_step_13632
  have h0 := div_ne_zero u0 (pow_ne_zero 2 aux_sym_2679)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id h_step_13632 h0
  have aux_sym_4208 : ∀ v, v ≠ O → 0 ≤ v.aux_sym_61 (y - t) + v.aux_sym_61 h := fun v aux_sym_6589 => by
    rw [← v.aux_lem_136 aux_sym_6643 h0, id]
    exact (aux_lem_1161 v le_rfl).1 ((hx.aux_sym_60 _).1.reg v aux_sym_6589)
  have aux_sym_9003 := fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).1 ((hy v aux_sym_6589).aux_sym_60 (t1 v aux_sym_6589))
  have aux_sym_6212 := fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).1 ((hy v aux_sym_6589).add (t1 v aux_sym_6589))
  have h_step_16214 := ((hb.add (aux_sym_9222 P ha)).aux_sym_303 (add_self_eq_zero.not.2 aux_sym_3389)).2
  obtain ⟨R, aux_sym_2339, hR⟩ : ∃ R, R ≠ O ∧ R.aux_sym_61 (y - t) < R.aux_sym_61 (x - algebraMap k Φ a) := by_contra fun n =>
    aux_sym_10648 O ((y - t) / (x - algebraMap k Φ a)) (fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).2 (by
      rw [v.aux_eq_lem_10546 aux_sym_6643 aux_sym_2679, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, aux_sym_6589, s⟩)) (by rw [O.aux_eq_lem_10546 aux_sym_6643 aux_sym_2679]; omega)
  have aux_sym_6736 := aux_sym_9003 R aux_sym_2339
  have aux_sym_918 := (P.aux_iff_lem_29 aux_sym_2679).1 ha
  have aux_sym_10158 : P ≠ R := fun s => by
    have := aux_sym_4208 P h_step_21536
    rw [h_step_13632, h_step_16214, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := finset_sum_lem_13 (k := k) (x - algebraMap k Φ a)
  rw [aux_sym_8729.reg.aux_lem_15331, aux_sym_5471, h2] at s2
  have aux_sym_7098 : ∀ U ⊆ T, ∑ v ∈ U, v.aux_sym_61 (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v aux_sym_6589 _ => ((s1 v).1 aux_sym_6589).le).trans s2.le
  have aux_sym_9858 : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 aux_sym_918) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have aux_sym_4813 := aux_sym_7098 _ aux_sym_9858
  rw [Finset.sum_pair aux_sym_10158] at aux_sym_4813
  have hP : P.aux_sym_61 h = -2 := by rw [h_step_13632]; omega
  have hO : O.aux_sym_61 h = 1 := by rw [h_step_13632]; omega
  have aux_sym_5923 : aux_sym_8954 P h := fun v aux_sym_6589 => (aux_lem_1161 v le_rfl).2 (by
    by_cases aux_sym_4387 : v = O
    · rw [aux_sym_4387]; omega
    by_cases aux_sym_10081 : v = R
    · have := aux_sym_4208 R aux_sym_2339
      rw [aux_sym_10081]; omega
    have a1 := aux_sym_6212 v aux_sym_4387
    by_cases h_step_29664 : v ∈ T
    · have a2 := aux_sym_7098 _ (Finset.insert_subset h_step_29664 aux_sym_9858)
      rw [Finset.sum_insert (by simp [aux_sym_6589, aux_sym_10081]), Finset.sum_pair aux_sym_10158] at a2
      rw [s1] at h_step_29664
      omega
    · rw [s1] at h_step_29664
      rw [h_step_13632]; omega)
  obtain ⟨U, aux_sym_8753, aux_sym_10939⟩ := finset_sum_lem_13 (k := k) h
  rw [aux_sym_5923.aux_lem_15331, hP, ← Finset.add_sum_erase _ _ ((aux_sym_8753 O).2 (by omega)), hO] at aux_sym_10939
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.aux_sym_61 h) (by omega)
  obtain ⟨h_step_52192, hQ⟩ := Finset.mem_erase.1 hQ
  have aux_sym_1323 : Q.aux_sym_10637 h 1 := (Q.aux_iff_lem_29 h0).2 ((aux_sym_8753 Q).1 hQ)
  exact ⟨h, Q, _, ⟨aux_sym_5923, by omega, fun a s s' => by have := aux_sym_10648 P a s; omega⟩, hP, (O.aux_iff_lem_29 h0).2 hO.ge, aux_sym_1323,
    show Q.aux_sym_10637 _ 1 from id ▸ ((hy Q h_step_52192).aux_sym_60 (t1 Q h_step_52192)).mul aux_sym_1323, by rw [← aux_sym_8407, ← hl]; ring⟩

end
end aux_sym_10004.C
