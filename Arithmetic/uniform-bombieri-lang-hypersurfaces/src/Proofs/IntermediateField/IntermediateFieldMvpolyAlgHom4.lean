import Proofs.IntermediateField.IntermediateFieldPolyFinrank3
import Proofs.Derivation.DerivationMvpolyPoly12

namespace AuxNs
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def aux_sym_9762.norm (v : aux_sym_9762 k Φ) (y : ι → Φ) : ι → Φ := v.aux_sym_4795 ^ (-v.aux_decl_853 y) • y
def aux_sym_9762.AuxNs6466 (v : aux_sym_9762 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.aux_sym_10637 (aeval (v.norm y) A) n
def aux_sym_9762.AuxNs4442 (v : aux_sym_9762 k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.aux_sym_10637 (c * y i - algebraMap k Φ (x i)) 1

variable {v : aux_sym_9762 k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem aux_sym_9762.aux_iff_lem_531 {c u : Φ} (hc : c ≠ 0) : v.aux_sym_10637 (c * u) n ↔ v.aux_sym_10637 u (n - v.aux_sym_61 c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.aux_iff_lem_29 (mul_ne_zero hc hu), v.aux_iff_lem_29 hu, v.aux_lem_136 hc hu]; omega
theorem aux_sym_9762.aux_eq_lem_7032 {i : ι} (h : ∀ j, v.aux_sym_10637 (y j) n) (hi : ¬ v.aux_sym_10637 (y i) (n + 1)) : v.aux_decl_853 y = n := by
  obtain ⟨j, h1, h2⟩ := v.aux_ne_zero_lem_939 (y := y) fun e => hi (by simp [e])
  have := (v.aux_iff_lem_29 h1).1 (h j)
  have : ¬ n + 1 ≤ v.aux_decl_853 y := fun e => hi ((v.aux_lem_13899 y i).mono e)
  omega
theorem aux_sym_9762.norm_lem_4 (v : aux_sym_9762 k Φ) (y : ι → Φ) (i : ι) : v.aux_sym_10637 (v.norm y i) 0 :=
  (aux_sym_9762.aux_iff_lem_531 (zpow_ne_zero _ v.aux_ne_zero_lem_451)).2 (by simpa using v.aux_lem_13899 y i)
omit [Fintype ι] in
theorem aux_sym_9762.alg_hom_aeval_of_mvpoly_lem_13 {x : ι → k} (h : ∀ i, v.aux_sym_10637 (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.aux_sym_10637 (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.aux_sym_10637 (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.aux_sym_1816 (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem eq_of_mvpoly_eval_lem_3 {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_alg_hom_lem_9 {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem mvpoly_aeval_eq_lem_129 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem aux_lem_9106 (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem aux_sym_9762.aux_lem_30857 (v : aux_sym_9762 k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.AuxNs6466 y A 0 := aux_sym_9762.aux_sym_10637.aeval (v.norm_lem_4 y) A
theorem aux_sym_9762.AuxNs6466.mono (h : v.AuxNs6466 y A n) (hm : m ≤ n) : v.AuxNs6466 y A m := aux_sym_9762.aux_sym_10637.mono h hm
theorem aux_sym_9762.AuxNs6466.mul (hA : v.AuxNs6466 y A m) (hB : v.AuxNs6466 y B n) : v.AuxNs6466 y (A * B) (m + n) := by
  simpa only [aux_sym_9762.AuxNs6466, map_mul] using aux_sym_9762.aux_sym_10637.mul hA hB
theorem aux_sym_9762.AuxNs6466.aux_sym_339 (hA : v.AuxNs6466 y A n) (h : A ∣ B) : v.AuxNs6466 y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.aux_lem_30857 y D)
theorem aux_sym_9762.AuxNs6466.aux_lem_43 (h : v.AuxNs6466 y (A * B) (m + n)) (hA : ¬ v.AuxNs6466 y A (m + 1)) : v.AuxNs6466 y B n := by
  rw [aux_sym_9762.AuxNs6466, map_mul] at h
  exact h.aux_lem_43 hA
theorem aux_sym_9762.AuxNs6466.aux_lem_363 {r : ℕ} (h : v.AuxNs6466 y (A ^ r) 1) : v.AuxNs6466 y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [aux_sym_9762.AuxNs6466, aux_sym_9762.aux_sym_6017] at h
  | succ r ih => exact ih (aux_sym_9762.AuxNs6466.aux_lem_43 (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem aux_sym_9762.aux_iff_lem_1017 {r : ℕ} (hA : A.IsHomogeneous r) : v.AuxNs6466 y A n ↔ v.aux_sym_10637 (aeval y A) (r * v.aux_decl_853 y + n) := by
  rw [aux_sym_9762.AuxNs6466, aux_sym_9762.norm, aeval_eq_lem_68 hA, aux_sym_9762.aux_iff_lem_531 (pow_ne_zero _ (zpow_ne_zero _ v.aux_ne_zero_lem_451)),
    show n - _ = r * v.aux_decl_853 y + n by simp; ring]
theorem aux_sym_9762.AuxNs4442.aux_iff_lem_1017 {x : ι → k} (h : v.AuxNs4442 y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.AuxNs6466 y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.aux_sym_10637 ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.aux_sym_1816 (x j))
  have h2 : ¬ v.aux_sym_10637 ((c • y) i) (0 + 1) := fun h =>
    hi (v.alg_hom_iff_lem_12.1 (by simpa using aux_sym_9762.aux_sym_10637.aux_sym_60 (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.aux_eq_lem_15894 h4 h3).symm.trans (aux_sym_9762.aux_eq_lem_7032 h1 h2)
  have aux_sym_10106 := aux_sym_9762.alg_hom_aeval_of_mvpoly_lem_13 (y := c • y) hc A
  rw [aux_sym_9762.aux_iff_lem_1017 hA, show r * v.aux_decl_853 y + 1 = 1 - v.aux_sym_61 (c ^ r) by rw [aux_sym_9762.aux_lem_108]; linear_combination r * h5,
    ← aux_sym_9762.aux_iff_lem_531 (pow_ne_zero _ h3), ← aeval_eq_lem_68 hA, ← v.alg_hom_iff_lem_12]
  exact ⟨fun h => by simpa using h.aux_sym_60 aux_sym_10106, fun h => by simpa using aux_sym_10106.add h⟩
theorem aux_sym_9762.AuxNs4442.aux_lem_392 {x x' : ι → k} (h : v.AuxNs4442 y x) (h' : v.AuxNs4442 y x') : ∃ c : k, x' = c • x := eq_of_mvpoly_eval_lem_3 h.1 fun _ hA h0 => (h'.aux_iff_lem_1017 hA).1 ((h.aux_iff_lem_1017 hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ]
theorem aux_sym_9762.aux_lem_30106 (v : aux_sym_9762 k Φ) (hy : y ≠ 0) : ∃ x, v.AuxNs4442 y x := by
  choose x hx using fun i => v.aux_lem_9818 (v.norm_lem_4 y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.aux_ne_zero_lem_939 hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, aux_sym_9762.norm, Pi.smul_apply, smul_eq_mul,
    aux_sym_9762.aux_iff_lem_531 (zpow_ne_zero _ v.aux_ne_zero_lem_451), v.aux_iff_lem_29 h1, h2] at h3
  simp at h3
theorem aux_lem_11095 (y : ι → Φ) : (Function.support fun v : aux_sym_9762 k Φ => -v.aux_decl_853 y).Finite :=
  (aux_ne_zero_lem_100 y).subset fun _ aux_sym_6589 => neg_ne_zero.1 aux_sym_6589
theorem sum_le_of_finset_aeval_lem {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (aux_sym_9762 k Φ)) (n : aux_sym_9762 k Φ → ℤ)
    (hS : ∀ v ∈ S, v.AuxNs6466 y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : aux_sym_9762 k Φ) (m : ℤ), v.AuxNs6466 y A m → m ≤ v.aux_sym_61 (aeval y A) + r * -v.aux_decl_853 y := fun v m h => by
    linarith [(v.aux_iff_lem_29 h0).1 ((aux_sym_9762.aux_iff_lem_1017 hA).1 h)]
  have e1 := sum_eq_zero_lem_40 (k := k) (aeval y A)
  set T := S ∪ ((aux_ne_zero_lem_172 (k := k) (aeval y A)).toFinset ∪ (aux_lem_11095 (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v aux_sym_6589 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 aux_sym_6589)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v aux_sym_6589 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 aux_sym_6589))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v aux_sym_6589 => h1 v _ (hS v aux_sym_6589)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.aux_lem_30857 y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem aux_eq_lem_7041 {N : ℕ} (f : aux_sym_328 k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : aux_sym_9762 k Φ) :
    v.aux_decl_853 (f.aux_sym_387 y) = f.d * v.aux_decl_853 y := by
  obtain ⟨x, hx⟩ := v.aux_lem_30106 hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.aux_sym_8135 x h)
  exact aux_sym_9762.aux_eq_lem_7032 (i := i) (fun j => ((aux_sym_9762.aux_iff_lem_1017 (f.hom j)).1 (v.aux_lem_30857 y _)).mono (add_zero _).ge)
    fun h => hi ((hx.aux_iff_lem_1017 (f.hom i)).1 ((aux_sym_9762.aux_iff_lem_1017 (f.hom i)).2 h))
theorem eq_of_alg_hom_lem_81 {L : Type} [Field L] [Algebra k L] [AuxNs699 k L] (φ : Φ →ₐ[k] L) (w : aux_sym_9762 k L) (hy : y ≠ 0) :
    w.aux_decl_853 (fun i => φ (y i)) = aux_sym_204 φ w * (aux_sym_81 φ w).aux_decl_853 y := by
  obtain ⟨i, h1, h2⟩ := (aux_sym_81 φ w).aux_ne_zero_lem_939 hy
  refine aux_sym_9762.aux_eq_lem_7032 (i := i) (fun j => (iff_of_alg_hom_lem_15 φ w _ _).2 (aux_sym_9762.aux_lem_13899 _ y j)) fun h => ?_
  rw [w.aux_iff_lem_29 ((map_ne_zero φ).2 h1), aux_eq_lem_12350, h2] at h
  omega
theorem card_le_of_finset_aeval_lem {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (aux_sym_9762 k Φ))
    (hS : ∀ v ∈ S, v.AuxNs6466 y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using sum_le_of_finset_aeval_lem hA h0 S (fun _ => 1) hS
theorem of_aeval_lem_16 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : aux_sym_9762 k Φ | v.AuxNs6466 y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := card_le_of_finset_aeval_lem hA h0 S fun v aux_sym_6589 => h1 aux_sym_6589
  omega
end

structure aux_sym_3628 (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [aux_sym_5632 : AuxNs699 k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] aux_sym_3628.field aux_sym_3628.algebra aux_sym_3628.aux_sym_5632

theorem aux_sym_3628.aux_ne_zero_lem_382 {N : ℕ} (P : aux_sym_3628 k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : aux_sym_328 k N) (P' P : aux_sym_3628 k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.aux_sym_387 P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : aux_sym_328 k N} {P'' P' P : aux_sym_3628 k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.auxDef_36 g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.aux_sym_387 P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, aux_sym_328.aux_sym_387, aeval_eq_of_mvpoly_alg_hom_lem_9, h, aeval_eq_lem_68 (g.hom i), aux_sym_328.aux_eq_lem_12705, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem aux_eq_lem_15125 : (fun i => o.φ (P.y i)) = o.c • f.aux_sym_387 P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem aux_ne_zero_lem_9 : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem norm_aeval_iff_lem {A : aux_sym_7951 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : aux_sym_9762 k P'.Φ) (n : ℤ) :
    w.AuxNs6466 P'.y (f.pull A) n ↔ w.aux_sym_10637 (o.φ (aeval ((aux_sym_81 o.φ w).norm P.y) A)) n := by
  have h1 := eq_of_alg_hom_lem_81 o.φ w P.aux_ne_zero_lem_382
  rw [o.aux_eq_lem_15125, w.aux_eq_lem_15894 (f.aux_ne_zero_lem_715 P'.aux_ne_zero_lem_382) o.aux_ne_zero_lem_9, aux_eq_lem_7041 f P'.aux_ne_zero_lem_382] at h1
  rw [aux_sym_9762.aux_iff_lem_1017 (f.aux_lem_10327 hA), f.aeval_eq_lem_87, aux_sym_9762.norm, aeval_eq_lem_68 hA, map_mul,
    aux_sym_9762.aux_iff_lem_531 ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (aux_sym_9762.aux_ne_zero_lem_451 _)))), aeval_eq_of_mvpoly_alg_hom_lem_9, o.aux_eq_lem_15125,
    aeval_eq_lem_68 hA, aux_sym_9762.aux_iff_lem_531 (pow_ne_zero _ o.aux_ne_zero_lem_9), aux_eq_lem_12350]
  refine iff_of_eq (congrArg _ ?_)
  simp only [aux_sym_9762.aux_lem_108, aux_sym_9762.aux_eq_lem_11419, aux_sym_9762.aux_eq_lem_12366, Nat.cast_mul]
  linear_combination r * h1
theorem aux_sym_8026 : aux_sym_332 o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← aux_eq_lem_6672, o.aux_eq_lem_15125, aux_eq_lem_14797 _ o.aux_ne_zero_lem_9, ht, ht]
  simp only [aux_eq_lem_7041 f P'.aux_ne_zero_lem_382, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (aux_lem_11095 P'.y)).symm
include o in
theorem aux_iff_lem_739 {A : aux_sym_7951 k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, aeval_eq_of_mvpoly_alg_hom_lem_9, o.aux_eq_lem_15125, aeval_eq_lem_68 hA, f.aeval_eq_lem_87,
    mul_eq_zero_iff_left (pow_ne_zero _ o.aux_ne_zero_lem_9)]
theorem aux_iff_lem_1017 {A : aux_sym_7951 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : aux_sym_9762 k P'.Φ) (n : ℤ) :
    w.AuxNs6466 P'.y (f.pull A) (aux_sym_204 o.φ w * n) ↔ (aux_sym_81 o.φ w).AuxNs6466 P.y A n := (o.norm_aeval_iff_lem hA w _).trans (iff_of_alg_hom_lem_15 _ _ _ _)
theorem aux_iff_lem_2061 {A : aux_sym_7951 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : aux_sym_9762 k P'.Φ) :
    w.AuxNs6466 P'.y (f.pull A) 1 ↔ (aux_sym_81 o.φ w).AuxNs6466 P.y A 1 := (o.norm_aeval_iff_lem hA w _).trans (iff_of_alg_hom_lem_34 _ _ _)
theorem aux_decl_415 {w : aux_sym_9762 k P'.Φ} {x : Fin (N + 1) → k} (h : w.AuxNs4442 P'.y x) :
    (aux_sym_81 o.φ w).AuxNs4442 P.y (f.aux_sym_387 x) := by
  obtain ⟨z, hz⟩ := (aux_sym_81 o.φ w).aux_lem_30106 P.aux_ne_zero_lem_382
  obtain ⟨c, hc⟩ := eq_of_mvpoly_eval_lem_3 (x' := f.aux_sym_387 x) hz.1 fun A hA h0 => (f.aeval_eq_lem_87 x A).symm.trans
    ((h.aux_iff_lem_1017 (f.aux_lem_10327 hA)).1 ((o.aux_iff_lem_2061 hA w).2 ((hz.aux_iff_lem_1017 hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.aux_ne_zero_lem_715 h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace aux_sym_3628
theorem aux_exists_lem_296 {N : ℕ} (P : aux_sym_3628 k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, AuxNs.aux_iff_lem_63.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact AuxNs.aux_iff_lem_63.1 ht c hc.symm
variable (P : aux_sym_3628 k 2)
theorem aeval_eq_zero_of_mvpoly_lem_4 {β : aux_sym_7951 k 2} {e : ℕ} (he : ht k P.y = e) (hβ : AuxNs781 β) (h : e < β.totalDegree) :
    ∃ (A : aux_sym_7951 k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (aux_sym_9762 k P.Φ) := by
    obtain ⟨i, hi⟩ := P.aux_exists_lem_296
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := sum_eq_lem_78 (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (aux_lem_386 hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := mvpoly_sum_eq_zero_lem_3 hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := sum_ne_zero_of_finset_card_lem_2 (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.aux_lem_30857 _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := sum_le_of_finset_aeval_lem hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [aux_sym_9762.AuxNs6466, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem aux_sym_3047 {H : aux_sym_7951 k 2} (hH : AuxNs781 H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := aux_eq_lem_6136 (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : aux_sym_7951 k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : aux_sym_7951 k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : aux_sym_7951 k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := AuxNs.aux_iff_lem_63.2 fun a ha => by
    have h1 := sum_eq_lem_78 (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := aux_lem_28923 ht
  have h1 : ∀ j, ∃ a b : aux_sym_7951 k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b aux_sym_3389 hab using h1
  choose A a1 a2 using fun j => mvpoly_aeval_eq_lem_129 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := sum_ne_zero_of_mvpoly_card_lem_2 hH (n + D)
    (fun p : Fin n × Fin (aux_sym_377 k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ aux_sym_377 k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => aux_sym_3389 l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem aux_lem_10249 : ∃ H : aux_sym_7951 k 2, AuxNs781 H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : aux_sym_7951 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (aux_sym_6339 (k := k) P.y)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxNs781.mvpoly_eq_lem_164 (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.aeval_eq_zero_of_mvpoly_lem_4 he aux_sym_8407 (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := aux_lem_9106 P.y A a0 a2
  have hH := (AuxNs781.mvpoly_eq_lem_164 a1 a0).1.aux_sym_339 h2
  have key : ∀ (A : aux_sym_7951 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.aux_exists_lem_296
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (AuxNs781.mvpoly_eq_lem_164 hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.aux_sym_3047 hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.aeval_eq_zero_of_mvpoly_lem_4 he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : aux_sym_7951 k 2 := P.aux_lem_10249.choose
def e : ℕ := P.H.totalDegree
theorem aux_lem_14657 : AuxNs781 P.H := P.aux_lem_10249.choose_spec.1
theorem prime_lem_28 : Prime P.H := P.aux_lem_10249.choose_spec.2.1
theorem aux_sym_3761 : (P.e : ℤ) = ht k P.y := P.aux_lem_10249.choose_spec.2.2.1
theorem aux_iff_lem_739 {A : aux_sym_7951 k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.aux_lem_10249.choose_spec.2.2.2 A r hA
theorem aux_sym_1729 : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.prime_lem_28
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem aeval_ne_zero_lem_27 {A : aux_sym_7951 k 2} (hA : AuxNs781 A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.aux_iff_lem_739 hA.2).1 h0) hA.1)
theorem aux_lem_24376 {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : aux_sym_9762 k P.Φ, v.AuxNs4442 P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : aux_sym_7951 k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.aux_iff_lem_739 hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, aux_sym_6589⟩ := alg_hom_exists_of_mvpoly_aeval_lem ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.aux_exists_lem_296
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := mvpoly_aeval_eq_lem_129 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), aeval_eq_lem_68 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [aeval_eq_lem_68 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (aux_sym_6589 j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end aux_sym_3628

namespace Over
variable {f : aux_sym_328 k 2} {P' P : aux_sym_3628 k 2} (o : Over f P' P)
include o
theorem aux_lem_12919 : P'.H ∣ f.pull P.H := (P'.aux_iff_lem_739 (f.aux_lem_10327 P.aux_lem_14657.2)).1
  ((o.aux_iff_lem_739 P.aux_lem_14657.2).2 ((P.aux_iff_lem_739 P.aux_lem_14657.2).2 dvd_rfl))
theorem aux_sym_2272 : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.aux_lem_12919 (f.mvpoly_eq_lem_14 P.aux_lem_14657).1.1).trans_eq (f.mvpoly_eq_lem_14 P.aux_lem_14657).2
theorem aux_sym_10668 : aux_sym_332 o.φ * P.e = f.d * P'.e := by
  have h := o.aux_sym_8026
  rw [← P.aux_sym_3761, ← P'.aux_sym_3761] at h
  exact_mod_cast h
theorem aux_sym_8621 : aux_sym_332 o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.aux_sym_10668.trans_le ((Nat.mul_le_mul_left _ o.aux_sym_2272).trans_eq (by ring))) P.aux_sym_1729
end Over

end
end AuxNs
