import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace27
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {E : IntermediateField ℚ aux_sym_7787}
def intermediateFieldMvpolySubringDef (E : IntermediateField ℚ aux_sym_7787) (ι : Type) : Subring (MvPolynomial ι aux_sym_7787) where
  carrier := {A | aux_sym_9773 E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem aux_mem_lem_1252 {c : aux_sym_7787} (h : c ∈ E) : C c ∈ intermediateFieldMvpolySubringDef E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem aux_mem_lem_548 (i : ι) : X i ∈ intermediateFieldMvpolySubringDef E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem of_mvpoly_lem_41 {u : ι → MvPolynomial κ aux_sym_7787} {q : MvPolynomial ι aux_sym_7787} (h : aux_sym_9773 E q) (k : ∀ i, aux_sym_9773 E (u i)) :
    aux_sym_9773 E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := intermediateFieldMvpolySubringDef E κ) fun m _ => mul_mem (aux_mem_lem_1252 (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem eval_mem_of_mvpoly_lem_2 {q : MvPolynomial ι aux_sym_7787} (h : aux_sym_9773 E q) {a : ι → aux_sym_7787} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem mvpoly_sum_le_lem_3 {u : ι → MvPolynomial κ aux_sym_7787} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : aux_sym_7787) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem mvpoly_le_lem_69 {u : ι → MvPolynomial κ aux_sym_7787} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι aux_sym_7787) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (mvpoly_sum_le_lem_3 h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem aux_sym_713 (u : ι → MvPolynomial κ aux_sym_7787) (w : MvPolynomial κ aux_sym_7787) (q : MvPolynomial ι aux_sym_7787) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ aux_sym_7787,
    p.totalDegree ≤ t * δ ∧ (∀ E, aux_sym_9773 E q → (∀ i, aux_sym_9773 E (u i)) → aux_sym_9773 E w → aux_sym_9773 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (mvpoly_sum_le_lem_3 hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := intermediateFieldMvpolySubringDef E κ)
      fun m _ => mul_mem (mul_mem (aux_mem_lem_1252 (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def aux_sym_1602 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (i : Fin (N + 1)) : aux_sym_918 N := bind₁ (aux_sym_41 X) (Φ.F i)
theorem aux_eq_lem_1660 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (i) (a : Fin N → Ω) : aeval a (aux_sym_1602 Φ i) = Φ.aux_sym_387 (aux_sym_41 a) i := by
  rw [aux_sym_1602, aeval_bind₁, show (fun i => aeval a (aux_sym_41 (X : Fin N → aux_sym_918 N) i)) = aux_sym_41 a from
    funext fun i => by cases i using Fin.cases <;> simp [aux_sym_41]]
  rfl
theorem mvpoly_le_lem_146 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (i) : (aux_sym_1602 Φ i).totalDegree ≤ Φ.d :=
  (mvpoly_le_lem_69 (δ := 1) (fun i => by cases i using Fin.cases <;> simp [aux_sym_41]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem aux_lem_764 {Φ : AuxNs.aux_sym_328 aux_sym_7787 N} (h : ∀ i, aux_sym_9773 E (Φ.F i)) (i) : aux_sym_9773 E (aux_sym_1602 Φ i) := of_mvpoly_lem_41 (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (intermediateFieldMvpolySubringDef E _), aux_mem_lem_548 _]
theorem mvpoly_aeval_ne_zero_lem_36 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (q : aux_sym_918 N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : aux_sym_918 N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, aux_sym_9773 E q → (∀ i, aux_sym_9773 E (Φ.F i)) → aux_sym_9773 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (aux_sym_47 Φ y) q := by
  obtain ⟨p, a, b, c⟩ := aux_sym_713 (fun l => aux_sym_1602 Φ l.succ) (aux_sym_1602 Φ 0) q hq (fun _ => mvpoly_le_lem_146 _ _) (mvpoly_le_lem_146 _ _)
  simp only [aux_eq_lem_1660] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => aux_lem_764 k _) (aux_lem_764 k _), c⟩
theorem mvpoly_le_lem_37 {d : ℕ} {A B : aux_sym_918 N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem mvpoly_aeval_iff_lem_6 {Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N} (h : Φ'.d = Φ.d) (q : aux_sym_3199 N) : ∃ p : aux_sym_3199 N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (aux_sym_47 Φ x) (aux_sym_47 Φ' y)) q = 0) := by
  have d := fun i j => mvpoly_le_lem_37 (mvpoly_le_lem_146 Φ i) ((mvpoly_le_lem_146 Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := aux_sym_713 (Sum.elim (fun l => rename Sum.inl (aux_sym_1602 Φ l.succ) * rename Sum.inr (aux_sym_1602 Φ' 0))
    fun l => rename Sum.inl (aux_sym_1602 Φ 0) * rename Sum.inr (aux_sym_1602 Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (aux_sym_1602 Φ i) * rename Sum.inr (aux_sym_1602 Φ' j) : aux_sym_3199 N) =
      Φ.aux_sym_387 (aux_sym_41 x) i * Φ'.aux_sym_387 (aux_sym_41 y) j := fun i j => by simp [aeval_rename, aux_eq_lem_1660]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem aux_eq_lem_11574 {Φ : AuxNs.aux_sym_328 aux_sym_7787 N} (g : AuxNs.aux_sym_328 aux_sym_7787 N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.auxDef_36 g) a = den Φ a ^ g.d * den g (aux_sym_47 Φ a) ∧ aux_sym_47 (Φ.auxDef_36 g) a = aux_sym_47 g (aux_sym_47 Φ a) := by
  have e : Φ.aux_sym_387 (aux_sym_41 a) = den Φ a • aux_sym_41 (aux_sym_47 Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.auxDef_36 g).aux_sym_387 (aux_sym_41 a) i = den Φ a ^ g.d * g.aux_sym_387 (aux_sym_41 (aux_sym_47 Φ a)) i := fun i =>
    (Φ.aeval_eq_lem_87 _ _).trans (by rw [e]; exact congrFun (g.aux_eq_lem_140 _ _) i)
  exact ⟨k 0, funext fun l => by rw [aux_sym_47, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} {j n : ℕ}
def aux_sym_333 (f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (j n : ℕ) : AuxNs.aux_sym_328 aux_sym_7787 N := Nat.rec (.aux_sym_62 _ _) (fun n Φ => Φ.auxDef_36 (f (j + n))) n
theorem aux_eq_lem_6627 (a : Fin N → Ω) (i n : ℕ) : aux_sym_1032 f j a (i + n) = aux_sym_1032 f (j + i) (aux_sym_1032 f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ aux_sym_47 (congrArg f (add_assoc j i n).symm) ih
theorem AuxNs149.le {a : Fin N → Ω} (h : AuxNs149 f j n a) {i : ℕ} (k : i ≤ n) : AuxNs149 f j i a := fun t ht => h t (ht.trans_le k)
theorem AuxNs149.shift {a : Fin N → Ω} (h : AuxNs149 f j n a) {i t : ℕ} (k : i + t ≤ n) : AuxNs149 f (j + i) t (aux_sym_1032 f j a i) := fun s hs => by
  rw [← aux_eq_lem_6627, add_assoc]; exact h _ (by omega)
theorem AuxNs149.aux_sym_333 {a : Fin N → Ω} (h : AuxNs149 f j n a) : den (aux_sym_333 f j n) a ≠ 0 ∧ aux_sym_47 (aux_sym_333 f j n) a = aux_sym_1032 f j a n := by
  induction n with
  | zero => simp [K.aux_sym_333, den, aux_sym_47, aux_sym_1032, AuxNs.aux_sym_328.aux_sym_62, AuxNs.aux_sym_328.aux_sym_387, aux_sym_41, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_eq_lem_11574 (f (j + n)) h1
    rw [h2] at aux_sym_5336 aux_sym_5555
    exact ⟨aux_sym_5336.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), aux_sym_5555⟩
def aux_sym_6987 (f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (j n : ℕ) : aux_sym_918 N := ∏ i ∈ Finset.range n, aux_sym_1602 (aux_sym_333 f j (i + 1)) 0
theorem aeval_iff_lem_9 {a : Fin N → Ω} : AuxNs149 f j n a ↔ aeval a (aux_sym_6987 f j n) ≠ 0 := by
  simp only [aux_sym_6987, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, aux_eq_lem_1660]
  refine ⟨fun h i hi => (h.le hi).aux_sym_333.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := AuxNs149.aux_sym_333 (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (aux_eq_lem_11574 (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem aux_lem_29887 (h : ∀ i < n, ∀ l, aux_sym_9773 E ((f (j + i)).F l)) : ∀ l, aux_sym_9773 E ((aux_sym_333 f j n).F l) := by
  induction n with
  | zero => exact aux_mem_lem_548
  | succ n ih => exact fun l => of_mvpoly_lem_41 (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem aux_lem_29193 (h : ∀ i < n, ∀ l, aux_sym_9773 E ((f (j + i)).F l)) : aux_sym_9773 E (aux_sym_6987 f j n) := prod_mem (S := intermediateFieldMvpolySubringDef E _) fun i hi =>
  aux_lem_764 (aux_lem_29887 fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem aux_eq_lem_16637 {f' : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (aux_sym_333 f' j n).d = (aux_sym_333 f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure aux_sym_2788 (f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → aux_sym_7787, 0 ≤ aux_decl_307 a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 (f j) a) + U
namespace aux_sym_2788
variable {L W : ℕ} {U : ℝ} (s : aux_sym_2788 f L W U) {a : Fin N → aux_sym_7787}
include s
theorem aux_le_lem_6814 (h : j + n ≤ L) : W ^ n ≤ (aux_sym_333 f j n).d ∧ (aux_sym_333 f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem mvpoly_le_lem_344 (h : j + n ≤ L) : (aux_sym_6987 f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (mvpoly_le_lem_146 _ _).trans ((s.aux_le_lem_6814 (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem aux_sym_9054 (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : AuxNs149 f j (n + t) a) (e : aux_decl_307 (aux_sym_1032 f j a (n + t)) ≤ W ^ t * V + U) :
    aux_decl_307 (aux_sym_1032 f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem aux_sym_5037 {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : AuxNs149 f j n a) (e : aux_decl_307 (aux_sym_1032 f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    aux_decl_307 (aux_sym_1032 f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.aux_sym_9054 t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem aux_sym_10448 (h : j + n ≤ L) (k : AuxNs149 f j n a) (e : aux_decl_307 (aux_sym_1032 f j a n) ≤ U + U) : aux_sym_10453 (aux_sym_333 f j n) (U + U) a :=
  ⟨k.aux_sym_333.1, s.aux_sym_5037 (zero_le_one.trans s.one) h k e n.zero_le, k.aux_sym_333.2 ▸ e⟩
theorem aux_decl_176 (h : j + n ≤ L) (k : AuxNs149 f j n a) : aux_sym_2464 (aux_sym_333 f j n) U a :=
  ⟨k.aux_sym_333.1, k.aux_sym_333.2 ▸ s.aux_sym_5037 (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end aux_sym_2788

end aux_sym_10004.K
