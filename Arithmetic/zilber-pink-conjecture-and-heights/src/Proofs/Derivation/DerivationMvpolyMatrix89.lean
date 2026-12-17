import Proofs.NumberField.NumberFieldMvpolyPoly134
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq55

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_3900
open Matrix MvPolynomial Function
open aux_sym_2832.aux_sym_7288 (aux_sym_5461)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def aux_sym_7723 : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def aux_sym_5331 (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (aux_sym_5331 L a)
def aux_sym_3628 (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma aeval_eq_lem_39 (h : a ∈ aux_sym_7723 L) : aeval Subtype.val (aux_sym_5331 L a) = a := invFun_eq h
lemma aux_lem_22892 (h : a ∈ L) : a ∈ aux_sym_7723 L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma aux_sym_3628.aux_sym_5331 (h : aux_sym_3628 y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, aeval_eq_lem_39 (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma aux_sym_3628.val (h : aux_sym_3628 y) (a : L) : ev y a.1 = y a := by simpa using h.aux_sym_5331 (X a)
lemma aux_sym_3628.comp (h : aux_sym_3628 y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ aux_sym_7723 L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := aux_sym_5461 (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => aux_sym_3900.aux_sym_5331 L (x i)) G
  simp only [aeval_eq_lem_39 (m _)] at this
  rw [show aeval x G = _ from this, h.aux_sym_5331]
  exact (aux_sym_5461 (aeval y) _ G).symm
lemma aux_sym_3628.mul (h : aux_sym_3628 y) (ha : a ∈ aux_sym_7723 L) (hb : b ∈ aux_sym_7723 L) : ev y (a * b) = ev y a * ev y b := by
  have := h.aux_sym_5331 (aux_sym_3900.aux_sym_5331 L a * aux_sym_3900.aux_sym_5331 L b)
  rwa [map_mul, map_mul, aeval_eq_lem_39 ha, aeval_eq_lem_39 hb] at this
lemma aux_sym_3628.aux_decl_262 (h : aux_sym_3628 y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ aux_sym_7723 L) (m' : ∀ i, x' i ∈ aux_sym_7723 L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.aux_sym_5331 (∑ i, aux_sym_3900.aux_sym_5331 L (x i) * aux_sym_3900.aux_sym_5331 L (x' i))
  simp only [map_sum, map_mul, aeval_eq_lem_39 (m _), aeval_eq_lem_39 (m' _)] at this
  exact this
lemma aux_sym_3628.det (h : aux_sym_3628 y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ aux_sym_7723 L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure aux_sym_5849 (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma aux_sym_3628.aux_sym_2124 {L : Set K} {y : L → F} (h : aux_sym_3628 y) (u : AbsoluteValue F ℝ) : aux_sym_5849 (aux_sym_7723 L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.aux_sym_5331 0, by simpa using congrArg u (h.aux_sym_5331 1), by simpa using congrArg u (h.aux_sym_5331 (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma aux_sym_5849.aux_decl_100 (V : aux_sym_5849 R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma aux_sym_5849.pow (V : aux_sym_5849 R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.aux_decl_100 (Finset.range n) fun _ => m
lemma aux_sym_5849.aux_decl_130 (V : aux_sym_5849 R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def aux_sym_2727 (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def aux_decl_266 (x : Fin s → K) (b : Fin s) (q : K) : K := aux_sym_2727 δ (update x b q) / aux_sym_2727 δ x
def aux_sym_9569 (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => aux_decl_266 δ x b (aux_sym_9569 x l q)
def aux_sym_899 (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => aux_sym_899 L₀ n ∪ Set.image2 (fun x x' => aux_sym_2727 δ x / aux_sym_2727 δ x') {x | ∀ a, x a ∈ aux_sym_899 L₀ n} {x | ∀ a, x a ∈ aux_sym_899 L₀ n}
structure AuxStruct23 (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ aux_sym_899 δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ aux_sym_899 δ L₀ n) → v (aux_sym_2727 δ x') ≤ v (aux_sym_2727 δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (aux_sym_899 δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma aux_lem_535 (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) (h' : ∀ a, x' a ∈ aux_sym_899 δ L₀ n) : aux_sym_2727 δ x / aux_sym_2727 δ x' ∈ aux_sym_899 δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma aux_mem_lem_2317 (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) (hq : q ∈ aux_sym_899 δ L₀ n) (b a : Fin s) : update x b q a ∈ aux_sym_899 δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma aux_mem_lem_1232 (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) (hq : q ∈ aux_sym_899 δ L₀ n) (b : Fin s) : aux_decl_266 δ x b q ∈ aux_sym_899 δ L₀ (n + 1) :=
  aux_lem_535 (aux_mem_lem_2317 h hq b) h
lemma aux_sym_7336 (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) (hq : q ∈ aux_sym_899 δ L₀ n) : ∀ l, aux_sym_9569 δ x l q ∈ aux_sym_899 δ L₀ (n + l.length)
  | [] => hq
  | b :: l => aux_mem_lem_1232 (fun a => mono (Nat.le_add_right _ _) (h a)) (aux_sym_7336 h hq l) b
lemma aux_eq_lem_3546 (h : aux_sym_2727 δ x ≠ 0) (b : Fin s) (q : K) : aux_decl_266 δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [aux_decl_266, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma aux_sym_159 (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    aux_sym_2727 δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * aux_sym_2727 δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [aux_sym_2727, aux_sym_2727, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ aux_sym_899 δ L₀ n ∧ v (x' a) ≤ 1) : v (aux_sym_2727 δ x') ≤ v (aux_sym_2727 δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : AuxStruct23 δ L₀ w)
include S
lemma AuxStruct23.aux_sym_9607 : ∀ n, (aux_sym_899 δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (AuxStruct23.aux_sym_9607 n).union ((Set.Finite.pi' fun _ => AuxStruct23.aux_sym_9607 n).image2 _ (Set.Finite.pi' fun _ => AuxStruct23.aux_sym_9607 n))
lemma AuxStruct23.inv' : ∀ n, ∀ a ∈ aux_sym_899 δ L₀ n, a⁻¹ ∈ aux_sym_899 δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (AuxStruct23.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact aux_lem_535 h' h
lemma AuxStruct23.mem' (n : ℕ) (a : Fin s) : w a ∈ aux_sym_899 δ L₀ n := mono n.zero_le (S.mem a)
lemma AuxStruct23.aux_sym_62 : aux_sym_2727 δ w = 1 := by rw [aux_sym_2727, S.dual, det_one]
lemma AuxStruct23.aux_sym_6734 (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) : aux_sym_2727 δ x ∈ aux_sym_899 δ L₀ (n + 1) := by
  simpa [S.aux_sym_62] using aux_lem_535 h (S.mem' n)
lemma AuxStruct23.aux_lem_18731 (hq : q ∈ aux_sym_899 δ L₀ n) (a : Fin s) : δ a q ∈ aux_sym_899 δ L₀ (n + 1) := by
  have := aux_mem_lem_1232 (S.mem' n) hq a
  rwa [aux_eq_lem_3546 (S.aux_sym_62.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma AuxStruct23.aux_eq_lem_2613 (h : aux_sym_2727 δ x ≠ 0) : (of fun b a => aux_decl_266 δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact aux_eq_lem_3546 h b _
lemma AuxStruct23.sum_lem_263 (h : aux_sym_2727 δ x ≠ 0) (b : Fin s) (q : K) : aux_decl_266 δ x b q = ∑ a, aux_decl_266 δ x b (w a) * δ a q := by
  rw [aux_eq_lem_3546 h, ← S.aux_eq_lem_2613 h]; rfl
variable (V : aux_sym_5849 R v) (hR : ∀ a ∈ aux_sym_899 δ L₀ (n + 1), a ∈ R)
include V
lemma AuxStruct23.aux_sym_233 (t : Top δ L₀ v n x) : 0 < v (aux_sym_2727 δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.aux_sym_62, V.one, zero_mul] at this
  linarith
include hR
lemma AuxStruct23.prod_eq_lem_19 (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ aux_sym_899 δ L₀ n) ∧
    v (aux_sym_2727 δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (aux_sym_2727 δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ aux_sym_899 δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [aux_sym_159 p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.aux_sym_6734 m)), V.aux_decl_100 _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma AuxStruct23.small (hq : q ∈ aux_sym_899 δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.aux_decl_130 (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma AuxStruct23.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ aux_sym_899 δ L₀ n) => S.prod_eq_lem_19 V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, aux_sym_4537⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ aux_sym_899 δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (aux_sym_2727 δ x))
    ((Set.Finite.pi' fun _ => S.aux_sym_9607 n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (aux_sym_4537 _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma AuxStruct23.aux_sym_3864 {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ aux_sym_899 δ L₀ j) (aux_sym_1323 : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (aux_sym_9569 δ x l q) ≤ (v (aux_sym_2727 δ x') / v (aux_sym_2727 δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.aux_sym_233 V t
  have o : 1 ≤ v (aux_sym_2727 δ x') / v (aux_sym_2727 δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (aux_sym_1323.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := aux_mem_lem_2317 m (mono hl' (aux_sym_7336 (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [aux_sym_9569, aux_decl_266, div_eq_mul_inv, V.mul _ (hR _ (S.aux_sym_6734 u)) _ (hR _ (S.inv' _ _ (S.aux_sym_6734 m))),
      V.aux_decl_130 (hR _ (S.aux_sym_6734 m)) (hR _ (S.inv' _ _ (S.aux_sym_6734 m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end aux_sym_6671.Z.aux_sym_3900
