import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

section loc
variable {k : Type} [Field k] (v : AbsoluteValue k ℝ) {E : ℝ}
def AuxNs4682 (E : ℝ) : Prop := 1 ≤ E ∧ ∀ p q, v (p + q) ≤ E * max (v p) (v q)
variable {ν C : Type} [Fintype C] {ρ : ℕ} (row : ν → Fin ρ → k) (wt : ν → ℝ) (Q : Set ν)
def aux_sym_5458 (C : Type) [Fintype C] (b : ℝ) (r : Fin ρ → k) : Prop :=
  ∃ (A : C → k) (ι : C → ν), r = ∑ c, A c • row (ι c) ∧ ∀ c, ι c ∈ Q ∧ v (A c) * wt (ι c) ≤ b
def aux_sym_10920 (R : ℝ) : Prop := ∀ I : Fin ρ → ν, (∀ j, I j ∈ Q) → v (Matrix.of fun j => row (I j)).det ≤ R * ∏ j, wt (I j)
variable {v row wt Q}
theorem AuxNs4682.add (h : AuxNs4682 v E) {p q : k} {b : ℝ} (hp : v p ≤ b) (hq : v q ≤ b) : v (p + q) ≤ E * b :=
  (h.2 p q).trans (mul_le_mul_of_nonneg_left (max_le hp hq) (zero_le_one.trans h.1))
theorem AuxNs4682.aux_sym_39 (h : AuxNs4682 v E) {ι : Type} (t : Finset ι) (f : ι → k) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i ∈ t, v (f i) ≤ b) :
    v (∑ i ∈ t, f i) ≤ E ^ t.card * b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hb
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact h.add ((hf a (Finset.mem_insert_self _ _)).trans (le_mul_of_one_le_left hb (one_le_pow₀ h.1)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem aux_sym_5458.aux_sym_62 (c₀ : C) {j : ν} (hj : j ∈ Q) {b : ℝ} (hb : wt j ≤ b) (h0 : 0 ≤ b) : aux_sym_5458 v row wt Q C b (row j) := by
  classical
  refine ⟨Pi.single c₀ 1, fun _ => j, by rw [← Finset.sum_smul, Finset.sum_pi_single']; simp, fun c => ⟨hj, ?_⟩⟩
  by_cases e : c = c₀ <;> simp [e, hb, h0]
theorem matrix_det_le_lem_4 (h : AuxNs4682 v E) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ j, 0 ≤ wt j) (hM : aux_sym_10920 v row wt Q R) {b : Fin ρ → ℝ}
    (hb : ∀ j, 0 ≤ b j) {r : Fin ρ → Fin ρ → k} (hr : ∀ j, aux_sym_5458 v row wt Q C (b j) (r j)) :
    v (Matrix.of r).det ≤ E ^ Fintype.card (Fin ρ → C) * (R * ∏ j, b j) := by
  classical
  choose A ι e hA using hr
  have e1 : (Matrix.of r).det = ∑ J : Fin ρ → C, (∏ j, A j (J j)) * (Matrix.of fun j => row (ι j (J j))).det := by
    rw [funext e]
    refine ((Matrix.detRowAlternating (R := k) (n := Fin ρ)).toMultilinearMap.map_sum
      (fun j c => A j c • row (ι j c))).trans (Finset.sum_congr rfl fun J _ => ?_)
    exact MultilinearMap.map_smul_univ _ _ _
  rw [e1]
  refine h.aux_sym_39 _ _ (mul_nonneg hR (Finset.prod_nonneg fun j _ => hb j)) fun J _ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul_of_nonneg_left (hM _ fun j => (hA j _).1) (Finset.prod_nonneg fun j _ => v.nonneg _)).trans ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hR
  gcongr with j
  · exact fun j _ => mul_nonneg (v.nonneg _) (hw _)
  · exact (hA j _).2
theorem aux_sym_747 (p q : k) : ⨆ i, v (![p, q] i) = max (v p) (v q) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => v (![p, q] i)) (Set.finite_range _).bddAbove 1))
end loc

theorem aux_sym_3189 {ι : Type} (P : MvPolynomial ι ℚ) : ∃ (n : ℕ) (Q : Finset ℚ), ∀ (k : Type) [Field k] [Algebra ℚ k]
    (v : AbsoluteValue k ℝ) (E : ℝ) (x : ι → k), AuxNs4682 v E → (∀ i, v (x i) ≤ E) → (∀ q ∈ Q, v (algebraMap ℚ k q) ≤ E) →
      v (aeval x P) ≤ E ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨1, {a}, fun k _ _ v E x _ _ h => by rw [MvPolynomial.aeval_C, pow_one]; exact h a (by simp)⟩
  | add p q hp hq =>
    obtain ⟨n, Q, h⟩ := hp
    obtain ⟨n', Q', h'⟩ := hq
    refine ⟨n + n' + 1, Q ∪ Q', fun k _ _ v E x a b c => ?_⟩
    rw [map_add, pow_succ']
    exact a.add ((h k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
      ((h' k v E x a b fun q hq => c q (by simp [hq])).trans (pow_le_pow_right₀ a.1 (by omega)))
  | mul_X p i hp =>
    obtain ⟨n, Q, h⟩ := hp
    refine ⟨n + 1, Q, fun k _ _ v E x a b c => ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, pow_succ]
    exact mul_le_mul (h k v E x a b c) (b i) (v.nonneg _) (pow_nonneg (zero_le_one.trans a.1) _)

theorem aeval_eq_of_ring_hom_lem {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : ι → A)
    (P : MvPolynomial ι ℚ) : f (aeval x P) = aeval (fun i => f (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, RingHom.map_rat_algebraMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

instance (𝒰 : Ultrafilter ℕ) : CharZero (Germ (𝒰 : Filter ℕ) ℂ) :=
  charZero_of_injective_ringHom ((Germ.coeRingHom (𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective

variable (S : AuxNs2700)
abbrev aux_sym_5734 := ∀ m, S.k m
def aux_sym_8122 : aux_sym_5734 S →+* S.G :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun m => (algebraMap (S.k m) ℂ).comp (Pi.evalRingHom _ m))
variable {S}
theorem eventually_filter_iff_lem_2 {x y : aux_sym_5734 S} : aux_sym_8122 S x = aux_sym_8122 S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans (eventually_congr (.of_forall fun _ => Subtype.val_injective.eq_iff))
theorem aux_eq_lem_15406 (x : aux_sym_5734 S) : aux_sym_8122 S x⁻¹ = (aux_sym_8122 S x)⁻¹ := rfl
theorem aux_eq_lem_16217 (x y : aux_sym_5734 S) : aux_sym_8122 S (x / y) = aux_sym_8122 S x / aux_sym_8122 S y := by rw [div_eq_mul_inv, map_mul, aux_eq_lem_15406, div_eq_mul_inv]
theorem aux_eq_lem_15332 (x : aux_sym_5734 S) (n : ℤ) : aux_sym_8122 S (x ^ n) = aux_sym_8122 S x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, aux_eq_lem_15406, map_pow]
theorem eventually_filter_iff_lem_5 {x : aux_sym_5734 S} : aux_sym_8122 S x ≠ 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 := by
  rw [Ne, ← map_zero (aux_sym_8122 S), eventually_filter_iff_lem_2, Ultrafilter.eventually_not]
  rfl
theorem tendsto_nhds_iff_lem_3 {z : aux_sym_5734 S} : aux_sym_8122 S z ∈ S.o ↔ Tendsto (S.ht z) S.𝒰 (𝓝 0) :=
  ⟨fun ⟨x, e, h⟩ => h.congr' (((eventually_filter_iff_lem_2 (x := z) (y := x)).1 e).mono fun m hm => by simp only [AuxNs2700.ht, hm]),
    fun h => ⟨z, rfl, h⟩⟩
theorem finrank_complex_eq_of_number_field_lem (h0 : auxDef_6) (k : AuxStruct297) [NumberField k] (p q : k) (hq : q ≠ 0) :
    complexDef_631 (fun i => (![p, q] i : ℂ)) = Height.logHeight₁ (p / q) / Module.finrank ℚ k :=
  ((h0.1 (Fin 2) _).1 _ ⟨k, inferInstance, ![p, q], 1, one_ne_zero, fun e => hq (congrFun e 1), fun i => (one_mul _).symm,
    by rw [Height.logHeight₁_div_eq_logHeight, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1

def aux_sym_7274 {k ν : Type} [Field k] {ρ : ℕ} (aux_sym_6360 : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (j : ν) (i : Fin ρ) : k :=
  (if aux_sym_6360 j then ξ j else 1)⁻¹ * d i j
def aux_sym_9956 {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (aux_sym_6360 : ν → Bool) (ξ : ν → k) (j : ν) : ℝ :=
  if aux_sym_6360 j then 1 else max 1 (v (ξ j)) ^ 2
theorem aux_sym_1698 {k ν : Type} [Field k] (v : AbsoluteValue k ℝ) (aux_sym_6360 : ν → Bool) (ξ : ν → k) (j : ν) : 0 < aux_sym_9956 v aux_sym_6360 ξ j := by
  unfold aux_sym_9956
  split_ifs <;> positivity

theorem matrix_det_ne_zero_of_exp_lem_2 {k ν τ : Type} [Field k] [Fintype ν] [Fintype τ] {ρ a n : ℕ} (ha : 0 < a) (v : AbsoluteValue k ℝ)
    (aux_sym_6360 : ν → Bool) (ξ : ν → k) (d : Fin ρ → ν → k) (t : τ → k) {y y' : k} (hy : y' ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (aux_sym_6589 : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) {Q : Set ν} (hQ : ∀ j ∈ Q, aux_sym_6360 j = true → ξ j ≠ 0)
    (h : ∀ E R, AuxNs4682 v E → (∀ x, v (t x) ≤ E) → 0 ≤ R → aux_sym_10920 v (aux_sym_7274 aux_sym_6360 ξ d) (aux_sym_9956 v aux_sym_6360 ξ) Q R →
      v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) :
    ∃ I : Fin ρ → ν, (∀ j, I j ∈ Q) ∧ (Matrix.of fun i j => d i (I j)).det ≠ 0 ∧
      Real.log (max (v y) (v y')) - n * ∑ x, posLog (v (t x)) ≤ a * (Real.log (v (Matrix.of fun i j => d i (I j)).det) -
        ∑ j, if aux_sym_6360 (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) + n * s := by
  have p0 : ∀ x, 0 ≤ posLog (v (t x)) := fun _ => Real.posLog_nonneg
  have p1 : 0 ≤ ∑ x, posLog (v (t x)) := Finset.sum_nonneg fun x _ => p0 x
  have h' := fun R => h (Real.exp (s + ∑ x, posLog (v (t x)))) R ⟨Real.one_le_exp (by linarith), fun p q =>
    (aux_sym_6589 p q).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (le_max_of_le_left (v.nonneg _)))⟩
    fun x => (Real.le_exp_log _).trans (Real.exp_le_exp.2 (by
      have a1 := Finset.single_le_sum (fun x _ => p0 x) (Finset.mem_univ x)
      have a2 : Real.log (v (t x)) ≤ posLog (v (t x)) := le_max_right _ _
      linarith))
  have aux_sym_3129 := v.pos hy
  have aux_sym_6643 : ∀ I : Fin ρ → ν, 0 < ∏ j, aux_sym_9956 v aux_sym_6360 ξ (I j) := fun I => Finset.prod_pos fun j _ => aux_sym_1698 _ _ _ _
  obtain ⟨I, hI, hm⟩ := Set.exists_max_image {I : Fin ρ → ν | ∀ j, I j ∈ Q}
    (fun I => v (Matrix.of fun j => aux_sym_7274 aux_sym_6360 ξ d (I j)).det / ∏ j, aux_sym_9956 v aux_sym_6360 ξ (I j)) (Set.toFinite _) (by
      by_contra hn
      have := (h' 0 le_rfl fun I hI => absurd ⟨I, hI⟩ hn).2
      rw [zero_pow ha.ne', mul_zero] at this
      linarith)
  have h1 := h' _ (div_nonneg (v.nonneg _) (aux_sym_6643 I).le) fun J aux_sym_5952 => (div_le_iff₀ (aux_sym_6643 J)).1 (hm J aux_sym_5952)
  have e1 : (Matrix.of fun j => aux_sym_7274 aux_sym_6360 ξ d (I j)).det =
      (∏ j, (if aux_sym_6360 (I j) then ξ (I j) else 1)⁻¹) * (Matrix.of fun i j => d i (I j)).det := by
    rw [← Matrix.det_transpose]
    exact Matrix.det_mul_row _ (Matrix.of fun i j => d i (I j))
  rw [e1] at h1
  have d0 : (Matrix.of fun i j => d i (I j)).det ≠ 0 := fun e => by
    have := h1.2
    rw [e, mul_zero, map_zero, zero_div, zero_pow ha.ne', mul_zero] at this
    linarith
  have n0 : ∀ j, v (if aux_sym_6360 (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := fun j => v.ne_zero (inv_ne_zero (by
    split_ifs with e
    · exact hQ _ (hI j) e
    · exact one_ne_zero))
  refine ⟨I, hI, d0, ?_⟩
  have n1 : ∏ j, v (if aux_sym_6360 (I j) then ξ (I j) else 1)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => n0 j
  have h2 := Real.log_le_log (lt_max_of_lt_right aux_sym_3129) (max_le h1.1 h1.2)
  rw [map_mul, map_prod, Real.log_mul (by positivity) (pow_ne_zero _ (div_ne_zero (mul_ne_zero n1 (v.ne_zero d0)) (aux_sym_6643 I).ne')),
    Real.log_pow, Real.log_pow, Real.log_exp, Real.log_div (mul_ne_zero n1 (v.ne_zero d0)) (aux_sym_6643 I).ne',
    Real.log_mul n1 (v.ne_zero d0), Real.log_prod fun j _ => n0 j, Real.log_prod fun j _ => (aux_sym_1698 _ _ _ _).ne'] at h2
  have e2 : ∑ j, (if aux_sym_6360 (I j) then Real.log (v (ξ (I j))) else 2 * posLog (v (ξ (I j)))) =
      ∑ j, Real.log (aux_sym_9956 v aux_sym_6360 ξ (I j)) - ∑ j, Real.log (v (if aux_sym_6360 (I j) then ξ (I j) else 1)⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold aux_sym_9956
    split_ifs <;> simp [Real.posLog_eq_log_max_one (v.nonneg _)]
  rw [e2]
  linarith

theorem option_sum_eq_lem {τ : Type} [Fintype τ] (n : ℕ) (f : Option τ → ℝ) :
    ∑ b : Option τ, ((b.elim 1 fun _ => -(n : ℤ) : ℤ) : ℝ) * f b = f none - n * ∑ x, f (some x) := by
  simp [Fintype.sum_option, Finset.mul_sum, sub_eq_add_neg]
theorem aux_lem_21066 {a b c n ε h : ℝ} (hh : 0 < h) (h1 : a - n * b ≤ ε / 2 * h) (e : c = b / h) (h2 : n * c < ε / 2) :
    a / h < ε := by
  rw [e, ← mul_div_assoc, div_lt_iff₀ hh] at h2
  rw [div_lt_iff₀ hh]
  linarith

theorem mem_of_intermediate_field_derivation_lem_9 (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) (k₀ : Subfield S.G) (hk : ↑k₀ = S.o) {ν τ : Type} [Fintype ν] [Fintype τ]
    {ρ : ℕ} (a n : ℕ) (ha : 0 < a) (ξ : ν → aux_sym_5734 S) (δ : Fin ρ → Derivation k₀ S.G S.G) (d : Fin ρ → ν → aux_sym_5734 S)
    (aux_sym_6360 : ν → Bool) (aux_sym_8494 : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ) (hO : ∀ j, aux_sym_8122 S (ξ j) ∈ S.AuxStruct4)
    (aux_sym_6778 : Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => aux_sym_8122 S (ξ j))) = ρ)
    (hd : ∀ i j, δ i (aux_sym_8122 S (ξ j)) = aux_sym_8122 S (d i j)) (hW : ∀ m, @aux_sym_7418 (S.k m) (S.aux_sym_1319 m) (aux_sym_8494 m) (w m))
    (hw : Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0)) (t : τ → aux_sym_5734 S) (ht : ∀ x, aux_sym_8122 S (t x) ∈ k₀) (y y' : aux_sym_5734 S)
    (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ v : AbsoluteValue (S.k m) ℝ, ∃ Q : Set ν,
      (∀ j ∈ Q, aux_sym_6360 j = true → ξ j m ≠ 0 ∧ ∀ O : ValuationSubring ℂ, (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) →
        ¬ aux_sym_8494 m O → v (ξ j m) = 1) ∧ ∀ E R, AuxNs4682 v E → (∀ x, v (t x m) ≤ E) → 0 ≤ R →
        aux_sym_10920 v (aux_sym_7274 aux_sym_6360 (ξ · m) fun i j => d i j m) (aux_sym_9956 v aux_sym_6360 (ξ · m)) Q R →
          v (y m) ≤ E ^ n * R ^ a ∧ v (y' m) ≤ E ^ n * R ^ a) : aux_sym_8122 S y / aux_sym_8122 S y' ∈ k₀ := by
  have key := h_step_41160 S k₀ ν (Option τ) (fun _ => Fin 2) ρ a n ξ δ d
    (fun m b => b.elim ![y m, y' m] fun x => ![t x m, 1]) (fun b => b.elim 1 fun _ => -n) aux_sym_8494 w hk.le hO aux_sym_6778 hd hW hw
    (h.mono fun m hm => ⟨by
      rintro (_ | x) e
      · exact hm.1 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1), fun v s hs aux_sym_6589 => by
      obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := hm.2 v
      obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := matrix_det_ne_zero_of_exp_lem_2 ha v aux_sym_6360 (ξ · m) (fun i j => d i j m) (t · m) hm.1 hs aux_sym_6589
        (fun j hj e => (aux_sym_1323 j hj e).1) aux_sym_1492
      refine ⟨I, fun j => aux_sym_6360 (I j), aux_sym_4725, fun j => aux_sym_1323 _ (aux_sym_7635 j), le_trans (le_of_eq ?_) aux_sym_5959⟩
      refine (option_sum_eq_lem n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (aux_sym_747 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (aux_sym_747 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]⟩)
  rw [← aux_eq_lem_16217, ← SetLike.mem_coe, hk, tendsto_nhds_iff_lem_3]
  have t0 : Tendsto (fun m => n * ∑ x, S.ht (t x) m) S.𝒰 (𝓝 0) := by
    have := (tendsto_finset_sum Finset.univ fun x _ => tendsto_nhds_iff_lem_3.1 (hk.le (ht x))).const_mul (n : ℝ)
    rwa [Finset.sum_const_zero, mul_zero] at this
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun m => hb.trans_le ?_, fun ε hε => ?_⟩
  · have := S.aux_sym_1319 m
    exact div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (S.pos m).le
  filter_upwards [key (ε / 2) (by linarith), (tendsto_order.1 t0).2 (ε / 2) (by linarith), h] with m a1 a2 a3
  have := S.aux_sym_1319 m
  refine lt_of_eq_of_lt (congrArg (· / S.h m) (finrank_complex_eq_of_number_field_lem h0 _ _ _ a3.1).symm)
    (aux_lem_21066 (S.pos m) ((option_sum_eq_lem n _).ge.trans a1) ?_ a2)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => congrArg (· / S.h m) ((finrank_complex_eq_of_number_field_lem h0 _ (t x m) 1 one_ne_zero).trans (by rw [div_one])).symm

end aux_sym_2832.aux_sym_7288.aux_sym_2880
