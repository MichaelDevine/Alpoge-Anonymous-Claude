import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe27
import Proofs.NumberField.NumberFieldPolyFinrankLe33

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078.aux_sym_3096 MvPolynomial Height
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht)
open aux_sym_2832.aux_sym_7288.aux_sym_2880 (aux_sym_9766 aux_le_lem_3373 aux_le_lem_1191 aux_sym_8026)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem AuxStruct76.mono (h : AuxStruct76 X Z z I P) (l : X ≤ Y) : AuxStruct76 Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem AuxStruct76.map {K : Type} [Field K] (h : AuxStruct76 X Z z I P) (φ : F →+* K) : AuxStruct76 X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((aeval_eq_of_mvpoly_ring_hom_lem_30 (v := 0) φ f).1.trans e)), h.sz,
    fun j => (aeval_eq_of_mvpoly_ring_hom_lem_30 (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((aeval_eq_of_mvpoly_ring_hom_lem_30 (v := 0) φ _).1.trans e)), h.free⟩
theorem aeval_eq_of_derivation_mvpoly_lem_4 (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = aux_sym_3308 z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aux_lem_13682]; simp
  | add p q hp hq => rw [map_add, map_add, aux_lem_16951, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, aux_lem_28156, hp, aeval_X, aux_lem_24532]; rfl
theorem sum_eq_of_mvpoly_aeval_lem (sep : ∀ j, aeval (z ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, aux_sym_3308 z v (rename (aux_sym_8995 I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * aux_decl_24 z I P s j := by
  simp only [aux_decl_24, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((mvpoly_aeval_eq_of_option_lem_3 v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem eq_of_mvpoly_lem_77 [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    aux_decl_24 z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [aux_decl_24, h, e, Pi.single_apply, eq_comm]

theorem aux_lem_2892 : aux_sym_8992 := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m aux_sym_5944
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := aux_sym_7960 (h.map φ) hY m aux_sym_5944
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (aeval_eq_of_mvpoly_ring_hom_lem_30 (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * aux_decl_24 ζ I P s j) → ∀ f, aeval ζ f = 0 → aux_sym_3308 ζ v f = 0 := fun v aux_sym_6589 f e => by
    obtain ⟨δ, hδ⟩ := AuxNs4558.aux_sym_1107 _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := sum_eq_of_mvpoly_aeval_lem sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← aeval_eq_of_derivation_mvpoly_lem_4, b _ (of_mvpoly_lem_49 (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [aux_sym_6589 j, this]
    rw [this, ← aeval_eq_of_derivation_mvpoly_lem_4, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 h_step_24746 f e => (aeval_eq_of_mvpoly_lem_152 _ _).trans
    (key _ (sum_eq_of_mvpoly_aeval_lem sep fun j => (aeval_eq_of_mvpoly_lem_152 _ _).symm.trans (h_step_24746 j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ aux_sym_8995 I j) (pderiv none (P j)) ≠ 0) →
      aeval y (aux_sym_3308 MvPolynomial.X (fun l => -rename (aux_sym_8995 I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (aux_sym_8995 I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ aux_sym_8995 I j) (pderiv none (P j))) * aux_sym_3308 y (aux_decl_24 y I P s) f := fun K _ y hy => by
    rw [aeval_eq_of_mvpoly_lem_152, aux_sym_3308, aux_sym_3308, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, aux_decl_24, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [eq_of_mvpoly_lem_77 h.free]) f e)), ev⟩

variable [CharZero F]

theorem AuxStruct76.mem_of_card_lem_6 (h : AuxStruct76 Y Z z I P) (hY : aux_sym_6058 Y) (m : Fintype.card ι ≤ Y) (aux_sym_5944 : aux_sym_8248 20 Y ≤ Z) (s : σ) :
    aux_decl_24 z I P s ∈ submoduleFinsetAevalDef Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := aux_lem_2892 _ _ _ _ _ _ _ _ h hY m aux_sym_5944
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem AuxStruct23.aux_sym_10633 [Fintype γ] (h : AuxStruct23 X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    AuxStruct76 (aux_sym_8248 4 X) (aux_sym_8248 40 Y) z (Sum.elim J (c ∘ I)) P ∧ AuxStruct76 (aux_sym_8248 4 X) (aux_sym_8248 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ submoduleFinsetAevalDef Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (aux_sym_3620.aux_le_lem_8309 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := AuxNs643.aux_sym_10633 h.aux_sym_472 (le_trans (by norm_num) h.aux_sym_7269) (l.trans (aux_sym_3620.aux_le_lem_8309 40 Y)) c
  have e : X + X * X ≤ aux_sym_8248 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.aux_sym_7269
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • aux_decl_24 z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).mem_of_card_lem_6 (h.aux_sym_7269.mono l) (h.card.trans l)
      (aux_sym_3620.aux_le_lem_2757 (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, eq_of_mvpoly_lem_77 a.free]
  simp

theorem AuxStruct23.lift [Fintype γ] (h : AuxStruct23 X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ submoduleFinsetAevalDef (aux_sym_8248 4 X) (z ∘ e)) :
    ∃ v ∈ submoduleFinsetAevalDef Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.aux_sym_10633 e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.aux_lem_361 (sub_mem (aux_mem_lem_1408 (aux_le_lem_8982 h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem AuxStruct23.aux_mem_lem_2447 {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : AuxStruct23 X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ aux_sym_10817 (aux_sym_8248 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ aux_sym_10817 Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, aux_iff_lem_1940.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : AuxStruct297} [NumberField k]
theorem aux_sym_295 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem aux_sym_9449 (x : ι → k) : 0 ≤ ht x := (aux_sym_8026 x).symm ▸ Finset.sum_nonneg fun i _ => aux_le_lem_3373 _
theorem aux_sym_5261 (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [aux_sym_8026, aux_sym_8026]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => aux_sym_9766 (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => aux_le_lem_3373 _)
theorem aux_eq_lem_13384 (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [aux_sym_8026, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem card_sum_le_lem_10 {α : Type} (s : Finset α) (x : α → k) : aux_sym_9766 (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, aux_sym_9766 (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [aux_sym_9766, ← Finset.sum_div]
  rw [div_le_iff₀ aux_sym_295, add_mul, div_mul_cancel₀ _ aux_sym_295.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) aux_sym_295.le) _)
theorem aux_lem_10365 (x y : k) : aux_sym_9766 (x * y) ≤ aux_sym_9766 x + aux_sym_9766 y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) aux_sym_295.le).trans_eq (add_div _ _ _)
theorem aux_le_lem_311 (n : ℤ) : aux_sym_9766 (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, aux_sym_9766 (n : k) ≤ n := fun n => by simpa [aux_sym_9766] using card_sum_le_lem_10 (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [aux_sym_9766, logHeight₁_neg] using this n
theorem aeval_le_of_mvpoly_lem_11 (t : σ → k) {f : MvPolynomial σ ℤ} (h : aux_sym_10453 X f) :
    aux_sym_9766 (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := aux_sym_2249.aux_decl_233 _ _ _ _ h
  have t0 := aux_sym_9449 t
  rw [f.as_sum, map_sum]
  refine (card_sum_le_lem_10 _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [aeval_prod_eq_lem_2, eq_intCast]
    refine (aux_lem_10365 _ _).trans (add_le_add ((aux_le_lem_311 _).trans (h2 μ)) ((aux_sym_2832.aux_sym_7288.aux_sym_2880.sum_prod_le_lem_8 _).trans ?_))
    rw [aux_sym_8026, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [aux_sym_9766, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (aux_le_lem_3373 _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (card_le_of_mvpoly_lem_16 h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem AuxStruct76.ht {z : ι → k} (h : AuxStruct76 X Z z I P) (hX : aux_sym_6058 X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ aux_sym_8248 12 X * (aux_sym_2832.aux_sym_7288.ht (z ∘ I) + 1) := by
  have t0 := aux_sym_9449 (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ aux_sym_8248 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .aux_lem_283 (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [aux_sym_8026, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, aux_sym_9766 (((U (P j)).map (aux_sym_1037 (z ∘ I))).coeff i) ≤ K * (aux_sym_2832.aux_sym_7288.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact aeval_le_of_mvpoly_lem_11 _ (coeff_of_mvpoly_option_lem_4 (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((aeval_eval_eq_of_mvpoly_lem_57 (z ∘ aux_sym_8995 I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [aeval_eval_eq_of_mvpoly_lem_57, mvpoly_poly_eq_of_option_lem_3, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := aux_sym_1037 (z ∘ I))).trans (aux_sym_6619 (h.sz j))
  change ((U (P j)).map (aux_sym_1037 (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (aux_sym_1037 (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (aux_sym_1037 (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have aux_sym_7933 : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (aux_sym_2832.aux_sym_7288.K.finrank_log_le_of_number_field_lem_30 (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ aux_sym_7933, neg_add_cancel])) (aux_sym_295 (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ aux_sym_295.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (aux_lem_10365 (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (aux_sym_2832.aux_sym_7288.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * aux_sym_2832.aux_sym_7288.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem AuxStruct23.ht [Fintype γ] {z : ι → k} (h : AuxStruct23 X Y z) (c : γ → ι) (h0 : ∀ v ∈ submoduleFinsetAevalDef Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ aux_sym_8248 16 X * (aux_sym_2832.aux_sym_7288.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.aux_sym_10633 c
  have one : 1 ≤ aux_sym_8248 40 Y := le_trans (by norm_num) (((h.aux_sym_7269.aux_sym_8248 4).mono h.le).aux_sym_8248 40)
  have m := h.card.trans (aux_sym_3620.aux_le_lem_8309 4 X)
  have := a.ht (h.aux_sym_7269.aux_sym_8248 4) m ((Fintype.card_le_of_injective _ (aux_injective_lem_20 a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.aux_lem_361 (aux_mem_lem_1408 (aux_le_lem_8982 h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [aux_sym_3620.aux_eq_lem_8616, Sum.comp_elim, aux_eq_lem_13384, aux_sym_8026 (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (aux_sym_5261 (z ∘ c) (aux_injective_lem_20 b.ind one)) 1) (Nat.cast_nonneg _))
end

end AuxNs893.AuxNs643
