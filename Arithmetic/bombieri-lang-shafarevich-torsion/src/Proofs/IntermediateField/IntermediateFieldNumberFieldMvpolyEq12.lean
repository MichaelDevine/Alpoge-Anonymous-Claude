import Proofs.NumberField.NumberFieldMvpolySubmoduleLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace27
import Proofs.NumberField.NumberFieldPlaceFinrankEq17
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.X
open MvPolynomial Module Finset
open NumberField Height aux_sym_10004.K
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem finrank_eq_of_number_field_ring_hom_lem_3 {L : Type} [Field L] [NumberField L] (j : L →+* aux_sym_7787) (x : ι → L) : aux_decl_70 (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := AuxNs604.M.aux_lem_6705 _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [aux_decl_70, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem number_field_ring_hom_eq_lem_3 (x : ι → aux_sym_7787) (y : κ → aux_sym_7787) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* aux_sym_7787)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, aux_sym_1319 _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem aux_sym_7400 (x : ι → aux_sym_7787) : 0 ≤ aux_decl_70 x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem aux_sym_7893 (x y : ι → aux_sym_7787) : aux_decl_70 (x * y) ≤ aux_decl_70 x + aux_decl_70 y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := number_field_ring_hom_eq_lem_3 x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, finrank_eq_of_number_field_ring_hom_lem_3, finrank_eq_of_number_field_ring_hom_lem_3, finrank_eq_of_number_field_ring_hom_lem_3, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem aux_le_lem_1506 (f : κ → ι) (x : ι → aux_sym_7787) : aux_decl_70 (x ∘ f) ≤ aux_decl_70 x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := number_field_ring_hom_eq_lem_3 x x
  rw [Function.comp_assoc, finrank_eq_of_number_field_ring_hom_lem_3, finrank_eq_of_number_field_ring_hom_lem_3]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem aux_eq_lem_5910 (x : ι → aux_sym_7787) {c : aux_sym_7787} (h : c ≠ 0) : aux_decl_70 (c • x) = aux_decl_70 x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := number_field_ring_hom_eq_lem_3 x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, finrank_eq_of_number_field_ring_hom_lem_3, finrank_eq_of_number_field_ring_hom_lem_3,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem eval_le_lem_14 (y : κ → aux_sym_7787) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    aux_decl_70 (fun i => eval y (monomial (α i) 1)) ≤ a * aux_decl_70 y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := number_field_ring_hom_eq_lem_3 y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], finrank_eq_of_number_field_ring_hom_lem_3, finrank_eq_of_number_field_ring_hom_lem_3, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (aux_lem_31587 y a α h) (Nat.cast_nonneg _)
theorem finrank_eq_lem_77 {L : Type} [Field L] [NumberField L] (j : L →+* aux_sym_7787) (u : L) : aux_decl_69 (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← finrank_eq_of_number_field_ring_hom_lem_3 j, aux_decl_69]
  congr 1
  funext i
  fin_cases i <;> simp
theorem aux_eq_lem_11994 (u : aux_sym_7787) (m : ℕ) : aux_decl_69 (u ^ m) = m * aux_decl_69 u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := number_field_ring_hom_eq_lem_3 (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, finrank_eq_lem_77, finrank_eq_lem_77, logHeight₁_pow, mul_div_assoc]
theorem aux_le_lem_4789 (a : Fin N → aux_sym_7787) (l) : aux_decl_69 (a l) ≤ aux_decl_307 a :=
  le_of_eq_of_le (congrArg aux_decl_70 (funext fun i => by fin_cases i <;> rfl)) (aux_le_lem_1506 ![l.succ, 0] (aux_sym_41 a))
theorem aux_sym_7119 (a : Fin N → aux_sym_7787) {H : ℝ} (h : ∀ l, aux_decl_69 (a l) ≤ H) : aux_decl_307 a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), aux_decl_70 (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using eval_le_lem_14 (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (aux_sym_7893 _ _).trans (add_le_add ((aux_le_lem_1506 _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg aux_decl_70 (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : aux_sym_7787)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [aux_sym_41, (Fin.succ_ne_zero _).symm]
theorem aux_lem_6870 : aux_sym_7776 := by
  refine ⟨fun L ι _ _ _ => finrank_eq_of_number_field_ring_hom_lem_3, fun N a => ⟨aux_sym_7400 _, aux_le_lem_4789 a, fun _ => aux_sym_7119 a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : aux_sym_7787, aux_decl_69 (a - b + c) ≤ aux_decl_69 a + aux_decl_69 b + aux_decl_69 c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := number_field_ring_hom_eq_lem_3 ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, finrank_eq_lem_77, finrank_eq_lem_77, finrank_eq_lem_77, finrank_eq_lem_77, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (finrank_eq_lem_77 (Rat.castHom aux_sym_7787) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev aux_sym_7730 (N : ℕ) := (Fin N → aux_sym_7787) × (Fin N → aux_sym_7787)
def aux_sym_2598 : aux_sym_3199 N →ₐ[aux_sym_7787] aux_sym_7730 N → aux_sym_7787 := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def aux_sym_1448 (N p q : ℕ) : Submodule aux_sym_7787 (aux_sym_3199 N) := Submodule.span aux_sym_7787
  {G | ∃ A B : aux_sym_918 N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev AuxNs5377 (N p q : ℕ) : Submodule aux_sym_7787 (aux_sym_7730 N → aux_sym_7787) := (aux_sym_1448 N p q).map aux_sym_2598.toLinearMap
variable {p q p' q' : ℕ}
theorem aux_sym_4375 (h : p ≤ p') (h' : q ≤ q') : aux_sym_1448 N p q ≤ aux_sym_1448 N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem mvpoly_le_lem_131 {G} (h : G ∈ aux_sym_1448 N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional aux_sym_7787 (aux_sym_1448 N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (mvpoly_le_lem_131 h)
theorem aux_mem_lem_408 {φ ψ} (h : φ ∈ AuxNs5377 N p q) (h' : ψ ∈ AuxNs5377 N p' q') : φ * ψ ∈ AuxNs5377 N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ aux_sym_1448 N _ _) (Submodule.mul_mem_mul h h'), map_mul aux_sym_2598 _ _⟩
  rw [aux_sym_1448, aux_sym_1448, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem eval_mem_of_mvpoly_lem_6 {A B : aux_sym_918 N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ AuxNs5377 N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [aux_sym_2598, eval_rename, Function.comp_def]⟩
theorem aux_mem_lem_507 {φ} (h : φ ∈ AuxNs5377 N p q) (e : ℕ) : φ ^ e ∈ AuxNs5377 N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using eval_mem_of_mvpoly_lem_6 (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact aux_mem_lem_408 ih h

theorem mvpoly_le_lem_146 {G : AuxNs223 aux_sym_7787 N} (h : G.IsHomogeneous p) : (aeval (aux_sym_41 X) G : aux_sym_918 N).totalDegree ≤ p := by
  rw [aux_lem_8705 h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (aux_sym_5412.aux_sym_377.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [aux_sym_41]
theorem aux_eq_lem_1660 (x : Fin N → aux_sym_7787) (G : AuxNs223 aux_sym_7787 N) : eval x (aeval (aux_sym_41 X) G : aux_sym_918 N) = eval (aux_sym_41 x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem mvpoly_submodule_ne_zero_lem (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (a b : ℕ) (h : a = 0 ∨ aux_sym_9404 N Φ.d ≤ b) :
    ∃ g : aux_sym_5412 (Fin (N + 1)) a × aux_sym_5412 (Fin (N + 1)) b → aux_sym_918 N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : aux_sym_918 N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span aux_sym_7787 (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → aux_decl_70 (fun i => eval x (g i)) ≤ a * aux_decl_307 (aux_sym_47 Φ x) + b * aux_decl_307 x := by
  let Ψ : aux_sym_328 aux_sym_7787 N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.aux_ne_zero_lem_715 c (funext h)⟩
  have sp := submodule_eq_lem_27 Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (aux_sym_41 X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact mvpoly_le_lem_146 (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := AuxNs.mvpoly_aeval_eq_lem_129 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (aux_sym_41 X) : _ →ₐ[aux_sym_7787] aux_sym_918 N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show aux_sym_41 X ∘ Fin.succ = (X : _ → aux_sym_918 N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.aux_sym_47 (aux_sym_41 x) = den Φ x • aux_sym_41 (aux_sym_47 Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [aux_eq_lem_1660, eval_eq_lem_134]
    refine (aux_sym_7893 _ _).trans (add_le_add ((eval_le_lem_14 _ _ _ fun i : _ × _ => aux_sym_5412.aux_sym_377.1 i.1.2).trans_eq ?_)
      (eval_le_lem_14 _ _ _ fun i : _ × _ => aux_sym_5412.aux_sym_377.1 i.2.2))
    rw [e1, aux_eq_lem_5910 _ hx, aux_decl_307]

theorem aux_sym_6674 (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N) (a b a' b' : ℕ) (h : a = 0 ∨ aux_sym_9404 N Φ.d ≤ b) (h' : a' = 0 ∨ aux_sym_9404 N Φ'.d ≤ b') :
    ∃ g : (aux_sym_5412 (Fin (N + 1)) a × aux_sym_5412 (Fin (N + 1)) b) × aux_sym_5412 (Fin (N + 1)) a' × aux_sym_5412 (Fin (N + 1)) b' → aux_sym_7730 N → aux_sym_7787,
      Submodule.span aux_sym_7787 (Set.range g) = AuxNs5377 N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : aux_sym_7730 N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        aux_decl_70 (fun i => g i z) ≤ a * aux_decl_307 (aux_sym_47 Φ z.1) + b * aux_decl_307 z.1 + (a' * aux_decl_307 (aux_sym_47 Φ' z.2) + b' * aux_decl_307 z.2) := by
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := mvpoly_submodule_ne_zero_lem Φ a b h
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := mvpoly_submodule_ne_zero_lem Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (aux_sym_7893 _ _).trans (add_le_add ((aux_le_lem_1506 Prod.fst _).trans (aux_sym_8244 _ x)) ((aux_le_lem_1506 Prod.snd _).trans (aux_sym_2616 _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact eval_mem_of_mvpoly_lem_6 (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [aux_sym_2598, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {ξ η : Fin N → Ω}
def AuxNs2627 (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (aux_sym_7730 N)) : Prop :=
  ∀ G ∈ aux_sym_1448 N p q, (∀ z ∈ Z, aux_sym_2598 G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem AuxNs2627.le {Z} (h : AuxNs2627 ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : AuxNs2627 ξ η p q Z := fun G g => h G (aux_sym_4375 a b g)
theorem AuxNs2627.aux_sym_1626 {Z Z'} (h : AuxNs2627 ξ η p q Z) (h' : AuxNs2627 ξ η p q Z') : ∀ φ ∈ AuxNs5377 N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem ne_zero_of_mvpoly_aeval_lem_5 {k : ℕ} {P} (h : AuxNs4233 ξ η k P) {Q : aux_sym_3199 N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, AuxNs2627 ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ aux_sym_2598 Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := aux_lem_2050 (aux_sym_1448 N p q) aux_sym_2598.toLinearMap
    {z | (P z.1 z.2 ∧ aux_sym_2598 Q z ≠ 0) ∧ aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, aux_sym_7858⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_131 g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at aux_sym_7858
  exact aux_sym_7858.1 (b G g c (x, y) ⟨⟨e1, aux_sym_7858.2⟩, e2⟩)
theorem AuxNs2627.aux_sym_332 {Z} (h : AuxNs2627 ξ η p q Z) : AuxNs604.aux_sym_332 (AuxNs5377 N p q) Z = finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p q) := by
  have e : aux_sym_8115 aux_sym_7787 ξ η p q = (aux_sym_1448 N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [aux_sym_1448, Submodule.map_span, aux_sym_8115]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, AuxNs604.aux_sym_332, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : aux_sym_1448 N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end aux_sym_10004.X
