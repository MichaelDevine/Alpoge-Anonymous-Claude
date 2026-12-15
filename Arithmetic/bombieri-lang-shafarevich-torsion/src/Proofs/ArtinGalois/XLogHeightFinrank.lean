import Proofs.AbelianHeights.XNull
import Proofs.ArtinGalois.KComplexAnalytic
import Proofs.ArtinGalois.MExtInfPlaceFinrank
import Proofs.PolynomialRings.PolynomialRingsNsNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.X
open MvPolynomial Module Finset
open NumberField Height ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem log_height_finrank_le_lem_64 {L : Type} [Field L] [NumberField L] (j : L →+* ArtinGaloisStruct462) (x : ι → L) : complexAnalyticDef (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := MatrixLinearNs184.M.matrix_linear_eq_lem_2790 _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [complexAnalyticDef, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem ArtinGaloisStruct398 (x : ι → ArtinGaloisStruct462) (y : κ → ArtinGaloisStruct462) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* ArtinGaloisStruct462)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, sum_exists_of_lin_indep_lem _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem log_height_le_lem_108 (x : ι → ArtinGaloisStruct462) : 0 ≤ complexAnalyticDef x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem artin_galois_le_lem_2690 (x y : ι → ArtinGaloisStruct462) : complexAnalyticDef (x * y) ≤ complexAnalyticDef x + complexAnalyticDef y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := ArtinGaloisStruct398 x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, log_height_finrank_le_lem_64, log_height_finrank_le_lem_64, log_height_finrank_le_lem_64, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem artin_galois_le_lem_502 (f : κ → ι) (x : ι → ArtinGaloisStruct462) : complexAnalyticDef (x ∘ f) ≤ complexAnalyticDef x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := ArtinGaloisStruct398 x x
  rw [Function.comp_assoc, log_height_finrank_le_lem_64, log_height_finrank_le_lem_64]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem artin_galois_eq_lem_3654 (x : ι → ArtinGaloisStruct462) {c : ArtinGaloisStruct462} (h : c ≠ 0) : complexAnalyticDef (c • x) = complexAnalyticDef x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := ArtinGaloisStruct398 x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, log_height_finrank_le_lem_64, log_height_finrank_le_lem_64,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem artin_galois_le_of_deg_lem (y : κ → ArtinGaloisStruct462) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    complexAnalyticDef (fun i => eval y (monomial (α i) 1)) ≤ a * complexAnalyticDef y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := ArtinGaloisStruct398 y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], log_height_finrank_le_lem_64, log_height_finrank_le_lem_64, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (artin_galois_le_lem_3564 y a α h) (Nat.cast_nonneg _)
theorem log_height_finrank_lt_lem_6 {L : Type} [Field L] [NumberField L] (j : L →+* ArtinGaloisStruct462) (u : L) : log_height_finrank_eq_lem (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← log_height_finrank_le_lem_64 j, log_height_finrank_eq_lem]
  congr 1
  funext i
  fin_cases i <;> simp
theorem artin_galois_eq_lem_7546 (u : ArtinGaloisStruct462) (m : ℕ) : log_height_finrank_eq_lem (u ^ m) = m * log_height_finrank_eq_lem u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := ArtinGaloisStruct398 (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, log_height_finrank_lt_lem_6, log_height_finrank_lt_lem_6, logHeight₁_pow, mul_div_assoc]
theorem artin_galois_le_lem_1654 (a : Fin N → ArtinGaloisStruct462) (l) : log_height_finrank_eq_lem (a l) ≤ computable_eq_lem_34 a :=
  le_of_eq_of_le (congrArg complexAnalyticDef (funext fun i => by fin_cases i <;> rfl)) (artin_galois_le_lem_502 ![l.succ, 0] (artinGaloisDef_8 a))
theorem card_prod_le_lem_28 (a : Fin N → ArtinGaloisStruct462) {H : ℝ} (h : ∀ l, log_height_finrank_eq_lem (a l) ≤ H) : computable_eq_lem_34 a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), complexAnalyticDef (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using artin_galois_le_of_deg_lem (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (artin_galois_le_lem_2690 _ _).trans (add_le_add ((artin_galois_le_lem_502 _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg complexAnalyticDef (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : ArtinGaloisStruct462)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [artinGaloisDef_8, (Fin.succ_ne_zero _).symm]
theorem artin_galois_le_lem_712 : PolynomialRingsStruct318 := by
  refine ⟨fun L ι _ _ _ => log_height_finrank_le_lem_64, fun N a => ⟨log_height_le_lem_108 _, artin_galois_le_lem_1654 a, fun _ => card_prod_le_lem_28 a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : ArtinGaloisStruct462, log_height_finrank_eq_lem (a - b + c) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b + log_height_finrank_eq_lem c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := ArtinGaloisStruct398 ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, log_height_finrank_lt_lem_6, log_height_finrank_lt_lem_6, log_height_finrank_lt_lem_6, log_height_finrank_lt_lem_6, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (log_height_finrank_lt_lem_6 (Rat.castHom ArtinGaloisStruct462) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev CoreArithmeticInjNs2 (N : ℕ) := (Fin N → ArtinGaloisStruct462) × (Fin N → ArtinGaloisStruct462)
def polynomial_rings_eq_of_mvpoly_poly_lem_288 : BinaryPolynomial N →ₐ[ArtinGaloisStruct462] CoreArithmeticInjNs2 N → ArtinGaloisStruct462 := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def ArtinGaloisNs444 (N p q : ℕ) : Submodule ArtinGaloisStruct462 (BinaryPolynomial N) := Submodule.span ArtinGaloisStruct462
  {G | ∃ A B : PolynomialRingsNs244 N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev ConvexMeasureNs1716 (N p q : ℕ) : Submodule ArtinGaloisStruct462 (CoreArithmeticInjNs2 N → ArtinGaloisStruct462) := (ArtinGaloisNs444 N p q).map polynomial_rings_eq_of_mvpoly_poly_lem_288.toLinearMap
variable {p q p' q' : ℕ}
theorem submodule_abs_le_lem_32 (h : p ≤ p') (h' : q ≤ q') : ArtinGaloisNs444 N p q ≤ ArtinGaloisNs444 N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem submodule_tot_deg_le_lem {G} (h : G ∈ ArtinGaloisNs444 N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional ArtinGaloisStruct462 (ArtinGaloisNs444 N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (submodule_tot_deg_le_lem h)
theorem artin_galois_mem_lem_224 {φ ψ} (h : φ ∈ ConvexMeasureNs1716 N p q) (h' : ψ ∈ ConvexMeasureNs1716 N p' q') : φ * ψ ∈ ConvexMeasureNs1716 N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ ArtinGaloisNs444 N _ _) (Submodule.mul_mem_mul h h'), map_mul polynomial_rings_eq_of_mvpoly_poly_lem_288 _ _⟩
  rw [ArtinGaloisNs444, ArtinGaloisNs444, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem artin_galois_mem_of_tot_deg_lem {A B : PolynomialRingsNs244 N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ ConvexMeasureNs1716 N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288, eval_rename, Function.comp_def]⟩
theorem abs_mem_lem_76 {φ} (h : φ ∈ ConvexMeasureNs1716 N p q) (e : ℕ) : φ ^ e ∈ ConvexMeasureNs1716 N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using artin_galois_mem_of_tot_deg_lem (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact artin_galois_mem_lem_224 ih h

theorem tot_deg_le_lem_70 {G : MatrixLinearNs70 ArtinGaloisStruct462 N} (h : G.IsHomogeneous p) : (aeval (artinGaloisDef_8 X) G : PolynomialRingsNs244 N).totalDegree ≤ p := by
  rw [matrix_linear_iff_of_matrix_lem_12 h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (CoreArithmeticNs2062.deg_ne_lem.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [artinGaloisDef_8]
theorem ideal_eq_zero_lem_10 (x : Fin N → ArtinGaloisStruct462) (G : MatrixLinearNs70 ArtinGaloisStruct462 N) : eval x (aeval (artinGaloisDef_8 X) G : PolynomialRingsNs244 N) = eval (artinGaloisDef_8 x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem submodule_tot_deg_ne_zero_lem (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (a b : ℕ) (h : a = 0 ∨ coreArithmeticDef_2492 N Φ.d ≤ b) :
    ∃ g : CoreArithmeticNs2062 (Fin (N + 1)) a × CoreArithmeticNs2062 (Fin (N + 1)) b → PolynomialRingsNs244 N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : PolynomialRingsNs244 N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span ArtinGaloisStruct462 (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → complexAnalyticDef (fun i => eval x (g i)) ≤ a * computable_eq_lem_34 (arithmeticAction Φ x) + b * computable_eq_lem_34 x := by
  let Ψ : ArtinGaloisNs82 ArtinGaloisStruct462 N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.matrix_linear_ne_zero_lem_514 c (funext h)⟩
  have sp := submodule_eq_lem_208 Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (artinGaloisDef_8 X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact tot_deg_le_lem_70 (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := PolynomialRingsNs.mvpoly_poly_eq_lem_2456 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (artinGaloisDef_8 X) : _ →ₐ[ArtinGaloisStruct462] PolynomialRingsNs244 N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show artinGaloisDef_8 X ∘ Fin.succ = (X : _ → PolynomialRingsNs244 N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.arithmeticAction (artinGaloisDef_8 x) = den Φ x • artinGaloisDef_8 (arithmeticAction Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [ideal_eq_zero_lem_10, abelian_heights_eq_lem_3220]
    refine (artin_galois_le_lem_2690 _ _).trans (add_le_add ((artin_galois_le_of_deg_lem _ _ _ fun i : _ × _ => CoreArithmeticNs2062.deg_ne_lem.1 i.1.2).trans_eq ?_)
      (artin_galois_le_of_deg_lem _ _ _ fun i : _ × _ => CoreArithmeticNs2062.deg_ne_lem.1 i.2.2))
    rw [e1, artin_galois_eq_lem_3654 _ hx, computable_eq_lem_34]

theorem polynomial_rings_eq_lem_4394 (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (a b a' b' : ℕ) (h : a = 0 ∨ coreArithmeticDef_2492 N Φ.d ≤ b) (h' : a' = 0 ∨ coreArithmeticDef_2492 N Φ'.d ≤ b') :
    ∃ g : (CoreArithmeticNs2062 (Fin (N + 1)) a × CoreArithmeticNs2062 (Fin (N + 1)) b) × CoreArithmeticNs2062 (Fin (N + 1)) a' × CoreArithmeticNs2062 (Fin (N + 1)) b' → CoreArithmeticInjNs2 N → ArtinGaloisStruct462,
      Submodule.span ArtinGaloisStruct462 (Set.range g) = ConvexMeasureNs1716 N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : CoreArithmeticInjNs2 N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        complexAnalyticDef (fun i => g i z) ≤ a * computable_eq_lem_34 (arithmeticAction Φ z.1) + b * computable_eq_lem_34 z.1 + (a' * computable_eq_lem_34 (arithmeticAction Φ' z.2) + b' * computable_eq_lem_34 z.2) := by
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := submodule_tot_deg_ne_zero_lem Φ a b h
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := submodule_tot_deg_ne_zero_lem Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (artin_galois_le_lem_2690 _ _).trans (add_le_add ((artin_galois_le_lem_502 Prod.fst _).trans (coreArithmeticDef_2204 _ x)) ((artin_galois_le_lem_502 Prod.snd _).trans (linear_recurrence_eq_lem_228 _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact artin_galois_mem_of_tot_deg_lem (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_288, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {ξ η : Fin N → Ω}
def ArtinGaloisNs1154 (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (CoreArithmeticInjNs2 N)) : Prop :=
  ∀ G ∈ ArtinGaloisNs444 N p q, (∀ z ∈ Z, polynomial_rings_eq_of_mvpoly_poly_lem_288 G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem ArtinGaloisNs1154.le {Z} (h : ArtinGaloisNs1154 ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : ArtinGaloisNs1154 ξ η p q Z := fun G g => h G (submodule_abs_le_lem_32 a b g)
theorem ArtinGaloisNs1154.statement_type_bridge {Z Z'} (h : ArtinGaloisNs1154 ξ η p q Z) (h' : ArtinGaloisNs1154 ξ η p q Z') : ∀ φ ∈ ConvexMeasureNs1716 N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem artin_galois_exists_of_tot_deg_lem {k : ℕ} {P} (h : ArtinGaloisNs1940 ξ η k P) {Q : BinaryPolynomial N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, ArtinGaloisNs1154 ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := abelian_heights_eq_zero_of_submodule_lem (ArtinGaloisNs444 N p q) polynomial_rings_eq_of_mvpoly_poly_lem_288.toLinearMap
    {z | (P z.1 z.2 ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 Q z ≠ 0) ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, matrix_linear_eq_lem_9940⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (submodule_tot_deg_le_lem g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at matrix_linear_eq_lem_9940
  exact matrix_linear_eq_lem_9940.1 (b G g c (x, y) ⟨⟨e1, matrix_linear_eq_lem_9940.2⟩, e2⟩)
theorem ArtinGaloisNs1154.artinGaloisDef_56 {Z} (h : ArtinGaloisNs1154 ξ η p q Z) : MatrixLinearNs184.artinGaloisDef_56 (ConvexMeasureNs1716 N p q) Z = finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q) := by
  have e : MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q = (ArtinGaloisNs444 N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [ArtinGaloisNs444, Submodule.map_span, MatrixLinearNs2108]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, MatrixLinearNs184.artinGaloisDef_56, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : ArtinGaloisNs444 N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end ArtinGaloisNs2890.X
