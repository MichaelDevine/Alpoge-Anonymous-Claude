module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiKernelsPolynomialRingsMvpoly

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
variable {A B : Type}

def Loc (e e' : TensorLiouvilleTellNs A) : Prop :=
  ∃ K ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 x'

def CoreArithmeticNs14 (e : TensorLiouvilleTellNs A) (e' : TensorLiouvilleTellNs B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem core_arithmetic_iff_lem_448 {e e' : TensorLiouvilleTellNs A} : e.CoreArithmeticNs24 e' ↔ e.CoreArithmeticNs14 e' ∧ e.Loc e' :=
  and_congr_right fun _ => sum_prod_iff_lem_8 e.T e'.T fun x x' => e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 x'

theorem Loc.IsAbsExistsPred156 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (h' : e.CoreArithmeticNs14 e') : e.TensorLiouvilleNs146 e' :=
  Relation.ReflTransGen.single (core_arithmetic_iff_lem_448.2 ⟨h', h⟩)

theorem Loc.core_arithmetic_prop_lem_3004 {e e' : TensorLiouvilleTellNs A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = ψ x), core_arithmetic_mem_lem_196 hf (core_arithmetic_mem_lem_1082 e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, sum_eq_lem_94]
  · obtain ⟨core_arithmetic_eq_zero_lem_46, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := core_arithmetic_iff_lem_216.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero core_arithmetic_eq_zero_lem_46 h)

theorem Loc.polynomial_rings_prop_of_matrix_lem {e e' : TensorLiouvilleTellNs A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_eq_lem_94]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.Loc e :=
  Loc.core_arithmetic_prop_lem_3004 id (fun l _ _ h => h l rfl) (fun _ => 1) (core_arithmetic_mem_lem_828 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem CoreArithmeticNs14.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs14 e := fun l => Or.inr ⟨l, rfl⟩

theorem CoreArithmeticNs24.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs24 e := core_arithmetic_iff_lem_448.2 ⟨CoreArithmeticNs14.core_arithmetic_eq_lem_114 e, Loc.core_arithmetic_eq_lem_114 e⟩

def matrix_linear_prop_of_mvpoly_poly_lem_16 (e : TensorLiouvilleTellNs A) [Fintype A] (q : B → A → ℚ) : TensorLiouvilleTellNs B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype A] {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (q : B → A → ℚ) : (e.matrix_linear_prop_of_mvpoly_poly_lem_16 q).Loc (e'.matrix_linear_prop_of_mvpoly_poly_lem_16 q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.tensorLiouvilleDef_10 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (f : B → A) : (e.tensorLiouvilleDef_10 f).Loc (e'.tensorLiouvilleDef_10 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem core_arithmetic_eq_lem_6570 (e : TensorLiouvilleTellNs A) (c : ℝ) (x) : (e.up c).witt_subspace_eq_lem_40 x = e.witt_subspace_eq_lem_40 x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (core_arithmetic_eq_lem_6570 e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (core_arithmetic_eq_lem_6570 e' c' x').symm)⟩

theorem Loc.matrix_lt_lem {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') : e.matrix_lt_lem.Loc e'.matrix_lt_lem :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, core_arithmetic_mem_lem_1260 hK coreArithmeticDef_1164 id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem sum_le_lem_102 (e : TensorLiouvilleTellNs A) (t : ℝ) (x : ∀ l, e.X l) : (e.tensorLiouvilleDef_6 t).witt_subspace_eq_lem_40 x = t * e.witt_subspace_eq_lem_40 x := by
  rw [show e.witt_subspace_eq_lem_40 x = ∑ l, e.wt l (x l) + e.polynomial_rings_lt_lem_158 from rfl, mul_add, mul_sum]
  rfl

theorem Loc.tensorLiouvilleDef_6 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).Loc (e'.tensorLiouvilleDef_6 t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, core_arithmetic_mem_lem_1260 hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (sum_le_lem_102 e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (sum_le_lem_102 e' t x').symm)⟩

theorem core_arithmetic_eq_lem_25208 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x) :
    (e.mul f).witt_subspace_eq_lem_40 x = e.witt_subspace_eq_lem_40 (fun l => x (.inl l)) + f.witt_subspace_eq_lem_40 fun l => x (.inr l) := by
  refine (congrArg (· + (e.polynomial_rings_lt_lem_158 + f.polynomial_rings_lt_lem_158)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem sum_eq_lem_2580 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    core_arithmetic_mem_lem_196 (core_arithmetic_mem_lem_1260 hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (core_arithmetic_mem_lem_1260 hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((sum_eq_lem_2580 (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [core_arithmetic_eq_lem_25208, core_arithmetic_eq_lem_25208]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem sum_eq_lem_2254 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, TensorLiouvilleTellNs (A p)) (x) :
    (coreArithmeticDef_34 e).witt_subspace_eq_lem_40 x = ∑ p, (e p).witt_subspace_eq_lem_40 fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).polynomial_rings_lt_lem_158) (Fintype.sum_sigma fun l => (coreArithmeticDef_34 e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem CoreArithmeticNs14.mul {A' B' : Type} {e : TensorLiouvilleTellNs A} {e' : TensorLiouvilleTellNs A'} {f : TensorLiouvilleTellNs B} {f' : TensorLiouvilleTellNs B'} (h : e.CoreArithmeticNs14 e') (h' : f.CoreArithmeticNs14 f') :
    (e.mul f).CoreArithmeticNs14 (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem core_arithmetic_eq_zero_lem_468 : coreArithmeticDef_1164 0 = 0 := by
  ext i
  fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_lt_lem_14 (p : EuclideanPlaneR2) : coreArithmeticDef_1164 (coreArithmeticDef_1164 p) = p := by
  ext i
  fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_eq_lem_16 (e : TensorLiouvilleTellNs A) : e.matrix_lt_lem.matrix_lt_lem = e := by
  simp only [matrix_lt_lem, tensor_liouville_lt_lem_14]

theorem TensorLiouvilleNs146.lift {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (Φ : TensorLiouvilleTellNs A → TensorLiouvilleTellNs B)
    (hΦ : ∀ e e', e.CoreArithmeticNs14 e' → e.Loc e' → (Φ e).CoreArithmeticNs14 (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).TensorLiouvilleNs146 (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => core_arithmetic_iff_lem_448.2 (hΦ _ _ (core_arithmetic_iff_lem_448.1 h).1 (core_arithmetic_iff_lem_448.1 h).2)) _ _ h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
