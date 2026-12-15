module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiKernelsPolynomialRingsMvpolyPart2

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
  and_congr Iff.rfl (sum_prod_iff_lem_8 e.T e'.T fun x x' => e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 x')

theorem Loc.IsAbsExistsPred156 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (h' : e.CoreArithmeticNs14 e') : e.TensorLiouvilleNs146 e' :=
  .single (core_arithmetic_iff_lem_448.2 ⟨h', h⟩)

theorem Loc.core_arithmetic_prop_lem_3004 {e e' : TensorLiouvilleTellNs A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = ψ x)) ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d :=
    core_arithmetic_mem_lem_1082 e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, core_arithmetic_mem_lem_196 hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← sum_eq_lem_94 (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := core_arithmetic_iff_lem_216.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.polynomial_rings_prop_of_matrix_lem {e e' : TensorLiouvilleTellNs A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ IsCoreArithmeticPropPred24 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_eq_lem_94 (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.Loc e :=
  Loc.core_arithmetic_prop_lem_3004 id (fun l' _ _ h => h l' rfl) (fun _ => 1) (core_arithmetic_mem_lem_828 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem CoreArithmeticNs14.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs14 e := fun l => .inr ⟨l, rfl⟩

theorem CoreArithmeticNs24.core_arithmetic_eq_lem_114 (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs24 e := core_arithmetic_iff_lem_448.2 ⟨CoreArithmeticNs14.core_arithmetic_eq_lem_114 e, Loc.core_arithmetic_eq_lem_114 e⟩

def matrix_linear_prop_of_mvpoly_poly_lem_16 (e : TensorLiouvilleTellNs A) [Fintype A] (q : B → A → ℚ) : TensorLiouvilleTellNs B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype A] {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.matrix_linear_prop_of_mvpoly_poly_lem_16 q).Loc (e'.matrix_linear_prop_of_mvpoly_poly_lem_16 q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.tensorLiouvilleDef_10 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') (f : B → A) : (e.tensorLiouvilleDef_10 f).Loc (e'.tensorLiouvilleDef_10 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem core_arithmetic_eq_lem_6570 (e : TensorLiouvilleTellNs A) (c : ℝ) (x) : (e.up c).witt_subspace_eq_lem_40 x = e.witt_subspace_eq_lem_40 x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [core_arithmetic_eq_lem_6570, core_arithmetic_eq_lem_6570]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.matrix_lt_lem {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') : e.matrix_lt_lem.Loc e'.matrix_lt_lem :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, core_arithmetic_mem_lem_1260 hK coreArithmeticDef_1164 id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem sum_le_lem_102 (e : TensorLiouvilleTellNs A) (t : ℝ) (x : ∀ l, e.X l) : (e.tensorLiouvilleDef_6 t).witt_subspace_eq_lem_40 x = t * e.witt_subspace_eq_lem_40 x := by
  change ∑ l, t * e.wt l (x l) + t * e.polynomial_rings_lt_lem_158 = _
  rw [witt_subspace_eq_lem_40, mul_add, mul_sum]

theorem Loc.tensorLiouvilleDef_6 {e e' : TensorLiouvilleTellNs A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.tensorLiouvilleDef_6 t).Loc (e'.tensorLiouvilleDef_6 t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, core_arithmetic_mem_lem_1260 hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (sum_le_lem_102 e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (sum_le_lem_102 e' t x').symm⟩

theorem core_arithmetic_eq_lem_25208 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x) :
    (e.mul f).witt_subspace_eq_lem_40 x = e.witt_subspace_eq_lem_40 (fun l => x (.inl l)) + f.witt_subspace_eq_lem_40 fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.polynomial_rings_lt_lem_158 + f.polynomial_rings_lt_lem_158) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_eq_lem_2580 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, core_arithmetic_mem_lem_196 (core_arithmetic_mem_lem_1260 hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (core_arithmetic_mem_lem_1260 hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_eq_lem_2580 (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (core_arithmetic_eq_lem_25208 e f x).trans_le (le_of_le_of_eq ?_ (core_arithmetic_eq_lem_25208 e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem sum_eq_lem_2254 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, TensorLiouvilleTellNs (A p)) (x) :
    (coreArithmeticDef_34 e).witt_subspace_eq_lem_40 x = ∑ p, (e p).witt_subspace_eq_lem_40 fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).polynomial_rings_lt_lem_158 = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem CoreArithmeticNs14.mul {A' B' : Type} {e : TensorLiouvilleTellNs A} {e' : TensorLiouvilleTellNs A'} {f : TensorLiouvilleTellNs B} {f' : TensorLiouvilleTellNs B'}
    (h : e.CoreArithmeticNs14 e') (h' : f.CoreArithmeticNs14 f') : (e.mul f).CoreArithmeticNs14 (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem core_arithmetic_eq_zero_lem_468 : coreArithmeticDef_1164 0 = 0 := by
  ext i; fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_lt_lem_14 (p : EuclideanPlaneR2) : coreArithmeticDef_1164 (coreArithmeticDef_1164 p) = p := by
  ext i; fin_cases i <;> simp [coreArithmeticDef_1164]

theorem tensor_liouville_eq_lem_16 (e : TensorLiouvilleTellNs A) : e.matrix_lt_lem.matrix_lt_lem = e := by
  simp [matrix_lt_lem, tensor_liouville_lt_lem_14]

theorem TensorLiouvilleNs146.lift {e e' : TensorLiouvilleTellNs A} (h : e.TensorLiouvilleNs146 e') (Φ : TensorLiouvilleTellNs A → TensorLiouvilleTellNs B)
    (hΦ : ∀ e e', e.CoreArithmeticNs14 e' → e.Loc e' → (Φ e).CoreArithmeticNs14 (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).TensorLiouvilleNs146 (Φ e') := by
  unfold TensorLiouvilleNs146 at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (core_arithmetic_iff_lem_448.2 ((core_arithmetic_iff_lem_448.1 hs).elim (hΦ _ _)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
