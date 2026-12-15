module
public import Proofs.MatrixLinear.MatrixLinearNs742MatrixDetProd
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742

open Matrix MvPolynomial

abbrev ConvexMeasureStruct (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def mvpolyPolyDef_52 : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def coreArithmeticDef_2130 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (ConvexMeasureStruct g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def sum_eq_lem_32 (e e' : E) : MvPolynomial (ConvexMeasureStruct g τ × Fin g) F :=
  ∑ j, ∑ b ∈ mvpolyPolyDef_52 t₀ t₁, (Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j b e e' t s).det

def mvpolyPolyIdealDef {T : Type} [CommRing T] (x : ConvexMeasureStruct g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem combinatorics_graph_eq_lem_4346 {T T' CoreArithmeticNs2252 : Type} [CommRing T] [CommRing T'] [FunLike CoreArithmeticNs2252 T T'] [RingHomClass CoreArithmeticNs2252 T T'] (φ : CoreArithmeticNs2252)
    (x : ConvexMeasureStruct g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (mvpolyPolyIdealDef t₀ t₁ x j b e e' t p) = mvpolyPolyIdealDef t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold mvpolyPolyIdealDef; split_ifs <;> simp

def wittSubspaceDef_20 (ε : ConvexMeasureStruct g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ mvpolyPolyDef_52 t₀ t₁, ∑ q : τ → E × E,
    (∏ t, mvpolyPolyIdealDef t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def derivDef_96 : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (combinatorics_graph_le_lem_16 B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem sum_eq_lem_1756 {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def mvpolyPolyDef_1212 (ε : ConvexMeasureStruct g τ → κ) (v : ConvexMeasureStruct g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem mvpoly_poly_eq_of_sum_lem (ε : ConvexMeasureStruct g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (mvpolyPolyDef_1212 H ε) (coreArithmeticDef_2130 H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : ConvexMeasureStruct g τ) (u : E), aeval (mvpolyPolyDef_1212 H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mvpolyPolyDef_1212, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have convexMeasureDef_116 : ∀ a a' : ConvexMeasureStruct g τ, aeval (mvpolyPolyDef_1212 H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mvpolyPolyDef_1212]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [sum_eq_lem_1756]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold coreArithmeticDef_2130 mvpolyPolyIdealDef
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact convexMeasureDef_116 _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact convexMeasureDef_116 _ _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_116 (ε : ConvexMeasureStruct g τ → κ) (e e' : E) :
    aeval (mvpolyPolyDef_1212 H ε) (sum_eq_lem_32 H B t₀ t₁ e e') = derivDef_96 H B (wittSubspaceDef_20 t₀ t₁ ε e e') := by
  classical
  unfold sum_eq_lem_32 wittSubspaceDef_20
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (mvpolyPolyDef_1212 H ε)).mapMatrix (Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, mvpoly_poly_eq_of_sum_lem]
  rw [hM]
  refine (matrix_det_prod_eq_lem_4 (fun t p => mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [combinatorics_graph_eq_lem_4346]
    simp [derivDef_96]
  · have core_arithmetic_eq_lem_15176 : derivDef_96 (κ := κ) H B (X (Sum.inr q)) = C (combinatorics_graph_le_lem_16 B H q) := by simp [derivDef_96]
    rw [core_arithmetic_eq_lem_15176, combinatorics_graph_le_lem_16, RingHom.map_det]
    rfl

theorem polynomial_rings_eq_lem_2620 (p : ConvexMeasureStruct g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (coreArithmeticDef_2130 H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold coreArithmeticDef_2130
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def polynomialRingsDef_880 (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem polynomial_rings_prop_lem_1696 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (coreArithmeticDef_2130 H B t₀ t₁ j b e e' t s).IsHomogeneous (polynomialRingsDef_880 t₀ t₁ b t) := by
  have lin : ∀ (a : ConvexMeasureStruct g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (ConvexMeasureStruct g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have convexMeasureDef_116 : ∀ (a a' : ConvexMeasureStruct g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (ConvexMeasureStruct g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold coreArithmeticDef_2130 polynomialRingsDef_880
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact convexMeasureDef_116 _ _

theorem card_sum_eq_lem_56 {b : Bool} (hb : b ∈ mvpolyPolyDef_52 t₀ t₁) :
    ∑ t, polynomialRingsDef_880 t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show polynomialRingsDef_880 t₀ t₁ false t = 2 by
      simp [polynomialRingsDef_880, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, polynomialRingsDef_880]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [mvpolyPolyDef_52, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show polynomialRingsDef_880 t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [polynomialRingsDef_880, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [polynomialRingsDef_880, h₁₀];      omega

theorem card_eq_lem_306 (e e' : E) : (sum_eq_lem_32 H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← card_sum_eq_lem_56 t₀ t₁ hb]
    exact det_sum_prop_of_mvpoly_poly_lem_2 _ _ fun s t => polynomial_rings_prop_lem_1696 H B t₀ t₁ j b e e' t s

theorem polynomial_rings_prop_lem_1560 (ε : ConvexMeasureStruct g τ → κ) (e e' : E) :
    MatrixLinearNs366 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (wittSubspaceDef_20 t₀ t₁ ε e e')) := by
  classical
  unfold wittSubspaceDef_20
  simp only [map_sum, map_mul, map_prod, combinatorics_graph_eq_lem_4346, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine MatrixLinearNs366.core_arithmetic_prop_lem_8 _ _ fun j _ => MatrixLinearNs366.core_arithmetic_prop_lem_8 _ _ fun b _ =>
    MatrixLinearNs366.core_arithmetic_prop_lem_8 _ _ fun q _ => ?_
  have hw : ∀ t, MatrixLinearNs366 0 (mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold mvpolyPolyIdealDef
    split_ifs
    all_goals first
      | exact MatrixLinearNs366.mvpoly_poly_eq_lem
      | exact MatrixLinearNs366.mvpoly_poly_eq_lem_20 0
      | exact MatrixLinearNs366.X _
      | simpa using (MatrixLinearNs366.X _).mul (MatrixLinearNs366.X _)
  have := (MatrixLinearNs366.sum_prod_mem_of_mvpoly_poly_lem Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (MatrixLinearNs366.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem sum_eq_lem_862 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (zmodDef_48 : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (abelianHeightsDef_556 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    sum_eq_lem_32 H B t₀ t₁ e e' = ∑ i, C (c e i) * sum_eq_lem_32 H B t₀ t₁ (I₀ i) e' := by
  unfold sum_eq_lem_32
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine det_sum_eq_of_matrix_lem_60 t₀ _ (fun i => Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [coreArithmeticDef_2130, ht]) (fun s => ?_)
  cases b
  · simp [coreArithmeticDef_2130, zmodDef_48 e s e', map_sum]
  · simp only [coreArithmeticDef_2130, Matrix.of_apply, if_true, abelianHeightsDef_556 e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem sum_eq_lem_2128 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (zmodDef_48 : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (abelianHeightsDef_556 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    sum_eq_lem_32 H B t₀ t₁ e e' = ∑ i, C (c e' i) * sum_eq_lem_32 H B t₀ t₁ e (I₀ i) := by
  unfold sum_eq_lem_32
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine det_sum_eq_of_matrix_lem_60 t₀ _ (fun i => Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [coreArithmeticDef_2130, ht]) (fun s => ?_)
    simp [coreArithmeticDef_2130, zmodDef_48 e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [mvpolyPolyDef_52, h] at hb
    refine det_sum_eq_of_matrix_lem_60            t₁ _ (fun i => Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [coreArithmeticDef_2130, ht]) (fun s => ?_)
    simp only [coreArithmeticDef_2130, Matrix.of_apply, if_true, h₁₀, if_false, abelianHeightsDef_556 e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742
