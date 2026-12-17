module
public import Proofs.MvPolynomial.MvpolyMatrixDet131
public import Proofs.NumberField.NumberFieldDerivationMvpoly18

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874

open Matrix MvPolynomial

abbrev auxDef_35 (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def aux_sym_361 : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def aux_sym_7892 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (auxDef_35 g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def aux_sym_198 (e e' : E) : MvPolynomial (auxDef_35 g τ × Fin g) F :=
  ∑ j, ∑ b ∈ aux_sym_361 t₀ t₁, (Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j b e e' t s).det

def aux_sym_257 {T : Type} [CommRing T] (x : auxDef_35 g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem aux_eq_lem_11519 {T T' aux_sym_6047 : Type} [CommRing T] [CommRing T'] [FunLike aux_sym_6047 T T'] [RingHomClass aux_sym_6047 T T'] (φ : aux_sym_6047)
    (x : auxDef_35 g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (aux_sym_257 t₀ t₁ x j b e e' t p) = aux_sym_257 t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold aux_sym_257; split_ifs <;> simp

def aux_sym_201 (ε : auxDef_35 g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ aux_sym_361 t₀ t₁, ∑ q : τ → E × E,
    (∏ t, aux_sym_257 t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def auxDef_9988 : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (aux_sym_219 B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem sum_eq_lem_613 {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def aux_sym_9237 (ε : auxDef_35 g τ → κ) (v : auxDef_35 g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem mvpoly_aeval_lem_38 (ε : auxDef_35 g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (aux_sym_9237 H ε) (aux_sym_7892 H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, aux_sym_257 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : auxDef_35 g τ) (u : E), aeval (aux_sym_9237 H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, aux_sym_9237, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have aux_sym_1413 : ∀ a a' : auxDef_35 g τ, aeval (aux_sym_9237 H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, aux_sym_9237]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [sum_eq_lem_613]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold aux_sym_7892 aux_sym_257
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact aux_sym_1413 _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact aux_sym_1413 _ _

theorem aeval_lem_9 (ε : auxDef_35 g τ → κ) (e e' : E) :
    aeval (aux_sym_9237 H ε) (aux_sym_198 H B t₀ t₁ e e') = auxDef_9988 H B (aux_sym_201 t₀ t₁ ε e e') := by
  classical
  unfold aux_sym_198 aux_sym_201
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (aux_sym_9237 H ε)).mapMatrix (Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, aux_sym_257 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, mvpoly_aeval_lem_38]
  rw [hM]
  refine (matrix_det_lem (fun t p => aux_sym_257 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [aux_eq_lem_11519]
    simp [auxDef_9988]
  · have aux_sym_6589 : auxDef_9988 (κ := κ) H B (X (Sum.inr q)) = C (aux_sym_219 B H q) := by simp [auxDef_9988]
    rw [aux_sym_6589, aux_sym_219, RingHom.map_det]
    rfl

theorem eval_eq_lem_52 (p : auxDef_35 g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (aux_sym_7892 H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold aux_sym_7892
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def auxDef_9764 (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem aux_lem_27998 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (aux_sym_7892 H B t₀ t₁ j b e e' t s).IsHomogeneous (auxDef_9764 t₀ t₁ b t) := by
  have lin : ∀ (a : auxDef_35 g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (auxDef_35 g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have aux_sym_1413 : ∀ (a a' : auxDef_35 g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (auxDef_35 g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold aux_sym_7892 auxDef_9764
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact aux_sym_1413 _ _

theorem card_sum_eq_lem_29 {b : Bool} (hb : b ∈ aux_sym_361 t₀ t₁) :
    ∑ t, auxDef_9764 t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show auxDef_9764 t₀ t₁ false t = 2 by
      simp [auxDef_9764, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, auxDef_9764]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [aux_sym_361, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show auxDef_9764 t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [auxDef_9764, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [auxDef_9764, h₁₀];      omega

theorem aux_lem_15079 (e e' : E) : (aux_sym_198 H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← card_sum_eq_lem_29 t₀ t₁ hb]
    exact det_sum_of_mvpoly_lem _ _ fun s t => aux_lem_27998 H B t₀ t₁ j b e e' t s

theorem aux_lem_25560 (ε : auxDef_35 g τ → κ) (e e' : E) :
    AuxNs1042 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (aux_sym_201 t₀ t₁ ε e e')) := by
  classical
  unfold aux_sym_201
  simp only [map_sum, map_mul, map_prod, aux_eq_lem_11519, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine AuxNs1042.aux_sym_39 _ _ fun j _ => AuxNs1042.aux_sym_39 _ _ fun b _ =>
    AuxNs1042.aux_sym_39 _ _ fun q _ => ?_
  have hw : ∀ t, AuxNs1042 0 (aux_sym_257 t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold aux_sym_257
    split_ifs
    all_goals first
      | exact AuxNs1042.aux_sym_62
      | exact AuxNs1042.aux_sym_256 0
      | exact AuxNs1042.X _
      | simpa using (AuxNs1042.X _).mul (AuxNs1042.X _)
  have := (AuxNs1042.aux_decl_100 Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (AuxNs1042.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem sum_eq_lem_299 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (aux_sym_1515 : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (aux_sym_7047 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    aux_sym_198 H B t₀ t₁ e e' = ∑ i, C (c e i) * aux_sym_198 H B t₀ t₁ (I₀ i) e' := by
  unfold aux_sym_198
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine det_sum_eq_of_matrix_lem_30 t₀ _ (fun i => Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [aux_sym_7892, ht]) (fun s => ?_)
  cases b
  · simp [aux_sym_7892, aux_sym_1515 e s e', map_sum]
  · simp only [aux_sym_7892, Matrix.of_apply, if_true, aux_sym_7047 e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem sum_eq_lem_749 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (aux_sym_1515 : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (aux_sym_7047 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    aux_sym_198 H B t₀ t₁ e e' = ∑ i, C (c e' i) * aux_sym_198 H B t₀ t₁ e (I₀ i) := by
  unfold aux_sym_198
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine det_sum_eq_of_matrix_lem_30 t₀ _ (fun i => Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [aux_sym_7892, ht]) (fun s => ?_)
    simp [aux_sym_7892, aux_sym_1515 e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [aux_sym_361, h] at hb
    refine det_sum_eq_of_matrix_lem_30            t₁ _ (fun i => Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [aux_sym_7892, ht]) (fun s => ?_)
    simp only [aux_sym_7892, Matrix.of_apply, if_true, h₁₀, if_false, aux_sym_7047 e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1874
