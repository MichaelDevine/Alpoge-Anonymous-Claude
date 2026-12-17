import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top.AuxNs2773
open MvPolynomial Module Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6501
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4014)

theorem aux_eq_lem_10476 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def aux_sym_4240 {κ : Type} (k : aux_sym_6424) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {h_step_53088 : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def aux_sym_178 (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def aux_sym_10149 (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem aux_sym_10149.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : aux_sym_10149 φ W x) (s : ℂ) : aux_sym_10149 φ W (s • x) := fun k P a b => by
  rw [aux_eq_lem_10476 a, h k P a b, mul_zero]
theorem aux_eq_lem_16489 (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : aux_sym_178 (s • p) (s' • q) = (s * s') • aux_sym_178 p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem aux_sym_7565 (fib : auxDef_11671) [Fintype κ] [Fintype κ'] (m : aux_sym_9078.F.AuxNs400 X₁ θ 𝒯) (m' : aux_sym_9078.F.AuxNs400 X₂ θ' h_step_53088)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (aux_sym_3724 : aux_sym_9078.F.mvpolyComplexCoeffDef_7 (fun τ => aux_sym_178 (θ (π τ)) (θ' (π' τ))) aux_sym_4014 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | aux_sym_10149 (fun τ => aux_sym_178 (θ (π τ)) (θ' (π' τ))) W (aux_sym_178 (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : h_step_53088) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : aux_sym_6424) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → aux_sym_4240 k η (θ (π τ)) →
      ∃ k' : aux_sym_6424, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ aux_sym_4240 k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => aux_sym_178 (θ (π τ)) (θ' (π' τ))) = φ at aux_sym_3724 cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ aux_sym_10149 φ W (aux_sym_178 p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ aux_sym_4014), eval x (map (algebraMap aux_sym_4014 ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') aux_sym_4014, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (aux_sym_178 p (q ∘ some))).toLinearMap)).2 ?_ (aux_sym_3724 k P a b)
      rintro Q ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, aux_sym_1492 μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') aux_sym_4014)) Q) =
            eval (aux_sym_178 p (q ∘ some)) (map (algebraMap aux_sym_4014 ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [aux_sym_178])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ aux_sym_1323 aux_sym_4257))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, aux_sym_5591 (θ x) p) ∧ ∃ x' ∈ X₂, aux_sym_5591 (θ' x') (q ∘ some) := fun p q ⟨aux_sym_2778, y2, h_step_28263⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (aux_sym_2778.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (aux_sym_178 p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← aux_eq_lem_10476 a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := h_step_28263 k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, aux_sym_2778, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (aux_sym_178 p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← aux_eq_lem_10476 a]
        rfl
      have := h_step_28263 k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap aux_sym_4014 ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (aux_lem_26092 b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, aux_eq_lem_16489, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 aux_sym_6438 aux_sym_3939 h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_6438 i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, aux_eq_lem_16489]
    exact aux_sym_10149.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) aux_sym_3939
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404, s' / θ' (π' τ) c₁, div_ne_zero aux_sym_9087 a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact aux_sym_7089 (some (some j))

theorem aux_sym_216 (fib : auxDef_11671) [Fintype κ] [Fintype κ'] (m : aux_sym_9078.F.AuxNs400 X₁ θ 𝒯) (m' : aux_sym_9078.F.AuxNs400 X₂ θ' h_step_53088)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (aux_sym_3724 : aux_sym_9078.F.mvpolyComplexCoeffDef_7 (fun τ => aux_sym_178 (θ (π τ)) (θ' (π' τ))) aux_sym_4014 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | aux_sym_10149 (fun τ => aux_sym_178 (θ (π τ)) (θ' (π' τ))) W (aux_sym_178 (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : aux_sym_6424) η, FiniteDimensional ℚ k → 0 ≤ η → aux_sym_4240 k η (θ (π τ)) →
      ∃ k' : aux_sym_6424, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ aux_sym_4240 k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × h_step_53088 => aux_sym_7565 fib m m' hW aux_sym_3724 cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η aux_sym_3939 h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.aux_sym_4076 _ (hW τ h).1
  obtain ⟨T', t', aux_sym_6438⟩ := m'.aux_sym_4076 _ (hW τ h).2
  obtain ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404, s, s0, aux_sym_9087⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 aux_sym_6438 aux_sym_3939 h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(aux_sym_9087 i).1, (aux_sym_9087 i).2.1, fun σ =>
    ((aux_sym_9087 i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : AuxStruct54} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem aux_mem_lem_1989 {y : aux_sym_3583 D.n ℝ} {a : aux_sym_3583 D.n ℚ} (e : aux_sym_8701 D y a) : a ∈ D.aux_sym_5619 (D.aux_decl_364 y) := aux_iff_lem_1823.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [aux_sym_211, b, c, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ aux_sym_4713 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := aux_lem_33201.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [aux_eq_lem_10312, ← aux_eq_lem_3564, show ad D.L ℝ y *ᵥ aux_sym_8218 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.aux_decl_364 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [aux_eq_lem_10312, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem aux_lem_4899 (x a : aux_sym_3583 D.n ℝ) (x' a' : aux_sym_3583 D'.n ℝ) : aux_sym_297 e x x' - aux_sym_297 e a a' = aux_sym_297 e (x - a) (x' - a') := funext fun i => by
  simp only [aux_sym_297, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem aux_eq_lem_9479 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : (fun i => aux_sym_297 e x x' (e (.inl i))) = x := funext fun i => by simp [aux_sym_297]
theorem aux_eq_lem_11551 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : (fun i => aux_sym_297 e x x' (e (.inr i))) = x' := funext fun i => by simp [aux_sym_297]
theorem aux_eq_lem_15752 (w : aux_sym_3583 E.n ℝ) : aux_sym_297 e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_297]
theorem aux_sym_2493 {γ : aux_sym_5527 E.n} {a : aux_sym_5527 D.n} {b : aux_sym_5527 D'.n} (h : γ.1 = aux_sym_3452 e a.1 b.1) (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) :
    aux_sym_47 γ (aux_sym_297 e x x') = aux_sym_297 e (aux_sym_47 a x) (aux_sym_47 b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_47, h, aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : aux_sym_3583 D'.n ℝ}
theorem aux_lem_28711 (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (aux_sym_5619 : ad D'.L ℝ z * aux_sym_4062 α = 0 ∧ D'.aux_sym_1508 (D'.aux_decl_364 z) = ⊥)
    {y₁ : aux_sym_3583 D.n ℝ} (cm : D.aux_sym_3590 y₁) (mem : aux_sym_4062 α *ᵥ y₁ + z ∈ D'.X) {U : aux_sym_5898 D.n} (aux_sym_1530 : D.AuxNs458 U y₁) :
    D'.aux_sym_3590 (aux_sym_4062 α *ᵥ y₁ + z) ∧ aux_sym_3505 D D' U α y₁ (aux_sym_4062 α *ᵥ y₁ + z) := by
  have aux_sym_1028 : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, aux_sym_8701 D' z (α *ᵥ x) := fun x => by rw [aux_sym_8701, ← eq_of_matrix_lem_481, mulVec_mulVec, aux_sym_5619.1, zero_mulVec]
  have aux_sym_1303 : ∀ a ∈ (D.aux_decl_364 y₁).map α.mulVecLin ⊔ D'.aux_decl_364 z, ∀ b ∈ (D.aux_decl_364 y₁).map α.mulVecLin ⊔ D'.aux_decl_364 z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, aux_sym_8407, rfl⟩, b', aux_sym_6691, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, ← aux_sym_1028, aux_iff_lem_1823.1 (aux_iff_lem_443.1 cm.2 aux_sym_8407) a a1,
      aux_eq_lem_10312 _ b', aux_iff_lem_1823.1 (aux_mem_lem_1989 (hz a)) b' aux_sym_6691, aux_iff_lem_1823.1 (aux_mem_lem_1989 (hz b)) a' a2, aux_iff_lem_1823.1 (aux_iff_lem_443.1 aux_sym_5619.2 aux_sym_6691) a' a2]
    simp
  have l : D'.aux_decl_364 (aux_sym_4062 α *ᵥ y₁ + z) ≤ (D.aux_decl_364 y₁).map α.mulVecLin ⊔ D'.aux_decl_364 z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [aux_sym_1303 a ha b hb]
      exact zero_mem _
    · rw [aux_eq_lem_6613, aux_lem_7492]
      exact Submodule.add_mem_sup ⟨y₁, (aux_lem_32166 cm.1).2.2, rfl⟩ (aux_iff_lem_1676.2 fun _ => And.right)
  refine ⟨⟨mem, aux_iff_lem_443.2 fun b hb => aux_iff_lem_1823.2 fun a ha => aux_sym_1303 a (l ha) b (l hb)⟩, aux_sym_1530, mem, fun x _ => ⟨fun x' _ => aux_sym_1028 x x', ?_⟩⟩
  rw [aux_sym_5935, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, aux_eq_lem_10312, aux_eq_lem_11692, mulVec_mulVec, ← aux_eq_lem_15563, ← lie,
    aux_eq_lem_15563, ← mulVec_mulVec, ← aux_eq_lem_11692, aux_eq_lem_10312 (aux_sym_8218 x), mulVec_neg, neg_neg]

theorem aux_sym_124 (lp : aux_sym_7822) (aux_sym_9551 : auxDef_688 e) {U : aux_sym_5898 D.n} {G : aux_sym_5898 E.n} (h_step_20628 : ∀ x x', aux_sym_297 e x x' ∈ aux_sym_4713 G ↔ x ∈ aux_sym_4713 U ∧ x' = aux_sym_4062 α *ᵥ x)
    (y₁ x : aux_sym_3583 D.n ℝ) : {x' | aux_sym_297 e x x' ∈ aux_sym_1032 (E.aux_sym_5807 3) (E.aux_sym_179 G (aux_sym_297 e y₁ (aux_sym_4062 α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (aux_sym_5527 n) := fun n =>
    have : Countable (aux_sym_5046 n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : aux_sym_5527 D.n × aux_sym_5527 D'.n => aux_sym_47 g.2 (aux_sym_4062 α *ᵥ aux_sym_47 g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e aux_sym_9551).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, aux_sym_297 e a b = w := ⟨_, _, aux_eq_lem_15752 e w⟩
  rw [aux_lem_4899, h_step_20628, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [aux_sym_2493 e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [aux_eq_lem_9479, aux_eq_lem_11551] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]

theorem eq_of_complex_lem_307 {κ κ' : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ) :
    aux_sym_2838 e θ θ' = fun w => aux_sym_178 (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end aux_sym_6671.Top.AuxNs2773
