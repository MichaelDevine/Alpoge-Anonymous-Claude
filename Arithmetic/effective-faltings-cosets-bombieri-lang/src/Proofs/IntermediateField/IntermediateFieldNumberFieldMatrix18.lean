import Proofs.Measure.MeasureIntermediateFieldNumberField9
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation27
import Proofs.NumberField.NumberFieldMatrixFinrank33

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_lem_14208 (q : ℚ) : IsOfFinOrder (complexExpDef_7 q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← eq_of_complex_lem_295, ← aux_eq_lem_8318 q.num,
      ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem aux_lem_25344 {a b : auxDef_5114 (Fin g)} (ha : auxDef_3480 a)
    (hb : auxDef_3480 b) (k : ℤ) :
    IsOfFinOrder (complexExpDef_7 (k * auxDef_850 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := aux_eq_lem_11825 l l'
  rw [← h₂, ← h₄, aux_eq_lem_8181, aux_eq_lem_14144] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * auxDef_850 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have aux_sym_3336 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert aux_lem_14208 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem complex_eq_lem_562 (h : AuxNs628 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g →
    ℤ) × (Fin g → ℤ)) (b : auxDef_246 (Fin g) 2) :
    ∃ (u : ℂ) (r : auxDef_246 (Fin g) M), IsOfFinOrder u ∧
      aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) (aux_decl_185 M l) = u * aux_sym_1156 M Ω r := by
  obtain ⟨n, r, e⟩ := eq_of_matrix_complex_lem_154 h M₀ hM l b
  refine ⟨_, r, ?_, (aux_eq_lem_15779 h _ b).symm.trans e⟩
  rw [← eq_of_complex_lem_295]
  simpa using aux_lem_14208 (n * (1 / M ^ (2 : ℕ)))

theorem sum_eq_lem_25 (h : AuxNs628 Ω) (c : auxDef_246 (Fin g) 8) :
    aux_sym_1156 8 Ω c = complexExpDef_7 (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * aux_sym_3115 Ω c := by
  have e := aux_eq_lem_15779 h 0 c
  simp only [aux_decl_655, aux_eq_zero_lem_1142, zero_add, Complex.ofReal_zero, mul_zero,
    aux_eq_lem_15405, one_mul, aux_sym_296, aux_sym_288, of_apply] at e
  simp only [aux_sym_1156, ← e, matrixComplexOptionDef_12, complexExpDef_7, Option.elim, one_mul, ← tsum_mul_left, aux_sym_3115]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [auxDef_9866, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [complexDef_592]; push_cast; ring

theorem complex_sum_eq_lem_29 (h : AuxNs628 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : auxDef_246 (Fin g) M) :
    ∃ (u : auxDef_246 (Fin g) 2 → ℂ) (s : _ → auxDef_246 (Fin g) M) (t : _ → auxDef_246 (Fin g) 8),
      (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * aux_sym_1156 M Ω r ^ 4 = ∑ d, u d * (aux_sym_1156 M Ω (s d) * aux_sym_3115 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : auxDef_246 (Fin g) 2 → ℚ, ∀ a : Fin 4 → auxDef_12653 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i,
        matrixComplexDef_110 Ω (aux_sym_10426 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, complexExpDef_7 (c b + auxDef_2073 (auxDef_8180 b) (∑ j, a j) : ℚ) * ∏ i,
          matrixComplexDef_110 Ω (aux_sym_10426 (a i + auxDef_8180 b)) :=
          (aux_lem_9821 h two_ne_zero).aux_sym_9317
  have e := hc ![auxDef_8180 r + auxDef_8180 r, 0, 0, 0]
  have aux_sym_8482 : ((2 : ℕ) : ℚ)⁻¹ • (auxDef_8180 r + auxDef_8180 r) = auxDef_8180
    r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : matrixComplexDef_110 Ω (aux_sym_10426 (-auxDef_8180 r)) = matrixComplexDef_110 Ω
    (aux_sym_10426 (auxDef_8180 r)) := (aux_lem_9821 h two_ne_zero).even _
  have real {m : ℕ} (b : auxDef_246 (Fin g) m) :
    aux_sym_10426 (auxDef_8180 b) = auxDef_9866 b := by
      ext <;> simp [aux_sym_10426, auxDef_8180, auxDef_9866]
  have sum (b : auxDef_246 (Fin g) 2) :
    aux_sym_10426 (auxDef_8180 r + auxDef_8180 r + auxDef_8180 b) = aux_decl_185 M
    (auxDef_12637 r + auxDef_12637 r) + auxDef_9866 b := by
    rw [aux_decl_185, aux_eq_lem_5877, smul_add, ← aux_eq_lem_14743]
    ext <;> simp [aux_sym_10426, auxDef_8180, auxDef_9866]
  have zero : aux_decl_185 (ν := Fin g) 8 0 = 0 := by rw [aux_decl_185, aux_eq_zero_lem_1519, smul_zero]
  choose u s hu k using complex_eq_lem_562 h M₀ hM (auxDef_12637 r + auxDef_12637 r)
  choose u' t hu' k' using complex_eq_lem_562 h (M := 8) (by decide) (by decide) 0
  simp only [zero, aux_decl_655, aux_eq_zero_lem_1142, zero_add, Complex.ofReal_zero, mul_zero,
    aux_eq_lem_15405, one_mul,
    sum_eq_lem_25 h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, aux_sym_8482, add_sub_cancel_right,
    zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d =>
    ((aux_lem_14208 (c d + auxDef_2073 (auxDef_8180 d)
      (auxDef_8180 r + auxDef_8180 r))).mul
      ((aux_lem_25344 (aux_lem_28649 d)
    (b := aux_decl_185 M (auxDef_12637 r + auxDef_12637 r)) ⟨M, _, M₀,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (aux_lem_14208 (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)),
        ?_⟩
  rw [aux_sym_1156, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : matrixComplexDef_110 Ω (aux_decl_185 M (auxDef_12637 r + auxDef_12637 r) + auxDef_9866 d) =
      complexExpDef_7 ((-1 : ℤ) * auxDef_850 (auxDef_9866 d)
        (aux_decl_185 M (auxDef_12637 r + auxDef_12637 r))) * (u d * aux_sym_1156 M Ω (s d)) := by
    rw [← k, aux_decl_655, ← mul_assoc, ← eq_of_complex_lem_1045]
    simp [aux_eq_lem_15405]
  rw [this]
  ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5247
namespace AuxNs4304

open Height Module

variable {L L' K α β γ δ ε : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Field K]
    [NumberField K]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

theorem aux_lem_7612 (i : L →+* ℂ) (i' : L' →+* ℂ) {x : α → ℂ} (hx : ∀ a,
    IsAlgebraic ℚ (x a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ) (f : L →+* K) (f' : L' →+* K)
      (y : α → K),
      (∀ a, j (f a) = i a) ∧ (∀ a, j (f' a) = i' a) ∧ ∀ a, j (y a) = x a := by
  have := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finiteDimensional
  have := (AlgEquiv.ofInjectiveField i'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := ‹_›
  have : FiniteDimensional ℚ i'.toRatAlgHom.fieldRange := ‹_›
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range x)
    (Set.forall_mem_range.2 fun a => (hx a).isIntegral)
  let E := i.toRatAlgHom.fieldRange ⊔ i'.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ
    (Set.range x)
  exact ⟨E, inferInstance, .of_module_finite ℚ _, E.subtype,
    i.codRestrict E fun a => (le_sup_left.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    i'.codRestrict E fun a => (le_sup_right.trans le_sup_left : _ ≤ E) ⟨a, rfl⟩,
    fun a => ⟨x a, (le_sup_right : _ ≤ E) (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem finrank_card_le_of_sum_lem [Nonempty δ] {x : α → K} {y : β → K} (hy : y ≠ 0)
    (h : ∀ (v : AbsoluteValue K ℝ) (D : ℝ), (∀ (u f : δ → K) (B : ℝ), (∀ d, IsOfFinOrder (u d)) →
      (∀ d, v (f d) ≤ B) →
      v (∑ d, u d * f d) ≤ D * B) → 0 ≤ D → ∀ a, ∃ b, v (x a) ≤ D * v (y b)) :
    logHeight x ≤ finrank ℚ K * Fintype.card δ + logHeight y := by
  have one (v : AbsoluteValue K ℝ) {u f : K} (hu : IsOfFinOrder u) : v (u * f) = v f := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
    rw [map_mul, (pow_eq_one_iff_of_nonneg (v.nonneg _) n₀.ne').1 (by
      rw [← map_pow, e, map_one]), one_mul]
  have up (v : AbsoluteValue K ℝ) (b) : v (y b) ≤ ⨆ b, v (y b) :=
    Finite.le_ciSup_of_le (f := fun b => v (y b)) b le_rfl
  refine (finrank_log_le_of_i_sup_lem hy (N := Fintype.card δ) (Nat.one_le_cast.2 Fintype.card_pos)
    (fun v a => ?_)
    fun v aux_sym_6589 a => ?_).trans (by gcongr; exact Real.log_le_self (by positivity))
  · obtain ⟨b, k⟩ := h v (Fintype.card δ) (fun u f B hu k => (v.sum_le _ _).trans (by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun d _ =>
        (one v (hu d)).trans_le (k d))) (by positivity) a
    exact k.trans (by gcongr; exact up v b)
  · obtain ⟨b, k⟩ := h v 1 (fun u f B hu k => Finset.sum_induction_nonempty _ (v · ≤ 1 * B)
      (fun s t a b => (aux_sym_6589 s t).trans (max_le a b)) Finset.univ_nonempty fun d _ =>
        (one v (hu d)).trans_le ((k d).trans_eq (one_mul _).symm)) zero_le_one a
    exact (k.trans_eq (one_mul _)).trans (up v b)

private theorem finrank_card_le_of_sum_lem_2 [Nonempty δ] {θ : γ → K} {w : β →
    K} (hw : w ≠ 0) {m : K} (m₀ : m ≠ 0)
    {u : γ → δ → K} (hu : ∀ r d, IsOfFinOrder (u r d)) {s : γ → δ → γ} {t : γ → δ → β}
    (h : ∀ r, m * θ r ^ 4 = ∑ d, u r d * (θ (s r d) * w (t r d) ^ 3)) :
    logHeight θ ≤ finrank ℚ K * Fintype.card δ + logHeight w := by
  have := finrank_card_le_of_sum_lem (δ := δ) (x := m • θ ^ 3) (y := w ^ 3) (fun e =>
    hw (pow_eq_zero_iff three_ne_zero |>.1 e))
    fun v D sum D₀ a => by
      have := Nonempty.intro a
      have := (Function.ne_iff.1 hw).nonempty
      obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
      obtain ⟨b, hb⟩ := Finite.exists_max fun b => v (w b)
      have k := sum (u r) (fun d => θ (s r d) * w (t r d) ^ 3) (v (θ r) * v (w b) ^ 3)
        (hu r) fun d => by
        rw [map_mul, map_pow]
        gcongr
        exacts [hr _, hb _]
      rw [← h, map_mul, map_pow] at k
      refine ⟨b, ?_⟩
      simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
      refine le_trans (b := v m * v (θ r) ^ 3) (by gcongr; exact hr a) ?_
      rcases (v.nonneg (θ r)).eq_or_lt with z | p
      · rw [← z, zero_pow three_ne_zero, mul_zero]
        positivity
      · exact le_of_mul_le_mul_left (by linarith) p
  rw [logHeight_smul_eq_logHeight _ m₀, logHeight_pow, logHeight_pow] at this
  push_cast at this
  linarith [show (0 : ℝ) ≤ finrank ℚ K * Fintype.card δ by positivity]

theorem finrank_card_le_of_sum_lem_3 [Nonempty ε] {θ : γ → K} (hθ : θ ≠ 0) {x : α → K} {n : ℕ} {u : α → ε →
    K}
    (hu : ∀ a d, IsOfFinOrder (u a d)) {s : α → ε → Fin n → γ} (h : ∀ a, x a = ∑ d, u a d * ∏ i,
      θ (s a d i)) :
    logHeight x ≤ finrank ℚ K * Fintype.card ε + n * logHeight θ := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.1 hθ
  rw [← logHeight_pow]
  refine finrank_card_le_of_sum_lem (Function.ne_iff.2 ⟨r₀, pow_ne_zero n hr₀⟩) fun v D sum _ a => ?_
  have := Nonempty.intro r₀
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => v (θ r)
  refine ⟨r, h a ▸ sum _ _ _ (hu a) fun d => ?_⟩
  rw [map_prod, Pi.pow_apply, map_pow]
  exact (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hr _).trans_eq (by simp)

theorem finrank_card_le_of_ring_hom_lem_2 [Nonempty δ] [Nonempty ε] (i : L →+* ℂ) (i' : L' →+* ℂ) {y : α →
    L} {w : β → L'}
    (hw : w ≠ 0) {θ : γ → ℂ} (hθ : θ ≠ 0) {m n : ℕ} (m₀ : m ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ r, ∃ (u : δ → ℂ) (s : δ → γ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧
      m * θ r ^ 4 = ∑ d, u d * (θ (s d) * i' (w (t d)) ^ 3))
    (h' : ∀ a, ∃ (u : ε → ℂ) (s : ε → Fin n → γ), (∀ d, IsOfFinOrder (u d)) ∧
      c * i (y a) = ∑ d, u d * ∏ k, θ (s d k)) :
    logHeight y / finrank ℚ L ≤ Fintype.card ε + n *
      (Fintype.card δ + logHeight w / finrank ℚ L') := by
  choose u s t hu h using h
  choose u' s' hu' h' using h'
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have m₁ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have alg := of_complex_sum_lem_4 (y := θ) fun r =>
    ⟨fun d => (m : ℂ)⁻¹ * (u r d * i' (w (t r d)) ^ 3), s r,
    fun d => (isAlgebraic_natCast m).inv.mul ((root (hu r d)).mul
      (((Algebra.IsAlgebraic.isAlgebraic _).algHom i'.toRatAlgHom).pow 3)), by
    rw [← inv_mul_cancel_left₀ m₁ (θ r ^ 4), h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring⟩
  obtain ⟨K, _, _, j, f, f', z, hf, hf', hz⟩ := aux_lem_7612 i i'
    (x := Sum.elim θ (Sum.elim (Function.uncurry u) (Function.uncurry u')))
    (by rintro (r | ⟨r, d⟩ | ⟨a, d⟩); exacts [alg r, root (hu r d), root (hu' a d)])
  have fin {a} (k : IsOfFinOrder (j a)) : IsOfFinOrder a :=
    (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 k
  have k₁ := finrank_card_le_of_sum_lem_2 (θ := fun r => z (.inl r)) (w := fun b => f' (w b)) (m := m)
    (fun e => hw (funext fun b => (map_eq_zero f').1 (congrFun e b))) (Nat.cast_ne_zero.2 m₀)
    (u := fun r d => z (.inr (.inl (r, d)))) (fun r d => fin (hz _ ▸ hu r d)) (s := s) (t := t)
    fun r => j.injective (by simpa [hz, hf'] using h r)
  have k₂ := finrank_card_le_of_sum_lem_3 (θ := fun r => z (.inl r))
    (fun e => hθ (funext fun r =>
      (hz (.inl r)).symm.trans ((congrArg j (congrFun e r)).trans (map_zero j))))
    (u := fun a d => z (.inr (.inr (a, d)))) (fun a d => fin (hz _ ▸ hu' a d)) (s := s') fun _ =>
      rfl
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← finrank_of_ring_hom_lem_2 f, ← finrank_of_ring_hom_lem_2 f', div_le_iff₀ d₀, add_mul,
    mul_assoc, add_mul, div_mul_cancel₀ _ d₀.ne']
  refine le_trans (le_of_eq_of_le ?_ k₂) (by
    nlinarith [mul_le_mul_of_nonneg_left k₁ (Nat.cast_nonneg n)])
  rcases eq_or_ne y 0 with rfl | hy
  · exact congrArg _ (funext fun a => j.injective (by simpa [hz] using h' a))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
  obtain ⟨c, rfl⟩ : ∃ b, j b = c :=
    ⟨(∑ d, z (.inr (.inr (a, d))) * ∏ k, z (.inl (s' a d k))) / f (y a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h']
    simp [hz]⟩
  rw [← logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀)]
  exact congrArg _ (funext fun a => j.injective (by simpa [hz, hf] using h' a))

end AuxNs4304

end
