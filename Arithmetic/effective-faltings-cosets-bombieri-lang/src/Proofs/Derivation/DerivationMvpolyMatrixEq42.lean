module
public import Proofs.Derivation.DerivationMatrixDet20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6593
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479.AuxNs370

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem eq_of_derivation_lem_761 {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    aux_sym_6468 f g (v + h) = aux_sym_6468 f g v + aux_sym_6468 f g h := by
  simp only [aux_sym_6468, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem eq_of_derivation_lem_170 {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    aux_sym_6468 f g (a • v) = a * aux_sym_6468 f g v := by
  simp only [aux_sym_6468, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_derivation_lem_778 {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    aux_sym_6468 f g (-v) = -aux_sym_6468 f g v := by
  simp only [aux_sym_6468, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem eq_of_derivation_submodule_lem_3 {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, aux_sym_6468 f g (b x) = aux_sym_6468 f' g' (b x)) {v : Derivation ℚ K K}
    (aux_sym_6589 : v ∈ Submodule.span K (Set.range b)) : aux_sym_6468 f g v = aux_sym_6468 f' g' v := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [aux_sym_6468]
  | add x y _ _ hx hy => rw [eq_of_derivation_lem_761, eq_of_derivation_lem_761, hx, hy]
  | smul a x _ hx => rw [eq_of_derivation_lem_170, eq_of_derivation_lem_170, hx]

theorem eq_of_derivation_lem_508 {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    aux_sym_6468 f γ v = γ l * aux_sym_6468 f (fun k => γ k / γ l) v := by
  simp only [aux_sym_6468, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem sum_eq_of_derivation_lem_24 (bracket : derivationDef_72) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : aux_sym_6468 f γ x = 0) (hy : aux_sym_6468 f γ y = 0) :
    aux_sym_6468 f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : aux_sym_6468 f (fun k => γ k / γ l) x = 0 := by
    rw [eq_of_derivation_lem_508 f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : aux_sym_6468 f (fun k => γ k / γ l) y = 0 := by
    rw [eq_of_derivation_lem_508 f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [eq_of_derivation_lem_508 f γ hl, bracket K (Fin n) f _ x y hx' hy', derivationSumDef_16, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def auxDef_2839 {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def auxDef_4756 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem eq_of_derivation_lem_238 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = auxDef_2839 g χ k * (D (auxDef_4756 f g χ k) / auxDef_4756 f g χ k) := by
  unfold auxDef_2839 auxDef_4756
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem aux_eq_zero_lem_658 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → auxDef_2839 g χ k = 0 ∧ auxDef_4756 f g χ k = f k) ∧
    (χ k = 1 → auxDef_2839 g χ k = g k ∧ auxDef_4756 f g χ k = g k) ∧
    (χ k = 2 → auxDef_2839 g χ k = 1 + g k ∧ auxDef_4756 f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [auxDef_2839, auxDef_4756, h]

end Algebra

section AuxNs1675

theorem aux_le_lem_9766 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ aux_sym_219 w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem aux_eq_lem_6927 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem sum_le_of_matrix_det_lem_3 {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < aux_sym_219 w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * aux_sym_219 w (fun α => A α ∘ .inl) ≤
        aux_decl_754 w N * aux_sym_219 w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < aux_sym_219 w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (h_step_42846 : w ρ ≤ B) (aux_sym_5181 : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * aux_sym_219 w (fun α => A α ∘ .inl) ≤ aux_decl_754 w N * B * aux_sym_219 w A := by
  have h_step_23058 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one h_step_23058]; exact hγ k)
    (fun _ a => by rw [hsum, aux_sym_5181 a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := aux_sym_219 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := aux_le_lem_9766 w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ aux_decl_754 w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (aux_decl_754 w N * aux_sym_219 w A) := mul_le_mul_of_nonneg_left h h_step_23058.le
    _ ≤ B * (aux_decl_754 w N * aux_sym_219 w A) := mul_le_mul_of_nonneg_right h_step_42846 (mul_nonneg hs hA.le)
    _ = aux_decl_754 w N * B * aux_sym_219 w A := by ring

theorem matrix_det_le_lem_25 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < aux_sym_219 w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        aux_sym_219 w (fun α => A α ∘ .inl) ^ 2 ≤ aux_decl_754 w N * aux_sym_219 w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (aux_sym_4565 h_step_8088 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < aux_sym_219 w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (h_step_42846 : w ρ ≤ B)
    (h_step_3470 : ∀ a x, ∑ k, (C k * A (aux_sym_4565 k) (.inl a) * A (h_step_8088 k) x - C k * A (h_step_8088 k) (.inl a) * A (aux_sym_4565 k) x) = 0 ∧
      ∑ k, (C k * A (aux_sym_4565 k) x * A (h_step_8088 k) (.inl a) - C k * A (h_step_8088 k) x * A (aux_sym_4565 k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (aux_sym_4565 k) (.inr a) * A (h_step_8088 k) (.inr b) -
        C k * A (h_step_8088 k) (.inr a) * A (aux_sym_4565 k) (.inr b))).det * aux_sym_219 w (fun α => A α ∘ .inl) ^ 2 ≤
      aux_decl_754 w N * B ^ Fintype.card μ * aux_sym_219 w A ^ 2 := by
  have h_step_23058 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim aux_sym_4565 h_step_8088
  set r : Fin n ⊕ Fin n → ι := Sum.elim h_step_8088 aux_sym_4565
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (aux_sym_4565 k) x * A (h_step_8088 k) y - C k * A (h_step_8088 k) x * A (aux_sym_4565 k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one h_step_23058]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one h_step_23058]; exact hC k)
    (fun a x => ⟨by rw [key, (h_step_3470 a x).1, zero_div], by rw [key, (h_step_3470 a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (aux_sym_4565 k) (.inr a) * A (h_step_8088 k) (.inr b) -
    C k * A (h_step_8088 k) (.inr a) * A (aux_sym_4565 k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := aux_sym_219 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos h_step_23058 _
  have hs : 0 ≤ aux_decl_754 w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (aux_decl_754 w N * aux_sym_219 w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (aux_decl_754 w N * aux_sym_219 w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_23058.le h_step_42846 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = aux_decl_754 w N * B ^ Fintype.card μ * aux_sym_219 w A ^ 2 := by ring

end AuxNs1675

section Values
variable (𝒮 : AuxNs1802)

theorem sum_eq_lem_578 (values : AuxNs1781) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem sum_lem_59 (values : AuxNs1781) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem eq_of_derivation_finset_lem (X : AuxNs1544 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.aux_sym_9047 i w f) (a : κ) :
    aux_sym_6674 X Φ (derivationDef_54 X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold aux_sym_6674; exact if_pos h

theorem log_sum_of_derivation_lem (X : AuxNs1544 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X u) i w) ^ 2)) / 𝒮.J i =
      2 * (auxDef_13294 X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, auxDef_13294]
  rw [← mul_finsum]; push_cast; ring

end Values

end aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6593

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479.AuxNs370 AuxNs6593

theorem aux_sym_6203 : AuxNs6041 := by
  intro values aux_sym_7738 aux_sym_4871 aux_sym_8360 aux_sym_4531 h_step_28606 bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb aux_sym_6589 ht h_step_26873
    hinv aux_sym_5181 hlast h_step_3470 aux_sym_6395 h_step_12787 h_step_41736
  classical
  obtain ⟨hq, -, -, aux_sym_8036, -, -, -, h_step_31150⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨aux_sym_7039, hnon, -⟩ := aux_sym_7738
  have hb₁ : aux_sym_311 X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : aux_sym_311 X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, h_step_29483⟩ := aux_sym_4871 𝒮 X Φ _ b r' v hΦ hb aux_sym_6589 h_step_26873
  obtain ⟨hV₁, h_step_55637⟩ := aux_sym_4871 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨h_step_47763, h_step_5655⟩ := aux_sym_4871 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := aux_sym_4531 Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := h_step_28606 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have h_step_43093 : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), aux_sym_6468 p.1 p.2 z = aux_sym_6468 f₀ g₀ z :=
    fun p hp _ hz => eq_of_derivation_submodule_lem_3 (h_step_12787 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_step_49497 : ∀ p ∈ 𝒯, ∀ x, aux_sym_6468 p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((h_step_12787 p hp).1 _).trans (aux_sym_5181 x)
  have aux_sym_8385 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (aux_sym_6468 f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (h_step_12787 p hp).1 z, aux_sym_6468, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * auxDef_2839 (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => auxDef_4756 p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have h_step_54558 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (aux_sym_6468 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← h_step_43093 p hp _ (hmem x y), sum_eq_of_derivation_lem_24 bracket p.1 p.2 _ _ hl
      (fun k D => eq_of_derivation_lem_238 p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (h_step_49497 p hp x) (h_step_49497 p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨aux_sym_9774, h_step_45543⟩ : ∃ aux_sym_9774 : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      aux_sym_9774 = Matrix.of fun a a' => t * X.ι (aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : aux_sym_9774.det =
      t ^ c * X.ι (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : aux_sym_9774 = t • X.ι.mapMatrix (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [h_step_45543]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have aux_sym_5432 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have h_step_37223 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (aux_sym_8036 _ h0).mono fun i hi _ => hi
  have aux_sym_8776 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => sum_eq_lem_578 𝒮 values _ _
  have h_step_6284 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have h_step_43 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have h_step_35134 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have h_step_18358 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => sum_lem_59 𝒮 values _ _ _ _ _
  have h_step_13130 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i aux_sym_9774.det = (aux_sym_9774.map (𝒮.𝔸.val i)).det := h_step_31150 (Fin c) aux_sym_9774
  have aux_sym_672 : ∀ᶠ i in 𝒮.U, ∀ w,
      aux_sym_5179 w (𝒮.𝔸.val i (t * X.ι (aux_sym_6468 f₀ g₀ (b (.inr ()))))) *
          aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        aux_decl_754 (aux_sym_195 w) N₁ * bound 𝒮 μ i w ^ 1 * aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X b) i w) ∧
      aux_sym_5179 w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        aux_decl_754 (aux_sym_195 w) N₂ * bound 𝒮 μ i w ^ c *
          aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [h_step_41736, aux_sym_5432, h_step_37223, aux_sym_8776, h_step_6284, h_step_43, h_step_35134, h_step_18358, h_step_13130, hV, hV₁] with
      i hs e0 h_step_41753 h_step_37135 h_step_45213 h_step_2131 aux_sym_898 h_step_35236 h_step_31148 h_step_41242 h_step_50547
    intro w
    obtain ⟨p, hp, h_step_38512⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (h_step_12787 p hp).1]; simp [aux_sym_6468, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have h_step_4685 : 0 < aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((aux_sym_195 w).pos_iff.2 (h_step_41753 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (aux_sym_195 w).pos_iff.1 h_step_4685
    have h_step_40523 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have h_step_42846 : aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [aux_sym_7039]; exact (h_step_38512 l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * aux_sym_6674 X Φ (derivationDef_54 X b) i w ⟨p.1 k, (h_step_38512 k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (aux_sym_6468 f₀ g₀ (b z))) := fun z => by
      rw [← aux_sym_8385 p hp z, h_step_37135 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [eq_of_derivation_finset_lem 𝒮 X Φ b i w (h_step_38512 k).1 (h_step_38512 k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := sum_le_of_matrix_det_lem_3 (aux_sym_195 w) N₁ (hN₁ ℚ (aux_sym_195 w)) (aux_sym_6674 X Φ (derivationDef_54 X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (h_step_38512 k).1⟩) _ _ (h_step_41242.1 w) hρ hle h_step_42846
        (fun a => (hA (.inl a)).trans (by rw [aux_sym_5181 a, map_zero, mul_zero, e0]))
      rw [hA, aux_sym_7039] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.aux_sym_9047 i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have h_step_49023 : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.aux_sym_9047 i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.aux_sym_9047 i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.aux_sym_9047 i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => aux_eq_zero_lem_658 p.1 (fun k => p.2 k / p.2 l) χ k
      have h_step_47369 : ∀ k, C p l χ k = t * X.ι (p.2 l * auxDef_2839 (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have h_step_8811 : ∀ k, φ p l χ k = auxDef_4756 p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have aux_sym_514 : ∀ k, ¬ X.aux_sym_9047 i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.aux_sym_9047 i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [AuxNs1544.aux_sym_9047, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := h_step_45213 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ h_step_40523] at hmul
        have hg1 : aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right h_step_4685).1 h
        have hlt : aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [aux_sym_7039]; exact hne1)
        have h1 : aux_sym_195 (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, h_step_2131 p hp k l]; exact aux_eq_lem_6927 (hnon q) hlt
        have h_step_10306 : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((h_step_12787 p hp).2 k l).2.resolve_left h_step_10306, ?_, h_step_10306⟩
        intro q' hq' _
        cases hq'
        rw [← aux_sym_7039]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases h_step_49023 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases h_step_49023 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases h_step_49023 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (aux_sym_514 k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.aux_sym_9047 i w (φ p l χ k) := by
        intro k; rw [h_step_8811 k]
        rcases h_step_49023 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(h_step_38512 k).1, (h_step_38512 k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((h_step_12787 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(aux_sym_514 k hna).2.1, (aux_sym_514 k hna).2.2.1⟩
      have h_step_32698 : ∀ k, aux_sym_195 w (𝒮.𝔸.val i (C p l χ k)) ≤ aux_sym_195 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [h_step_47369 k]
        rcases h_step_49023 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact h_step_4685.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ h_step_40523]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := aux_sym_514 k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ h_step_40523, map_add, mul_add, aux_sym_898 p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_step_38512 k).1⟩ x *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_step_38512 k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (aux_sym_6468 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← h_step_54558 p hp l χ h_step_40523 h0 h1 h2 x y, h_step_35236 p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [eq_of_derivation_finset_lem 𝒮 X Φ _ i w (h_step_38512 k).1 (h_step_38512 k).2.1, eq_of_derivation_finset_lem 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := matrix_det_le_lem_25 (aux_sym_195 w) N₂ (hN₂ ℚ (aux_sym_195 w))
        (aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (h_step_38512 k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (h_step_50547.1 w) hρ h_step_32698 h_step_42846
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_step_3470 a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, eq_of_derivation_lem_778, h_step_3470 a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have h_step_1412 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_step_38512 k).1⟩ (.inr a) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_step_38512 k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, h_step_31148]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), h_step_45543]; rfl
      rw [h_step_1412, aux_sym_7039, Fintype.card_fin] at h
      exact h
  have lin := aux_sym_8360 𝒮
    (fun i w => aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X b) i w)) _ _ μ N₁ 1
    (t * X.ι (aux_sym_6468 f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [aux_sym_672, hV, hV₁] with i hL aux_sym_6589 hv₁
      exact ⟨hv₁.2, aux_sym_6589.2, fun w => ⟨hv₁.1 w, aux_sym_6589.1 w, (hL w).1⟩⟩) h_step_55637 h_step_29483
  have aux_sym_8406 := aux_sym_8360 𝒮
    (fun i w => aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 aux_sym_6395))
    (by
      filter_upwards [aux_sym_672, hV₁, h_step_47763] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((h_step_5655.const_mul 2).congr fun i => (log_sum_of_derivation_lem 𝒮 X Φ _ i).symm)
    ((h_step_55637.const_mul 2).congr fun i => (log_sum_of_derivation_lem 𝒮 X Φ _ i).symm)
  push_cast at lin aux_sym_8406
  linarith

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
