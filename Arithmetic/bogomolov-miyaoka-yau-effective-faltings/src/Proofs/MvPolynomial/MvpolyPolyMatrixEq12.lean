module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.Matrix.MatrixDetRingHom20
public import Proofs.MvPolynomial.MvpolyPolyFinset3
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3913 (sum_lem_232 sum_lem_183 mvpolyDef_26 eq_of_mvpoly_lem_287 card_of_mvpoly_lem_2
  of_mvpoly_poly_lem_97 of_mvpoly_poly_lem_95)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72 (AuxNs302 of_mvpoly_lem_257)
open Fintype (card)
open scoped Matrix

namespace MvpolyPolyNs93

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem aux_sym_2151 {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = mvpolyPolyEvalDef_14 q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyEvalDef_14]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [aux_sym_636]) fun i => ?_
    rcases i with k | j <;> simp [aux_sym_636]
  · simp

theorem of_mvpoly_poly_lem_53 (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : AuxNs302 d b f) : aux_sym_388 (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := sum_of_mvpoly_lem_2 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      aux_sym_6714 (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (aux_lem_8754 (aux_sym_10023 (hf.2 k) _) (aux_lem_9332 (mvpoly_lem_226 θ) k))
  rw [Finset.card_range] at this
  exact aux_sym_6714 (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem aux_iff_lem_851 : 𝒮.AuxNs315 c t ϑ ↔ mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 ∧
    mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [AuxNs1544.AuxNs315, AuxNs1544.aux_sym_271, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def cardDef_14 (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.auxDef_7086 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem sum_eq_lem_62 (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, cardDef_14 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [sum_lem_232, sum_lem_183, Fintype.sum_sum_type]
  simp only [cardDef_14, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem aux_iff_lem_1177 (z : Fin (card σ) → γ → S) : 𝒮.aux_decl_392 c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => cardDef_14 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, sum_eq_lem_62]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [sum_eq_lem_62, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem matrix_iff_lem_14 {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev cardDef_113 (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev auxDef_6388 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (cardDef_95 γ σ s r n ⊕ cardDef_113 σ s)

def auxDef_6260 : Fin s → auxDef_6388 γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def auxDef_12636 : auxDef_6388 γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def aux_sym_3608 : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (auxDef_6388 γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def aux_sym_201 [Fintype γ] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (auxDef_6388 γ σ s r n) ℤ :=
  subst auxDef_6260 auxDef_12636 (mvpolyDef_26 𝒮 Sum.inl (aux_sym_3608 p) (.inl i))

def aux_decl_84 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) : MvPolynomial (auxDef_6388 γ σ s r n) ℤ :=
  subst auxDef_6260 auxDef_12636 (AuxNs3913.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (AuxNs3913.lift Sum.inl (𝒮.A l) * AuxNs3913.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (auxDef_6388 γ σ s r n) ℤ
  | .inl _ => subst auxDef_6260 auxDef_12636 (AuxNs3913.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * aux_decl_84 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, aux_sym_201 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (u : cardDef_95 γ σ s r n → S)
  (w : cardDef_113 σ s → S)

omit [Field S] in
theorem aux_eq_lem_601 : Sum.elim c (Sum.elim u w) ∘ auxDef_6260 = auxDef_6660 u := rfl

omit [Field S] in
theorem aux_eq_lem_3341 : Sum.elim c (Sum.elim u w) auxDef_12636 = AuxNs3140 u := rfl

theorem aeval_of_mvpoly_poly_lem_3 (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst auxDef_6260 auxDef_12636 (AuxNs3913.lift Sum.inl f)) =
      mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) f := by
  rw [aux_sym_2151, of_mvpoly_poly_lem_97]
  rfl

theorem aeval_lem_15 : aeval (Sum.elim c (Sum.elim u w)) (aux_decl_84 𝒮) =
    mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (𝒮.A l) * mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) 𝒮.B) := by
  simp only [aux_decl_84, map_mul, map_prod, aeval_of_mvpoly_poly_lem_3]

theorem poly_aeval_of_card_lem [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (𝒮.A (.inl i)) ≠ 0) (hB : mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (aux_sym_201 𝒮 i p) =
      mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (Polynomial.derivative 𝒮.W) *
        mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (𝒮.A (.inl i)) * mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) 𝒮.B *
          cardDef_14 𝒮 c (auxDef_6660 u) (AuxNs3140 u) (aux_sym_4468 u) p (.inl i) := by
  have h := eq_of_mvpoly_lem_287 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (auxDef_6660 u) (AuxNs3140 u) (aux_sym_3608 p) (.inl i) hW hA hB
  rw [aux_sym_201, aux_sym_2151, aux_eq_lem_601, aux_eq_lem_3341, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [cardDef_14, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [aux_sym_3608, aux_sym_636, aux_sym_4468]
  · simp only [cardDef_14, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [aux_sym_3608, aux_sym_636, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (u : cardDef_95 γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_ne_zero_lem_12 {t : Fin s → S} {ϑ : S} (h : 𝒮.AuxNs315 c t ϑ) :
    mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 ∧ mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem aux_iff_lem_1725 : (𝒮.AuxNs315 c (auxDef_6660 u) (AuxNs3140 u) ∧ 𝒮.aux_decl_392 c (auxDef_6660 u) (AuxNs3140 u) (aux_sym_4468 u)) ↔
    ∃ w : cardDef_113 σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, h_step_26873⟩
    have h_step_30317 := (aux_iff_lem_851 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := poly_ne_zero_lem_12 𝒮 c hreg
    rw [aux_iff_lem_1177, matrix_iff_lem_14 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, MatrixDetNs24.matrix_iff_lem_15] at h_step_26873
    obtain ⟨R, hR⟩ := h_step_26873
    refine ⟨Sum.elim (fun _ => (mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (𝒮.A l) * mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aeval_of_mvpoly_poly_lem_3]
      exact h_step_30317.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_lem_15, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ h_step_30317.2, sub_self]
    · have e := fun p => poly_aeval_of_card_lem 𝒮 c u (Sum.elim (fun _ => (mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) (𝒮.A l) *
          mvpolyPolyEvalDef_14 c (auxDef_6660 u) (AuxNs3140 u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have h_step_21673 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at h_step_21673
      simp only [Matrix.of_apply] at h_step_21673
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, h_step_21673]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aeval_of_mvpoly_poly_lem_3] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_lem_15, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (aux_iff_lem_851 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := poly_ne_zero_lem_12 𝒮 c hreg
    rw [aux_iff_lem_1177, matrix_iff_lem_14 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, MatrixDetNs24.matrix_iff_lem_15]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => poly_aeval_of_card_lem 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section AuxNs6858
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem aux_lem_27481 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact aux_lem_33424 hP (aux_lem_16499 hQ)

omit [Fintype γ] [Fintype σ] in
theorem aux_sym_413 {τ : Type} (b : ℕ) : aux_sym_388 b (1 : MvPolynomial τ ℤ) := by
  simpa using mvpoly_lem_66 (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem of_card_lem_94 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    aux_sym_388 (g + 1) (aux_sym_3608 (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact aux_sym_6714 (by omega) (mvpoly_lem_226 _)
  · exact mvpoly_lem_83 _
  · exact mvpoly_lem_83 _
  · simp only [aux_sym_3608, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact aux_sym_413 _
    · exact mvpoly_lem_83 _

omit [Fintype γ] in
theorem of_mvpoly_poly_lem_92 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : AuxNs302 g g f) :
    aux_sym_388 (4 * g + 1) (subst (auxDef_6260 (σ := σ) (r := r) (n := n)) auxDef_12636 (AuxNs3913.lift Sum.inl f)) :=
  aux_sym_6714 (by omega) (of_mvpoly_poly_lem_53 _ _ (of_mvpoly_poly_lem_95 Sum.inl_injective hf))

omit [Fintype γ] in
theorem poly_of_mvpoly_lem_13 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : AuxNs302 g g f) :
    aux_sym_388 (4 * g + 1)
      (subst (auxDef_6260 (σ := σ) (r := r) (n := n)) auxDef_12636 (AuxNs3913.lift Sum.inl (Polynomial.derivative f))) :=
  aux_sym_6714 (by omega) (of_mvpoly_poly_lem_53 _ _ (of_mvpoly_poly_lem_95 Sum.inl_injective (of_mvpoly_lem_257 hf)))

omit [Fintype γ] in
theorem aux_lem_32456 (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l)) :
    aux_sym_388 ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (aux_decl_84 (n := n) 𝒮) := by
  rw [aux_decl_84, map_mul, map_prod]
  simp_rw [map_mul]
  have := prod_of_mvpoly_lem_2 Finset.univ _ fun l _ =>
    aux_lem_8754 (of_mvpoly_poly_lem_92 (σ := σ) (r := r) (n := n) (hA l)) (of_mvpoly_poly_lem_92 hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact aux_lem_8754 (poly_of_mvpoly_lem_13 hW) this

theorem aux_lem_5012 (hγ : card γ ≤ g) (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : aux_sym_388 (16 * g + s + 21) (aux_sym_201 (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, AuxNs302 g g f → AuxNs302 (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => aux_sym_6714 (by omega) (hf.2 k)⟩
  have h := of_mvpoly_poly_lem_53 (auxDef_6260 (σ := σ) (r := r) (n := n)) auxDef_12636
    (card_of_mvpoly_lem_2 𝒮 Sum.inl_injective (of_card_lem_94 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact aux_sym_6714 (by omega) h

variable [DecidableEq σ]

theorem of_card_lem_4 (hγ : card γ ≤ g) (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B) (hA : ∀ l, AuxNs302 g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : aux_sym_388 (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine aux_sym_6714 ?_ (of_mvpoly_poly_lem_92 (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := aux_lem_27481
      (aux_lem_8754 (mvpoly_lem_226 (.inr (.inr (.inl ())) : auxDef_6388 γ σ s r n)) (aux_lem_32456 𝒮 hW hB hA))
      (aux_sym_413 _)
    refine aux_sym_6714 ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := sum_of_mvpoly_lem_2 Finset.univ _ fun p _ =>
      aux_lem_8754 (aux_lem_5012 𝒮 hγ hW hB hA i p) (mvpoly_lem_226 (.inr (.inr (.inr (p, i'))) : auxDef_6388 γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : aux_sym_388 (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (auxDef_6388 γ σ s r n) ℤ) := by
      split_ifs
      · exact aux_sym_413 _
      · exact mvpoly_lem_83 _
    refine aux_sym_6714 ?_ (aux_lem_27481 hs hc)
    nlinarith

end AuxNs6858

end MvpolyPolyNs93

open MvpolyPolyNs93 in
theorem aux_lem_22883 : mvpolyCardDef_9 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨cardDef_113 σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => aux_sym_6714 (hN.trans hX) (of_card_lem_4 𝒮 hγ hW hB hA j), fun S _ _ c u => aux_iff_lem_1725 𝒮 c u⟩
  simp only [cardDef_113, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
