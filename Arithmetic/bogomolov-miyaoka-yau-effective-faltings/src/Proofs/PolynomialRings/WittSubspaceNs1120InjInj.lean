import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus

variable {g n N : ℕ} {co : Fin N → WittSubspaceNs16 n}

private def injInjDef (matrix_linear_eq_lem_10524 : Function.Injective co) (q : WittSubspaceNs16 n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co matrix_linear_eq_lem_10524).symm ⟨q, hq⟩

private theorem polynomial_rings_eq_of_inj_lem_22 (matrix_linear_eq_lem_10524 : Function.Injective co) (q : WittSubspaceNs16 n) (hq : q ∈ Set.range co) :
    co (injInjDef matrix_linear_eq_lem_10524 q hq) = q :=
  Equiv.apply_ofInjective_symm matrix_linear_eq_lem_10524 ⟨q, hq⟩

private def injCardDef_2 (g : ℕ) (k : Fin (Genus.matrixLinearDef_1230 g).card) : ℕ × ℤ := ((Genus.matrixLinearDef_1230 g).equivFin.symm k).1

private theorem inj_eq_lem_126 (g : ℕ) : Function.Injective (injCardDef_2 g) :=
  Subtype.val_injective.comp (Genus.matrixLinearDef_1230 g).equivFin.symm.injective

private theorem card_mem_lem_44 (g : ℕ) : Set.range (injCardDef_2 g) = Genus.matrixLinearDef_1230 g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((Genus.matrixLinearDef_1230 g).equivFin.symm k).2, fun hq => ⟨(Genus.matrixLinearDef_1230 g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [injCardDef_2]

private theorem polynomial_rings_mem_of_card_lem_4 (hrange : Set.range co = matrixLinearDef_1230 g n) (k : Fin (Genus.matrixLinearDef_1230 g).card) :
    Sum.inl (injCardDef_2 g k) ∈ Set.range co := by
  rw [hrange, matrixLinearDef_1230, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← card_mem_lem_44]
  exact ⟨k, rfl⟩

private def injCardDef (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n)
    (k : Fin (Genus.matrixLinearDef_1230 g).card) : Fin N :=
  injInjDef matrix_linear_eq_lem_10524 _ (polynomial_rings_mem_of_card_lem_4 hrange k)

private def mvpolyPolyInjDef_8 {A : Type} [CommRing A] (matrix_linear_eq_lem_10524 : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : WittSubspaceNs16 n) ∈ Set.range co then z (injInjDef matrix_linear_eq_lem_10524 _ h) else 0

private def mvpolyPolyInjDef_4 {τ : Type} (matrix_linear_eq_lem_10524 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : WittSubspaceNs16 n) ∈ Set.range co then X (v (injInjDef matrix_linear_eq_lem_10524 _ h)) else 0

private theorem polynomial_rings_eq_of_inj_lem_24 {τ A : Type} [CommRing A] (matrix_linear_eq_lem_10524 : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 v i j) = mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 (x ∘ v) i j := by
  unfold mvpolyPolyInjDef_4 mvpolyPolyInjDef_8
  split_ifs <;> simp

private abbrev MvpolyPolyStruct332 (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def cardInjDef (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) :
    Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g + 3) → MvpolyPolyStruct332 g N :=
  Sum.map (injCardDef matrix_linear_eq_lem_10524 hrange) (Sum.map (injCardDef matrix_linear_eq_lem_10524 hrange) id)

private def cardInjDef_2 (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) :
    Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g) → MvpolyPolyStruct332 g N :=
  Sum.elim (fun k => Sum.inl (injCardDef matrix_linear_eq_lem_10524 hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def mvpolyPolyMvpolyDef_240 (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (MvpolyPolyStruct332 g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (cardInjDef_2 matrix_linear_eq_lem_10524 hrange) (T l j) * mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 (Sum.inr ∘ Sum.inl) i j

private def eqns (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) (S : Finset ℕ)
    (P₁ : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (IsPolynomialRingsEqPred900 g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (MvpolyPolyStruct332 g N) ℤ :=
  Sum.elim (fun i => rename (cardInjDef matrix_linear_eq_lem_10524 hrange) (P₁ i)) (Sum.elim (fun a => mvpolyPolyMvpolyDef_240 matrix_linear_eq_lem_10524 hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 s p) (hst : s ≤ t) :
    Bounded2 t p :=
  (combinatorics_graph_eq_lem_6106 σ σ s t p p).1 hst h

private theorem polynomial_rings_lt_lem_172 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mono_le_lem_20 (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem mono_le_lem_60 : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem abs_le_lem_570 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (polynomial_rings_lt_lem_172 _).le

private theorem polynomial_rings_le_lem_680 {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact mono_le_lem_60.iterate k (hx.trans (abs_le_lem_570 d x'))

private theorem mono_le_lem_52 : Monotone IsPolynomialRingsEqPred900 := fun a b h => by
  unfold IsPolynomialRingsEqPred900
  exact polynomial_rings_le_lem_680 (polynomial_rings_le_lem_680 le_rfl h) h

private theorem polynomial_rings_le_lem_460 (g n : ℕ) :
    IsPolynomialRingsEqPred900 g + n * (4 * g + 2) + n * (4 * g + 2) ≤ IsWittSubspaceEqPred164 g n ∧ IsPolynomialRingsEqPred900 g + (4 * g + 4) ≤ IsWittSubspaceEqPred164 g n := by
  set H := IsPolynomialRingsEqPred900 (g + n)
  have h₁ : IsPolynomialRingsEqPred900 g ≤ H := mono_le_lem_52 (by omega)
  have h₂ : g + n ≤ H := abs_le_lem_570 _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := mono_le_lem_20 H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := mono_le_lem_20 _
  have h₅ : ex (ex H) ≤ IsWittSubspaceEqPred164 g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (polynomial_rings_lt_lem_172 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem mvpoly_poly_le_lem_90 {σ : Type} (s : ℕ) : Bounded2 s (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ s s 0 0).2.1

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_poly_tot_deg_le_lem_60 {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : Bounded2 s (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ s s 0 0).2.2.2.1 m hm

private theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) : Bounded2 s (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ s s P P).2.2.2.2.1 h

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 s Q) :
    Bounded2 (s + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 t Q) :
    Bounded2 (s + t) (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (f : σ → τ) :
    Bounded2 s (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, Bounded2 s (f i)) : Bounded2 (s + t.card) (∑ i ∈ t, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem polynomial_rings_prop_of_inj_lem_16 {τ : Type} (matrix_linear_eq_lem_10524 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    Bounded2 1 (mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 v i j) := by
  unfold mvpolyPolyInjDef_4
  split_ifs
  · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := τ) 1 1 (by norm_num)
  · exact mvpoly_poly_inj_le_lem_8 _
  · exact mvpoly_poly_le_lem_90 1

private theorem mvpoly_poly_iff_lem_46 {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, Bounded2 B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, Bounded2 B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact mvpoly_poly_le_lem_90 B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem polynomial_rings_prop_lem_90 (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) (S : Finset ℕ)
    (P₁ : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, Bounded2 (IsPolynomialRingsEqPred900 g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ IsPolynomialRingsEqPred900 g)
    (hT : ∀ l j, Bounded2 (IsPolynomialRingsEqPred900 g) (T l j)) (a) : Bounded2 (IsPolynomialRingsEqPred900 g + (4 * g + 4)) (eqns matrix_linear_eq_lem_10524 hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hP₁ i) _) (by omega)
  · have h₁ : Bounded2 (IsPolynomialRingsEqPred900 g + 1) (C ((small g ^ e : ℕ) : ℤ) * mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 (Sum.inl : Fin N → MvpolyPolyStruct332 g N) a.1 a.2) :=
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 _ _ (by simpa using he)) (polynomial_rings_prop_of_inj_lem_16 matrix_linear_eq_lem_10524 _ _ _)
    have h₂ := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (4 * g + 2))
      (fun j => rename (cardInjDef_2 matrix_linear_eq_lem_10524 hrange) (T a.2 j) * mvpolyPolyInjDef_4 matrix_linear_eq_lem_10524 (Sum.inr ∘ Sum.inl : Fin N → MvpolyPolyStruct332 g N) a.1 j)
      fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hT _ _) _) (polynomial_rings_prop_of_inj_lem_16 matrix_linear_eq_lem_10524 _ _ _)
    rw [Finset.card_range] at h₂
    have := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 h₁ (by omega : IsPolynomialRingsEqPred900 g + 1 ≤ IsPolynomialRingsEqPred900 g + 1 + (4 * g + 2))) (mvpoly_poly_tot_deg_eq_lem_20 h₂)
    rw [← sub_eq_add_neg] at this
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 this (by omega)
  · show Bounded2 _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_inj_lem_16 matrix_linear_eq_lem_10524 _ _ _) (by omega)
    · exact mvpoly_poly_le_lem_90 _

private theorem artin_galois_eq_lem_9782 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : SchemesCurvesNs12 A g n) (q : WittSubspaceNs16 n) :
    (D.map ρ).wittSubspaceDef_20 q = ρ (D.wittSubspaceDef_20 q) := by
  rcases q with q | q <;> simp [SchemesCurvesNs12.wittSubspaceDef_20, SchemesCurvesNs12.map, CoreArithmeticNs2430.map, CoreArithmeticNs2430.c]

private theorem polynomial_rings_mem_lem_242 (hrange : Set.range co = matrixLinearDef_1230 g n) (i : Fin n) {j : ℕ} (prop_fld_236 : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : WittSubspaceNs16 n) ∈ Set.range co := by
  rw [hrange, matrixLinearDef_1230, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem polynomial_rings_eq_of_inj_lem_12 (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) {A : Type} [CommRing A]
    (D : SchemesCurvesNs12 A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 (D.wittSubspaceDef_20 ∘ co) i j = D.val i j := by
  unfold mvpolyPolyInjDef_8
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [polynomial_rings_eq_of_inj_lem_22, SchemesCurvesNs12.wittSubspaceDef_20]
  · exact absurd (polynomial_rings_mem_lem_242 hrange i h₀ hj) h

private theorem sum_eq_lem_1842 {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    value_2 p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold value_2
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem coeff_eq_zero_lem_164 {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : CoreArithmeticNs2430 L g)
    (hC : C.PolynomialRingsNs34) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : IsCoeffEqZeroPred6 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at this
  simp [CoreArithmeticNs2430.map, this]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_356 (matrix_linear_eq_lem_10524 : Function.Injective co) (hrange : Set.range co = matrixLinearDef_1230 g n) (S : Finset ℕ)
    (P₁ : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus.matrixLinearDef_1230 g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : SchemesCurvesNs12 L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (eqns matrix_linear_eq_lem_10524 hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem (injCardDef_2 g))
        (Sum.elim (z ∘ injCardDef matrix_linear_eq_lem_10524 hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem (injCardDef_2 g)) b) (T l j) * mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u)) ∘ cardInjDef matrix_linear_eq_lem_10524 hrange =
      Sum.elim (ρ ∘ M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem (injCardDef_2 g)) (Sum.elim (z ∘ injCardDef matrix_linear_eq_lem_10524 hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [cardInjDef, injCardDef, polynomial_rings_eq_of_inj_lem_22, SchemesCurvesNs12.wittSubspaceDef_20, CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]
  have h₂ : Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u)) ∘ cardInjDef_2 matrix_linear_eq_lem_10524 hrange =
      Sum.elim (ρ ∘ M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem (injCardDef_2 g)) b := by
    funext v
    rcases v with k | k <;> simp [cardInjDef_2, injCardDef, polynomial_rings_eq_of_inj_lem_22, SchemesCurvesNs12.wittSubspaceDef_20, CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]
  have h₃ : Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).wittSubspaceDef_20 ∘ co := by
    funext p
    simp [artin_galois_eq_lem_9782]
  have h₄ : Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, mvpolyPolyMvpolyDef_240, map_sub, map_mul,
    map_sum, aeval_C, polynomial_rings_eq_of_inj_lem_24, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [polynomial_rings_eq_of_inj_lem_12 matrix_linear_eq_lem_10524 hrange (M.map ρ) i (by simp [SchemesCurvesNs12.map, hM]) l.2]
  simp [SchemesCurvesNs12.map]

theorem polynomial_rings_eq_lem_4572 : IsCoreArithmeticEqPred1932 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 linear val_fld_2018 transfer g n N S₀ co hg h_eq_hyp_2056 matrix_linear_eq_lem_10524 hrange S hS
  obtain ⟨P₁, h_step_hyp_62694, hP₁⟩ :=
    core_arithmetic_eq_lem_11594.form g _ S₀ (injCardDef_2 g) hg h_eq_hyp_2056 (inj_eq_lem_126 g) (card_mem_lem_44 g) S hS
  obtain ⟨e, T, he, h_le_hyp_12414, hT⟩ := transfer g _ S₀ (injCardDef_2 g) hg h_eq_hyp_2056 (inj_eq_lem_126 g) (card_mem_lem_44 g)
  obtain ⟨P, hPb, hP⟩ := mvpoly_poly_iff_lem_46 (m := IsWittSubspaceEqPred164 g n) (B := IsWittSubspaceEqPred164 g n)
    (by have := (polynomial_rings_le_lem_460 g n).1; simp; omega) (eqns matrix_linear_eq_lem_10524 hrange S P₁ e T)
    fun a => witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_lem_90 matrix_linear_eq_lem_10524 hrange S P₁ h_step_hyp_62694 e T he h_le_hyp_12414 a) (polynomial_rings_le_lem_460 g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have prop_fld_1538 : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, polynomial_rings_prop_of_mvpoly_poly_lem_356 matrix_linear_eq_lem_10524 hrange S P₁ e T ρ M prop_fld_1538]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.toCoreArithmeticNs2430 hM.1 (z ∘ injCardDef matrix_linear_eq_lem_10524 hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have zmodDef_48 : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, IsCoeffEqZeroPred6 1 Φ →
      Φ ((M.toCoreArithmeticNs2430.map ρ).polynomial_rings_eq_lem_74 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem (injCardDef_2 g)) b) (T l j) * p j =
        (small g : R) ^ e * value_2 p (Φ ((M.toCoreArithmeticNs2430.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [sum_eq_lem_1842 p _ (4 * g + 2) (coeff_eq_zero_lem_164 ρ M.toCoreArithmeticNs2430 hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.toCoreArithmeticNs2430 b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, h_step_hyp_43102, Φ, ⟨hiso, h_step_hyp_46538⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.toCoreArithmeticNs2430, hcs, by
      funext k
      simp [injCardDef, polynomial_rings_eq_of_inj_lem_22, SchemesCurvesNs12.wittSubspaceDef_20, CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have h_eq_hyp_3386 : D.val i 0 = 1 := (h_step_hyp_43102.2 i).1
      rw [zmodDef_48 Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := h_step_hyp_46538 i l
      simp only [SchemesCurvesNs12.map, Function.comp_apply] at h₁
      rw [h₁, sum_eq_lem_1842 _ _ (4 * g + 2) (coeff_eq_zero_lem_164 ρ M.toCoreArithmeticNs2430 hM.1.2.1 Φ hiso.1 l.2),
        sum_eq_lem_1842 _ _ (4 * g + 2) (coeff_eq_zero_lem_164 ρ M.toCoreArithmeticNs2430 hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [polynomial_rings_eq_of_inj_lem_12 matrix_linear_eq_lem_10524 hrange D i h_eq_hyp_3386 (Finset.mem_range.1 hj)]
    · rw [polynomial_rings_eq_of_inj_lem_12 matrix_linear_eq_lem_10524 hrange D i (h_step_hyp_43102.2 i).1 j.2]
      refine (h_step_hyp_43102.2 i).2.1 j ?_
      rw [show D.card_le_of_prime_lem_16 = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, h_le_hyp_13870⟩ := hiff.2 ⟨u, hu⟩
    have h_mem_hyp_2736 : D'.CoreArithmeticModelNs := hcs.1.2.1
    have h_step_hyp_30238 : D'.card_le_of_prime_lem_16 = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have mvpoly_poly_coeff_eq_lem_106 := ((val_fld_2018 L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have h_eq_hyp_4094 : (M.toCoreArithmeticNs2430.map ρ).CoreArithmeticModelNs := mvpoly_poly_coeff_eq_lem_106.1
    have hex := fun i => ((core_arithmetic_eq_lem_4442 R g _ h_eq_hyp_4094).2 _ (mvpoly_poly_coeff_eq_lem_106.2 i)).2.2.2.2.2 D' 1 Φ h_mem_hyp_2736 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨h_mem_hyp_2736, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ matrixLinearDef_1230 g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show SchemesCurvesNs12.wittSubspaceDef_20 _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [matrixLinearDef_1230, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← card_mem_lem_44] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : injCardDef matrix_linear_eq_lem_10524 hrange k = p := matrix_linear_eq_lem_10524 ((polynomial_rings_eq_of_inj_lem_22 matrix_linear_eq_lem_10524 _ _).trans hq.symm)
      have h₁ := congrFun h_le_hyp_13870 k
      simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, Function.comp_apply, hk] at h₁
      simpa [SchemesCurvesNs12.wittSubspaceDef_20] using h₁
    · rw [matrixLinearDef_1230, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 z i j = z p := by
        unfold mvpolyPolyInjDef_8
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (matrix_linear_eq_lem_10524 ((polynomial_rings_eq_of_inj_lem_22 matrix_linear_eq_lem_10524 _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg h_mem_hyp_2736).2 (M.toCoreArithmeticNs2430.map ρ) 1 Φ (mvpolyPolyInjDef_8 matrix_linear_eq_lem_10524 z i) h_eq_hyp_4094 hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [h_step_hyp_30238] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← zmodDef_48 Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
