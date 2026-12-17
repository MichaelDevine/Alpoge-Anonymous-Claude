import Mathlib
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLt2
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs
noncomputable section

section aux_sym_9307
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem mvpoly_submodule_iff_lem_2 [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (aux_sym_138 a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ aux_sym_7717 k a r) ∧ adjoin k (aux_sym_138 q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (q ∘ Sum.inl) = aux_sym_9734 O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ aux_sym_7717 k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  aux_sym_10583.aux_sym_5787.aux_sym_9307 a ha

theorem comap_iff_of_ring_hom_lem_20 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have aux_sym_8036 : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 aux_sym_8036
          | exact pos_iff_ne_zero.2 aux_sym_8036
          | exact lt_of_le_of_ne zero_le' (Ne.symm aux_sym_8036)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem ring_hom_comap_of_alg_hom_lem (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem comap_eq_of_ring_hom_lem_7 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = aux_sym_9734 (O.comap f) x ∧ O.valuation (f e) = aux_sym_9734 O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (comap_iff_of_ring_hom_lem_20 f O _ _).1 hle

theorem le_of_ring_hom_comap_lem {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ aux_sym_9734 (O.comap f) a ^ r) : O.valuation (f x) ≤ aux_sym_9734 O (f ∘ a) ^ r := by
  obtain ⟨e, he, aux_sym_7719⟩ := comap_eq_of_ring_hom_lem_7 f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← aux_sym_7719, ← map_pow O.valuation, ← map_pow f]
  exact (comap_iff_of_ring_hom_lem_20 f O _ _).1 hx

theorem eq_of_ring_hom_comap_lem_6 {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : aux_sym_9734 (O.comap f) q = aux_sym_9734 (O.comap f) a ^ r) :
    aux_sym_9734 O (f ∘ q) = aux_sym_9734 O (f ∘ a) ^ r := by
  obtain ⟨e, he, aux_sym_7719⟩ := comap_eq_of_ring_hom_lem_7 f O a
  obtain ⟨e2, aux_sym_5187, h_step_48250⟩ := comap_eq_of_ring_hom_lem_7 f O q
  rw [← he, ← aux_sym_5187, ← map_pow (O.comap f).valuation] at h
  rw [← aux_sym_7719, ← h_step_48250, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((comap_iff_of_ring_hom_lem_20 f O _ _).1 h.le) ((comap_iff_of_ring_hom_lem_20 f O _ _).1 h.ge)

theorem aux_eq_lem_13756 {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    aux_sym_9734 O (fun i => x i * c) = aux_sym_9734 O x * O.valuation c := by
  unfold aux_sym_9734
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem mem_of_submodule_alg_hom_lem_2 {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (φ ∘ a) = aux_sym_9734 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ aux_sym_7717 k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ aux_sym_7717 k a (r * d) := by
  intro O hO
  have h_step_27837 := ring_hom_comap_of_alg_hom_lem φ O hO
  have h_step_42409 : q i ∈ aux_sym_7717 k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ aux_sym_9734 O (φ ∘ a) ^ r :=
    le_of_ring_hom_comap_lem (φ : Ω →+* Ω) O a r (q i) (h_step_42409 _ h_step_27837)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (aux_sym_9734 O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = aux_sym_9734 O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem eq_of_submodule_alg_hom_lem {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (φ ∘ a) = aux_sym_9734 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ aux_sym_7717 k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    aux_sym_9734 O (fun i => φ (q i) * (g ^ r)⁻¹) = aux_sym_9734 O q ^ d := by
  have h_step_27837 := ring_hom_comap_of_alg_hom_lem φ O hO
  have hv' : aux_sym_9734 (O.comap (φ : Ω →+* Ω)) q = aux_sym_9734 (O.comap (φ : Ω →+* Ω)) a ^ r := eq_of_submodule_lem_40 hq _ h_step_27837
  have hφ : aux_sym_9734 O (φ ∘ q) = aux_sym_9734 O (φ ∘ a) ^ r := eq_of_ring_hom_comap_lem_6 (φ : Ω →+* Ω) O a q r hv'
  have aux_sym_6589 : aux_sym_9734 O q = aux_sym_9734 O a ^ r := eq_of_submodule_lem_40 hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : aux_sym_9734 O (fun i => φ (q i) * (g ^ r)⁻¹) = aux_sym_9734 O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    aux_eq_lem_13756 O (φ ∘ q) _
  rw [hmul, hφ, h O hO, aux_sym_6589, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem submodule_aeval_iff_of_alg_hom_lem [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (aux_sym_138 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (φ ∘ a) = aux_sym_9734 O a ^ d * O.valuation g) :
    ∃ (T : aux_sym_10109 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (aux_sym_138 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.aux_sym_387 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ aux_sym_9734 O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := mvpoly_submodule_iff_lem_2 (k := k) a ha
  have aux_sym_6589 : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O q = aux_sym_9734 O a ^ r := fun O hO => eq_of_submodule_lem_40 hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (mem_of_submodule_alg_hom_lem_2 φ hg h hq i)
  choose F h_step_55963 h_step_11503 using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ aux_sym_9734 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [aux_sym_6589 O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (fun i => aeval q (F i)) = aux_sym_9734 O q ^ d := by
    intro O hO
    simp only [h_step_11503]
    exact eq_of_submodule_alg_hom_lem φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [h_step_11503, mul_comm]
    have h_step_36838 : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, aeval_eq_of_mvpoly_lem_125 hP, h_step_36838, h0, map_zero, mul_zero]
  refine ⟨mvpolyAevalDef_81 q d hd hn F h_step_55963 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact aeval_iff_of_mvpoly_lem_11 q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [h_step_11503 i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end aux_sym_9307

section aux_sym_6342
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def auxDef_7782 (S : aux_sym_10109 k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem aeval_eq_lem_90 (S : aux_sym_10109 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.aux_sym_387^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.aux_sym_387 y)

theorem of_mvpoly_lem_303 {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem aux_eq_lem_10751 (S : aux_sym_10109 k) (b : ℕ) (P : S.R) : bind₁ (auxDef_7782 S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : auxDef_7782 S (b + 1) = fun i => bind₁ S.F (auxDef_7782 S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem aux_mem_lem_2407 (S : aux_sym_10109 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem aux_le_lem_2791 (S : aux_sym_10109 k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ aux_sym_407 k y) :
    S.I ≤ aux_sym_407 k (S.aux_sym_387 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ aux_sym_407 k y := hy (S.maps P hP)
  rw [aux_sym_407, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem aeval_eq_lem_30 (S : aux_sym_10109 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (auxDef_7782 S b i)) = S.aux_sym_387^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [aeval_eq_lem_90, aeval_X]

theorem aux_lem_11763 (S : aux_sym_10109 k) (b : ℕ) (i : S.ι) : (auxDef_7782 S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact of_mvpoly_lem_303 S.F S.aux_sym_2222 _ ih

theorem aux_mem_lem_1586 (S : aux_sym_10109 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (auxDef_7782 S b) P ∈ S.I := by
  rw [aux_eq_lem_10751]
  exact aux_mem_lem_2407 S b P hP

theorem aeval_eq_lem_150 (S : aux_sym_10109 k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ aux_sym_407 k y) :
    max 1 (aux_sym_9734 O fun i => aeval y (auxDef_7782 S b (.inl i))) = max 1 (aux_sym_9734 O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (auxDef_7782 S b (.inl i))) = fun i => (S.aux_sym_387^[b] y) (.inl i) := by
    funext i
    exact congrFun (aeval_eq_lem_30 S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.aux_sym_387 y) (aux_le_lem_2791 S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (aux_sym_9734 O fun i => S.aux_sym_387 y (.inl i)) = aux_sym_9734 O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def auxDef_6563 (S : aux_sym_10109 k) (b : ℕ) (hb : 0 < b) : aux_sym_10109 k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := auxDef_7782 S b
    maps := aux_mem_lem_1586 S b
    pole := aeval_eq_lem_150 S b
    aux_sym_2222 := aux_lem_11763 S b }

theorem aux_eq_lem_11525 (S : aux_sym_10109 k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (auxDef_6563 S b hb).aux_sym_387^[j] y = S.aux_sym_387^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (auxDef_6563 S b hb).aux_sym_387 z = S.aux_sym_387^[b] z := fun z => aeval_eq_lem_30 S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (auxDef_6563 S b hb).aux_sym_387^[j] ((auxDef_6563 S b hb).aux_sym_387 y) = _
    rw [ih ((auxDef_6563 S b hb).aux_sym_387 y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def auxDef_11164 (S : aux_sym_10109 k) (b : ℕ) (hb : 0 < b) (Q : Quot (auxDef_6563 S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← aux_eq_lem_11525 S b hb]
    exact Q.step Ω' y q h
  aux_sym_1139 := fun Ω' _ _ _ y q hy h => by
    rw [← aux_eq_lem_11525 S b hb] at h
    exact Q.aux_sym_1139 Ω' y q hy h
  fibre := Q.fibre

end aux_sym_6342

end
end aux_sym_10583
