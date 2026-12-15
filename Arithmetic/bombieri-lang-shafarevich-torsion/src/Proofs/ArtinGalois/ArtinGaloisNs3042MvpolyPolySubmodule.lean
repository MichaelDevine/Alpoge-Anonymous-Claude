import Mathlib
import Proofs.PolynomialRings.ArtinGaloisNs3042BaseAbsNeZero
import Proofs.ArtinGalois.ArtinGaloisNs1668ArtinGaloisMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section

section matrix_linear_prop_lem_2132
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem mvpoly_poly_submodule_iff_lem [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (linear_recurrence_le_lem a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ MatrixLinearNs1976 k a r) ∧ adjoin k (linear_recurrence_le_lem q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ MatrixLinearNs1976 k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  ArtinGaloisNs3042.ArtinGaloisNs1668.matrix_linear_prop_lem_2132 a ha

theorem val_iff_lem_286 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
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
      have coeff_ne_zero_of_val_lem : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 coeff_ne_zero_of_val_lem
          | exact pos_iff_ne_zero.2 coeff_ne_zero_of_val_lem
          | exact lt_of_le_of_ne zero_le' (Ne.symm coeff_ne_zero_of_val_lem)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem artin_galois_prop_lem_776 (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem val_eq_lem_414 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = valDef_34 (O.comap f) x ∧ O.valuation (f e) = valDef_34 O (f ∘ x) := by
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
      exact (val_iff_lem_286 f O _ _).1 hle

theorem val_le_lem_12 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ valDef_34 (O.comap f) a ^ r) : O.valuation (f x) ≤ valDef_34 O (f ∘ a) ^ r := by
  obtain ⟨e, he, matrix_linear_eq_zero_lem_1192⟩ := val_eq_lem_414 f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← matrix_linear_eq_zero_lem_1192, ← map_pow O.valuation, ← map_pow f]
  exact (val_iff_lem_286 f O _ _).1 hx

theorem artin_galois_eq_lem_6344 {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : valDef_34 (O.comap f) q = valDef_34 (O.comap f) a ^ r) :
    valDef_34 O (f ∘ q) = valDef_34 O (f ∘ a) ^ r := by
  obtain ⟨e, he, matrix_linear_eq_zero_lem_1192⟩ := val_eq_lem_414 f O a
  obtain ⟨e2, matrix_linear_eq_lem_6442, h_step_hyp_54484⟩ := val_eq_lem_414 f O q
  rw [← he, ← matrix_linear_eq_lem_6442, ← map_pow (O.comap f).valuation] at h
  rw [← matrix_linear_eq_zero_lem_1192, ← h_step_hyp_54484, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((val_iff_lem_286 f O _ _).1 h.le) ((val_iff_lem_286 f O _ _).1 h.ge)

theorem val_eq_lem_378 {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    valDef_34 O (fun i => x i * c) = valDef_34 O x * O.valuation c := by
  unfold valDef_34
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

theorem artin_galois_mem_of_submodule_val_lem {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (φ ∘ a) = valDef_34 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ MatrixLinearNs1976 k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ MatrixLinearNs1976 k a (r * d) := by
  intro O hO
  have h_eq_hyp_4800 := artin_galois_prop_lem_776 φ O hO
  have h_ideal_mem_hyp_54 : q i ∈ MatrixLinearNs1976 k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ valDef_34 O (φ ∘ a) ^ r :=
    val_le_lem_12 (φ : Ω →+* Ω) O a r (q i) (h_ideal_mem_hyp_54 _ h_eq_hyp_4800)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (valDef_34 O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = valDef_34 O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem artin_galois_eq_of_submodule_val_lem {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (φ ∘ a) = valDef_34 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ MatrixLinearNs1976 k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    valDef_34 O (fun i => φ (q i) * (g ^ r)⁻¹) = valDef_34 O q ^ d := by
  have h_eq_hyp_4800 := artin_galois_prop_lem_776 φ O hO
  have hv' : valDef_34 (O.comap (φ : Ω →+* Ω)) q = valDef_34 (O.comap (φ : Ω →+* Ω)) a ^ r := artin_galois_eq_of_submodule_lem_14 hq _ h_eq_hyp_4800
  have hφ : valDef_34 O (φ ∘ q) = valDef_34 O (φ ∘ a) ^ r := artin_galois_eq_lem_6344 (φ : Ω →+* Ω) O a q r hv'
  have core_arithmetic_eq_lem_15176 : valDef_34 O q = valDef_34 O a ^ r := artin_galois_eq_of_submodule_lem_14 hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : valDef_34 O (fun i => φ (q i) * (g ^ r)⁻¹) = valDef_34 O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    val_eq_lem_378 O (φ ∘ q) _
  rw [hmul, hφ, h O hO, core_arithmetic_eq_lem_15176, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem submodule_mem_of_val_lem [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (linear_recurrence_le_lem a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (φ ∘ a) = valDef_34 O a ^ d * O.valuation g) :
    ∃ (T : WittSubspaceNs1120 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (linear_recurrence_le_lem q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.matrix_linear_exists_lem_20 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valDef_34 O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := mvpoly_poly_submodule_iff_lem (k := k) a ha
  have core_arithmetic_eq_lem_15176 : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O q = valDef_34 O a ^ r := fun O hO => artin_galois_eq_of_submodule_lem_14 hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (artin_galois_mem_of_submodule_val_lem φ hg h hq i)
  choose F h_diff_hyp_104 h_mem_hyp_926 using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valDef_34 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [core_arithmetic_eq_lem_15176 O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (fun i => aeval q (F i)) = valDef_34 O q ^ d := by
    intro O hO
    simp only [h_mem_hyp_926]
    exact artin_galois_eq_of_submodule_val_lem φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [h_mem_hyp_926, mul_comm]
    have h_step_hyp_41756 : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, artin_galois_eq_of_mvpoly_poly_lem_222 hP, h_step_hyp_41756, h0, map_zero, mul_zero]
  refine ⟨mvpolyPolyDef_1086 q d hd hn F h_diff_hyp_104 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact artin_galois_iff_of_mvpoly_poly_lem_28 q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [h_mem_hyp_926 i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end matrix_linear_prop_lem_2132

section bij_dvd_lem
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def artinGaloisDef_922 (S : WittSubspaceNs1120 k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem artin_galois_eq_lem_5760 (S : WittSubspaceNs1120 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.matrix_linear_exists_lem_20^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.matrix_linear_exists_lem_20 y)

theorem artin_galois_prop_of_mvpoly_poly_lem_306 {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem abs_eq_lem_994 (S : WittSubspaceNs1120 k) (b : ℕ) (P : S.R) : bind₁ (artinGaloisDef_922 S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : artinGaloisDef_922 S (b + 1) = fun i => bind₁ S.F (artinGaloisDef_922 S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem abs_le_lem_2152 (S : WittSubspaceNs1120 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem artin_galois_le_lem_930 (S : WittSubspaceNs1120 k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ polyIdealPrimeDef k y) :
    S.I ≤ polyIdealPrimeDef k (S.matrix_linear_exists_lem_20 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ polyIdealPrimeDef k y := hy (S.maps P hP)
  rw [polyIdealPrimeDef, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem artin_galois_eq_lem_2226 (S : WittSubspaceNs1120 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (artinGaloisDef_922 S b i)) = S.matrix_linear_exists_lem_20^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [artin_galois_eq_lem_5760, aeval_X]

theorem abs_mem_lem_160 (S : WittSubspaceNs1120 k) (b : ℕ) (i : S.ι) : (artinGaloisDef_922 S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact artin_galois_prop_of_mvpoly_poly_lem_306 S.F S.artin_galois_eq_lem_1890 _ ih

theorem artin_galois_le_lem_2148 (S : WittSubspaceNs1120 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (artinGaloisDef_922 S b) P ∈ S.I := by
  rw [abs_eq_lem_994]
  exact abs_le_lem_2152 S b P hP

theorem artin_galois_eq_lem_9880 (S : WittSubspaceNs1120 k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ polyIdealPrimeDef k y) :
    max 1 (valDef_34 O fun i => aeval y (artinGaloisDef_922 S b (.inl i))) = max 1 (valDef_34 O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (artinGaloisDef_922 S b (.inl i))) = fun i => (S.matrix_linear_exists_lem_20^[b] y) (.inl i) := by
    funext i
    exact congrFun (artin_galois_eq_lem_2226 S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.matrix_linear_exists_lem_20 y) (artin_galois_le_lem_930 S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (valDef_34 O fun i => S.matrix_linear_exists_lem_20 y (.inl i)) = valDef_34 O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def artinGaloisDef_762 (S : WittSubspaceNs1120 k) (b : ℕ) (hb : 0 < b) : WittSubspaceNs1120 k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := artinGaloisDef_922 S b
    maps := artin_galois_le_lem_2148 S b
    pole := artin_galois_eq_lem_9880 S b
    artin_galois_eq_lem_1890 := abs_mem_lem_160 S b }

theorem artin_galois_eq_lem_7230 (S : WittSubspaceNs1120 k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (artinGaloisDef_762 S b hb).matrix_linear_exists_lem_20^[j] y = S.matrix_linear_exists_lem_20^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (artinGaloisDef_762 S b hb).matrix_linear_exists_lem_20 z = S.matrix_linear_exists_lem_20^[b] z := fun z => artin_galois_eq_lem_2226 S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (artinGaloisDef_762 S b hb).matrix_linear_exists_lem_20^[j] ((artinGaloisDef_762 S b hb).matrix_linear_exists_lem_20 y) = _
    rw [ih ((artinGaloisDef_762 S b hb).matrix_linear_exists_lem_20 y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def artinGaloisDef_1270 (S : WittSubspaceNs1120 k) (b : ℕ) (hb : 0 < b) (Q : Quot (artinGaloisDef_762 S b hb)) : Quot S where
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
    rw [← artin_galois_eq_lem_7230 S b hb]
    exact Q.step Ω' y q h
  combinatorics_graph_eq_lem_462 := fun Ω' _ _ _ y q hy h => by
    rw [← artin_galois_eq_lem_7230 S b hb] at h
    exact Q.combinatorics_graph_eq_lem_462 Ω' y q hy h
  fibre := Q.fibre

end bij_dvd_lem

end
end ArtinGaloisNs3042
