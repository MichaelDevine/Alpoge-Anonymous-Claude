import Proofs.ArtinGalois.UniformBoundsSubmodule248

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1748
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
variable {k Ω K R L σ σ' τ κ I ι : Type} [Field k] [Field Ω] [Field K] [Field R] [Field L]

theorem val_iff_lem_74 (O : ValuationSubring K) {a b : K} (h : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h)]
theorem sum_iff_lem (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {a b : K}
    (h : O.valuation a ≤ O.valuation b) : O'.valuation (f a) ≤ O'.valuation (f b) := by
  subst e
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  exact (O'.valuation_le_iff _ _).2 ⟨⟨f c, c.2⟩, (map_mul f _ _).symm⟩
theorem val_le_lem_104 [Fintype ι] (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {b : ι → K} {β : K}
    (h : ht b O ≤ O.valuation β) : ht (f ∘ b) O' ≤ O'.valuation (f β) :=
  val_iff_lem_104 (by simpa using sum_iff_lem f e (a := 1) ((map_one _).trans_le ((artin_galois_le_lem_100 _ _).trans h))) fun i => sum_iff_lem f e ((val_le_lem_190 b O i).trans h)
theorem prod_mem_of_submodule_lem_12 [Algebra Ω R] [Algebra Ω K] {A : Type} [Fintype A] {n : ℕ} (j : Fin (n + 1) → R →ₐ[Ω] K) (a : A → Ω) (φ : A → Fin (n + 1) → R)
    (p β s : Ω) (d : R) (m c : ℕ) :
    ∑ J, ∏ i, j i (algebraMap Ω R (if i = 0 then a J * (p ^ m / (β ^ c * s ^ m)) else 1) * φ J i / d ^ m) =
      (∑ J, a J • ∏ i, j i (φ J i)) * algebraMap Ω K p ^ m / (algebraMap Ω K β ^ c * (algebraMap Ω K s * ∏ i, j i d) ^ m) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [map_div₀, map_mul, map_pow, AlgHom.commutes, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [← map_prod (algebraMap Ω K), Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Algebra.smul_def]
  simp only [map_div₀, map_mul, map_pow]
  ring
theorem matrix_linear_mem_lem_244 (O : ValuationSubring K) {μ s β p j₀ j₁ J : K} {m m₁ c n N : ℕ} (hβ : β ≠ 0) (hp : p ≠ 0) (h₀ : j₀ ≠ 0) (h₁ : j₁ ≠ 0) (matrix_eq_zero_lem_168 : J ≠ 0)
    (a : μ * p ^ m / (β ^ c * (j₀ * j₁ ^ (n + 1)) ^ m) ∈ O) (b : β * s / j₀ ^ m₁ ∈ O) (d : (j₀ * j₁) ^ (n + 1) / (J ^ (n + 1) * p) ∈ O)
    (i : 1 / β ∈ O) (l : c * m₁ + N ≤ n * m) : μ ^ m₁ * s ^ (n * m) * β ^ N / J ^ (m₁ * ((n + 1) * m)) ∈ O := by
  obtain ⟨r, h⟩ := Nat.exists_eq_add_of_le l
  have e : β ^ (n * m) = β ^ (c * m₁) * β ^ N * β ^ r := by rw [h, pow_add, pow_add]
  convert mul_mem (mul_mem (mul_mem (pow_mem a m₁) (pow_mem b (n * m))) (pow_mem d (m * m₁))) (pow_mem i r) using 1
  rw [div_pow (β * s), mul_pow β s, e]
  simp only [div_pow, mul_pow, ← pow_mul, one_pow]
  field_simp
  ring

variable [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {z z' : σ → K} {D D' : σ → Derivation k K K}
  {O : ValuationSubring K} {m : ℕ} {g : K} {γ : O.ValueGroup}
theorem matrix_linear_eq_lem_12098 (h : ArtinGaloisNs1316 z D) (e : σ' ≃ σ) : ArtinGaloisNs1316 (k := k) (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun _ _ => (h.dual _ _).trans (if_congr e.injective.eq_iff rfl rfl)⟩
theorem matrix_linear_eq_lem_12846 (e : σ' ≃ σ) (h : ArtinGaloisNs1958 (D ∘ e) O m g γ) : ArtinGaloisNs1958 D O m g γ := by
  obtain ⟨u, p, q⟩ := h
  refine ⟨u ∘ e.symm, fun i => p _, ?_⟩
  have : IsDerivExistsPred14 D (u ∘ e.symm) = IsDerivExistsPred14 (D ∘ e) u := by
    rw [IsDerivExistsPred14, IsDerivExistsPred14, ← Matrix.det_submatrix_equiv_self e]
    exact congrArg _ (Matrix.ext fun a b => by simp)
  rwa [this]
theorem matrix_linear_eq_lem_3154 (h : ∀ a, ArtinGaloisNs1958 D O 1 a 1) (p : 0 < m) (g : K) : ArtinGaloisNs1958 D O m g 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simpa using ((h 1).pow m).mul (h g)
theorem matrix_linear_ne_zero_of_val_lem_4 {β : K} (h : ArtinGaloisNs1958 D O m (g * β) 1) (p : 0 < γ) (l : γ ≤ O.valuation β) : ArtinGaloisNs1958 D O m g γ⁻¹ := by
  have matrix_linear_eq_lem_4104 : β ≠ 0 := O.valuation.pos_iff.1 (p.trans_le l)
  have := h.smul (g' := β⁻¹) (γ' := γ⁻¹) (by rw [mul_one, map_inv₀]; exact inv_anti₀ p l)
  rwa [mul_comm g, inv_mul_cancel_left₀ matrix_linear_eq_lem_4104] at this
theorem matrix_linear_exists_lem_586 {u : σ → K} (p : ∀ i, u i ∈ O) (n : IsDerivExistsPred14 D u ≠ 0) (h : g / IsDerivExistsPred14 D u ^ m ∈ O) : ArtinGaloisNs1958 D O m g 1 :=
  ⟨u, p, by rw [one_mul, ← map_pow]; exact (val_iff_lem_74 O (pow_ne_zero _ n)).1 h⟩
variable [CharZero k]
theorem matrix_linear_exists_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (f : ArtinGaloisNs k K) (h : IsTranscendenceBasis k z) : ∃ D, ArtinGaloisNs1316 (k := k) z D := (matrixLinearDef_1116 k K f σ z h).1.exists
theorem matrix_linear_ne_zero_lem_760 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (a : ArtinGaloisNs1316 z' D) (b : ArtinGaloisNs1316 z D') : IsDerivExistsPred14 D z ≠ 0 ∧ ∀ u, IsDerivExistsPred14 D u = IsDerivExistsPred14 D z * IsDerivExistsPred14 D' u :=
  have h := (matrixLinearDef_1116 k K a.fg σ z b.tb).2 z' D a
  ⟨h.1, h.2 D' b⟩
theorem matrix_linear_ne_zero_lem_412 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (a : ArtinGaloisNs1316 z D) {u : σ → K} {i : σ} (hd : IsMvpolyPolyValNeZeroPred k O u i) (nu : ¬MatrixLinearNs1134 O (u i)) (n : ℕ) :
    ∃ u' : σ → K, (∀ j, u' j ∈ O) ∧ IsDerivExistsPred14 D u' ≠ 0 ∧ IsDerivExistsPred14 D u ^ (n + 1 + 1) / (IsDerivExistsPred14 D u' ^ (n + 1 + 1) * u i) ∈ O := by
  obtain ⟨-, mem, ⟨π, hπ⟩, matrix_eq_lem_724, -⟩ := val_abs_ne_zero_lem_4 k K a.fg σ O u i hd
  obtain ⟨-, mem', -, -, le, -⟩ := val_abs_ne_zero_lem_4 k K a.fg σ O _ i (matrix_eq_lem_724 π hπ)
  obtain ⟨D₂, f₂⟩ := matrix_linear_exists_lem matrixLinearDef_1116 a.fg (matrix_eq_lem_724 π hπ).1
  obtain ⟨ne, mul⟩ := matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 a f₂
  have u0 : u i ≠ 0 := hd.1.1.ne_zero i
  have p0 := hπ.1
  have h1 : IsDerivExistsPred14 D₂ u * π / u i ∈ O := (val_iff_lem_74 O u0).2 (by
    have := (le D₂ f₂ u).1
    rw [Function.update_self, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at this
    exact this.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (mem j))))
  have h2 : u i / π / π ∈ O := (val_iff_lem_74 O p0).2 (hπ.2.2 _ (by
    rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 p0)]
    exact not_le.1 fun l => nu ⟨u0, hd.2.1, fun a h => (hπ.2.2 a h).trans l⟩))
  refine ⟨_, mem', ne, ?_⟩
  convert mul_mem (mul_mem (pow_mem h1 (n + 1 + 1)) (pow_mem h2 (n + 1))) (pow_mem ((O.valuation_le_one_iff _).1 hπ.2.1.le) n) using 1
  rw [mul u]
  simp only [div_pow, mul_pow]
  field_simp
  ring
theorem tensorPower [Algebra k L] [Fintype I] [DecidableEq I] (a : ArtinGaloisNs1316 z D) (j : I → K →ₐ[k] L) {E : I × σ → Derivation k L L}
    (b : ArtinGaloisNs1316 (fun p : I × σ => j p.1 (z p.2)) E) (w : σ → K) : IsDerivExistsPred14 E (fun p => j p.1 (w p.2)) = ∏ i, j i (IsDerivExistsPred14 D w) := by
  have := a.sum_exists_lem_6
  simp only [IsDerivExistsPred14, AlgHom.map_det]
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm σ I)]
  refine congrArg _ (Matrix.ext ?_)
  rintro ⟨p, i⟩ ⟨q, i'⟩
  have e : ∀ c, E (i, p) (j i' (z c)) = if (i, p) = (i', c) then 1 else 0 := fun c => b.dual (i, p) (i', c)
  refine (log_card_sum_le_lem a.dual (j i') (E (i, p)) (w q)).trans ?_
  rw [Matrix.blockDiagonal_apply]
  by_cases h : i = i'
  · subst h
    simp [e]
  · simp [e, h]
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω}
  {E : σ → Derivation Ω K K} {E' : τ ⊕ σ → Derivation k K K}
theorem matrix_linear_iff_lem_120 (rel : UniformBounds.MvpolyPolyStruct108) (a : ArtinGaloisNs1316 z E) (b : ArtinGaloisNs1316 (Sum.elim (algebraMap Ω K ∘ t) z) E') :
    (∀ i a, E' (.inr i) a = E i a) ∧ ∀ O, MatrixLinearRingNs4 Ω O → ∀ m g γ, ArtinGaloisNs1958 E' O m g γ ↔ ArtinGaloisNs1958 E O m g γ :=
  rel k Ω K _ σ _ E' E Function.Embedding.inr b a (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])
theorem core_arithmetic_eq_lem_17920 (rel : UniformBounds.MvpolyPolyStruct108) (f : ArtinGaloisNs1316 t D₀) (a : ArtinGaloisNs1316 z E) (b : ArtinGaloisNs1316 (Sum.elim (algebraMap Ω K ∘ t) z) E') (u : τ → Ω) (w : σ → K) :
    IsDerivExistsPred14 E' (Sum.elim (algebraMap Ω K ∘ u) w) = algebraMap Ω K (IsDerivExistsPred14 D₀ u) * IsDerivExistsPred14 E w := by
  rw [IsDerivExistsPred14, IsDerivExistsPred14, IsDerivExistsPred14, RingHom.map_det, ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun a b => E' (.inl a) (w b))]
  refine congrArg _ (Matrix.ext ?_)
  rintro (i | i) (j | j)
  exacts [(f.ArtinGaloisStruct12 b _).1 i, rfl, (f.ArtinGaloisStruct12 b _).2 i, (matrix_linear_iff_lem_120 rel a b).1 i _]
end UniformBounds.MatrixLinearNs1748
