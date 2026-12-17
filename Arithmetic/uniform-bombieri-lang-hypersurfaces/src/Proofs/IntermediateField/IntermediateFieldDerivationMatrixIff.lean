import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs4367
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
variable {k Ω K R L σ σ' τ κ I ι : Type} [Field k] [Field Ω] [Field K] [Field R] [Field L]

theorem aux_iff_lem_249 (O : ValuationSubring K) {a b : K} (h : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h)]
theorem aux_decl_411 (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {a b : K}
    (h : O.valuation a ≤ O.valuation b) : O'.valuation (f a) ≤ O'.valuation (f b) := by
  subst e
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  exact (O'.valuation_le_iff _ _).2 ⟨⟨f c, c.2⟩, (map_mul f _ _).symm⟩
theorem le_of_ring_hom_comap_lem_2 [Fintype ι] (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {b : ι → K} {β : K}
    (h : ht b O ≤ O.valuation β) : ht (f ∘ b) O' ≤ O'.valuation (f β) :=
  aux_sym_2116 (by simpa using aux_decl_411 f e (a := 1) ((map_one _).trans_le ((aux_le_lem_338 _ _).trans h))) fun i => aux_decl_411 f e ((aux_le_lem_7029 b O i).trans h)
theorem aux_sym_9828 [Algebra Ω R] [Algebra Ω K] {A : Type} [Fintype A] {n : ℕ} (j : Fin (n + 1) → R →ₐ[Ω] K) (a : A → Ω) (φ : A → Fin (n + 1) → R)
    (p β s : Ω) (d : R) (m c : ℕ) :
    ∑ J, ∏ i, j i (algebraMap Ω R (if i = 0 then a J * (p ^ m / (β ^ c * s ^ m)) else 1) * φ J i / d ^ m) =
      (∑ J, a J • ∏ i, j i (φ J i)) * algebraMap Ω K p ^ m / (algebraMap Ω K β ^ c * (algebraMap Ω K s * ∏ i, j i d) ^ m) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [map_div₀, map_mul, map_pow, AlgHom.commutes, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [← map_prod (algebraMap Ω K), Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Algebra.smul_def]
  simp only [map_div₀, map_mul, map_pow]
  ring
theorem aux_sym_1193 (O : ValuationSubring K) {μ s β p j₀ j₁ J : K} {m m₁ c n N : ℕ} (hβ : β ≠ 0) (hp : p ≠ 0) (h₀ : j₀ ≠ 0) (h₁ : j₁ ≠ 0) (aux_sym_5952 : J ≠ 0)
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
theorem aux_lem_28687 (h : AuxStruct153 z D) (e : σ' ≃ σ) : AuxStruct153 (k := k) (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun _ _ => (h.dual _ _).trans (if_congr e.injective.eq_iff rfl rfl)⟩
theorem aux_lem_30460 (e : σ' ≃ σ) (h : aux_sym_6738 (D ∘ e) O m g γ) : aux_sym_6738 D O m g γ := by
  obtain ⟨u, p, q⟩ := h
  refine ⟨u ∘ e.symm, fun i => p _, ?_⟩
  have : aux_sym_7980 D (u ∘ e.symm) = aux_sym_7980 (D ∘ e) u := by
    rw [aux_sym_7980, aux_sym_7980, ← Matrix.det_submatrix_equiv_self e]
    exact congrArg _ (Matrix.ext fun a b => by simp)
  rwa [this]
theorem aux_lem_7581 (h : ∀ a, aux_sym_6738 D O 1 a 1) (p : 0 < m) (g : K) : aux_sym_6738 D O m g 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simpa using ((h 1).pow m).mul (h g)
theorem aux_lem_24227 {β : K} (h : aux_sym_6738 D O m (g * β) 1) (p : 0 < γ) (l : γ ≤ O.valuation β) : aux_sym_6738 D O m g γ⁻¹ := by
  have aux_sym_3389 : β ≠ 0 := O.valuation.pos_iff.1 (p.trans_le l)
  have := h.smul (g' := β⁻¹) (γ' := γ⁻¹) (by rw [mul_one, map_inv₀]; exact inv_anti₀ p l)
  rwa [mul_comm g, inv_mul_cancel_left₀ aux_sym_3389] at this
theorem aux_sym_4421 {u : σ → K} (p : ∀ i, u i ∈ O) (n : aux_sym_7980 D u ≠ 0) (h : g / aux_sym_7980 D u ^ m ∈ O) : aux_sym_6738 D O m g 1 :=
  ⟨u, p, by rw [one_mul, ← map_pow]; exact (aux_iff_lem_249 O (pow_ne_zero _ n)).1 h⟩
variable [CharZero k]
theorem aux_sym_53 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (f : AuxNs15 k K) (h : IsTranscendenceBasis k z) : ∃ D, AuxStruct153 (k := k) z D := (aux_sym_7649 k K f σ z h).1.exists
theorem aux_sym_9735 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (a : AuxStruct153 z' D) (b : AuxStruct153 z D') : aux_sym_7980 D z ≠ 0 ∧ ∀ u, aux_sym_7980 D u = aux_sym_7980 D z * aux_sym_7980 D' u :=
  have h := (aux_sym_7649 k K a.fg σ z b.tb).2 z' D a
  ⟨h.1, h.2 D' b⟩
theorem aux_sym_5212 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (a : AuxStruct153 z D) {u : σ → K} {i : σ} (hd : aux_sym_2744 k O u i) (nu : ¬AuxNs2909 O (u i)) (n : ℕ) :
    ∃ u' : σ → K, (∀ j, u' j ∈ O) ∧ aux_sym_7980 D u' ≠ 0 ∧ aux_sym_7980 D u ^ (n + 1 + 1) / (aux_sym_7980 D u' ^ (n + 1 + 1) * u i) ∈ O := by
  obtain ⟨-, mem, ⟨π, hπ⟩, aux_sym_2698, -⟩ := aux_sym_1466 k K a.fg σ O u i hd
  obtain ⟨-, mem', -, -, le, -⟩ := aux_sym_1466 k K a.fg σ O _ i (aux_sym_2698 π hπ)
  obtain ⟨D₂, f₂⟩ := aux_sym_53 aux_sym_7649 a.fg (aux_sym_2698 π hπ).1
  obtain ⟨ne, mul⟩ := aux_sym_9735 aux_sym_7649 a f₂
  have u0 : u i ≠ 0 := hd.1.1.ne_zero i
  have p0 := hπ.1
  have h1 : aux_sym_7980 D₂ u * π / u i ∈ O := (aux_iff_lem_249 O u0).2 (by
    have := (le D₂ f₂ u).1
    rw [Function.update_self, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at this
    exact this.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (mem j))))
  have h2 : u i / π / π ∈ O := (aux_iff_lem_249 O p0).2 (hπ.2.2 _ (by
    rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 p0)]
    exact not_le.1 fun l => nu ⟨u0, hd.2.1, fun a h => (hπ.2.2 a h).trans l⟩))
  refine ⟨_, mem', ne, ?_⟩
  convert mul_mem (mul_mem (pow_mem h1 (n + 1 + 1)) (pow_mem h2 (n + 1))) (pow_mem ((O.valuation_le_one_iff _).1 hπ.2.1.le) n) using 1
  rw [mul u]
  simp only [div_pow, mul_pow]
  field_simp
  ring
theorem aux_sym_9569 [Algebra k L] [Fintype I] [DecidableEq I] (a : AuxStruct153 z D) (j : I → K →ₐ[k] L) {E : I × σ → Derivation k L L}
    (b : AuxStruct153 (fun p : I × σ => j p.1 (z p.2)) E) (w : σ → K) : aux_sym_7980 E (fun p => j p.1 (w p.2)) = ∏ i, j i (aux_sym_7980 D w) := by
  have := a.aux_decl_321
  simp only [aux_sym_7980, AlgHom.map_det]
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm σ I)]
  refine congrArg _ (Matrix.ext ?_)
  rintro ⟨p, i⟩ ⟨q, i'⟩
  have e : ∀ c, E (i, p) (j i' (z c)) = if (i, p) = (i', c) then 1 else 0 := fun c => b.dual (i, p) (i', c)
  refine (aux_decl_49 a.dual (j i') (E (i, p)) (w q)).trans ?_
  rw [Matrix.blockDiagonal_apply]
  by_cases h : i = i'
  · subst h
    simp [e]
  · simp [e, h]
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω}
  {E : σ → Derivation Ω K K} {E' : τ ⊕ σ → Derivation k K K}
theorem aux_sym_1168 (rel : aux_sym_9017.auxDef_3761) (a : AuxStruct153 z E) (b : AuxStruct153 (Sum.elim (algebraMap Ω K ∘ t) z) E') :
    (∀ i a, E' (.inr i) a = E i a) ∧ ∀ O, aux_sym_10287 Ω O → ∀ m g γ, aux_sym_6738 E' O m g γ ↔ aux_sym_6738 E O m g γ :=
  rel k Ω K _ σ _ E' E Function.Embedding.inr b a (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])
theorem aux_sym_7739 (rel : aux_sym_9017.auxDef_3761) (f : AuxStruct153 t D₀) (a : AuxStruct153 z E) (b : AuxStruct153 (Sum.elim (algebraMap Ω K ∘ t) z) E') (u : τ → Ω) (w : σ → K) :
    aux_sym_7980 E' (Sum.elim (algebraMap Ω K ∘ u) w) = algebraMap Ω K (aux_sym_7980 D₀ u) * aux_sym_7980 E w := by
  rw [aux_sym_7980, aux_sym_7980, aux_sym_7980, RingHom.map_det, ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun a b => E' (.inl a) (w b))]
  refine congrArg _ (Matrix.ext ?_)
  rintro (i | i) (j | j)
  exacts [(f.aux_sym_363 b _).1 i, rfl, (f.aux_sym_363 b _).2 i, (aux_sym_1168 rel a b).1 i _]
end aux_sym_9017.AuxNs4367
