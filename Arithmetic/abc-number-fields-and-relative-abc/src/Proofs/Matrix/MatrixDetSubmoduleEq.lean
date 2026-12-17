module

public import Proofs.Measure.MeasureMatrixFilter6

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6649
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section AuxStruct247
variable {R : Type} [CommRing R]

theorem aux_sym_9294 {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    aux_sym_47 W t x k = ∑ i, t k i • x i := rfl

theorem aux_sym_10662 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := by
  funext m
  simp only [aux_sym_9294, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem aux_sym_324 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    aux_sym_47 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [aux_sym_9294, Matrix.one_apply]

variable {M : AuxStruct26.{u} R}

theorem aux_sym_206 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, aux_sym_47 M.W t x = y := Submodule.mem_map

theorem iff_of_matrix_lem {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.aux_sym_254 t).1 ↔ aux_sym_47 M.W t x ∈ S.1 := Submodule.mem_comap

theorem aux_iff_lem_49 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem aux_sym_334 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem aux_iff_lem_1132 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.aux_sym_6126 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem aux_eq_lem_195 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine aux_eq_lem_3783 fun z => ?_
  simp only [aux_sym_206, aux_sym_10662]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem aux_lem_78 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine aux_eq_lem_3783 fun z => ?_
  simp only [aux_sym_206, aux_sym_324]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem eq_of_matrix_lem_604 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := by
  refine aux_eq_lem_3783 fun x => ?_
  rw [aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334, aux_sym_334]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← aux_sym_324 (R := R) x, ← h, aux_sym_10662, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem aux_eq_lem_14459 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  aux_eq_lem_3783 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => aux_sym_334.2 rfl, fun _ => S.1.zero_mem⟩

theorem le_of_matrix_lem_135 (N : AuxStruct318.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toAuxStruct26.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.aux_le_lem_1306 s (X.map t) (Y.map t)
  rwa [aux_eq_lem_195, aux_eq_lem_195, h, aux_lem_78, aux_lem_78] at this

theorem aux_le_lem_9167 {N : aux_sym_3844.{u} R} (S : N.Sub ι) : 0 ≤ aux_sym_3844.aux_sym_6360 S := ENNReal.toReal_nonneg

theorem le_of_matrix_lem_64 {N : aux_sym_3844.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : aux_sym_3844.aux_sym_6360 (M := N) (S.map t) ≤ aux_sym_3844.aux_sym_6360 S := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 t S]
  exact le_add_of_nonneg_right (aux_le_lem_9167 _)

theorem eq_of_matrix_lem_321 {N : aux_sym_3844.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : aux_sym_3844.aux_sym_6360 (M := N) (S.map t) = aux_sym_3844.aux_sym_6360 S := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 t S, eq_of_matrix_lem_604 h, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

end AuxStruct247

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_eq_lem_40 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * aux_sym_9362 ℚ g = 1 := by
  have aux_sym_6395 : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_6589, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact aux_sym_6589 (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (aux_sym_9362 ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast aux_sym_6395
  refine ⟨(aux_sym_9362 ℚ (g.transpose * g))⁻¹ * aux_sym_9362 ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← aux_sym_1172, Matrix.nonsing_inv_mul _ hunit]

variable {A : aux_sym_279}
open aux_sym_279

theorem eq_of_matrix_lem_770 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 s (aux_sym_4418 t S) = aux_sym_4418 (s * t) S := by
  rw [aux_sym_4418, aux_sym_4418, aux_sym_4418, aux_eq_lem_195, aux_sym_1172]

theorem eq_of_matrix_lem_586 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 g S) = aux_sym_3844.aux_sym_6360 S := by
  classical
  obtain ⟨s, hs⟩ := aux_eq_lem_40 hg
  exact eq_of_matrix_lem_321 hs S

theorem eq_zero_of_matrix_lem_7 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.auxDef_10820 t S = 0 := by
  simp [auxDef_10820, eq_zero_of_matrix_lem_19 _ h]

theorem log_ennreal_le_of_nnreal_lem {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem le_of_matrix_lem_170 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (s * t) S ≤ A.auxDef_10820 s (aux_sym_4418 t S) + A.auxDef_10820 t S := by
  rw [auxDef_10820, auxDef_10820, auxDef_10820, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (le_of_matrix_lem_185 ℓ s t S) _

theorem eq_zero_of_matrix_lem_50 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = aux_sym_2775 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.AuxNs2679 κ (aux_sym_4418 t S) a c X y) :
    A.auxDef_10820 t S = 0 ∧ A.AuxNs2679 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : aux_sym_2775 ℤ e * t = 1 := by
    ext i j
    simp [ht, aux_sym_2775, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : aux_sym_2775 ℚ e = aux_sym_9362 ℚ (aux_sym_2775 ℤ e) := by
    ext i j
    simp [aux_sym_2775]
  have hS : aux_decl_290 e (aux_sym_4418 t S) = S := by
    rw [aux_decl_290, hcast, ← aux_sym_4418, eq_of_matrix_lem_770, hinv, aux_sym_4418, matrix_eq_lem_242, aux_lem_78]
  refine ⟨eq_zero_of_matrix_lem_7 hinv S, ?_⟩
  have := h.aux_decl_290 e
  rwa [hS] at this

end AuxNs6649
end aux_sym_4249
