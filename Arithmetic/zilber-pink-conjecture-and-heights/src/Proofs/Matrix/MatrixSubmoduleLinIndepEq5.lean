module
public import Proofs.Measure.MeasureMatrixFilter17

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
    (x : ι → W) : aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := aux_sym_4249.aux_sym_10662 s t x

theorem aux_sym_324 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    aux_sym_47 W (1 : Matrix ι ι R) x = x := aux_sym_4249.aux_sym_324 x

variable {M : AuxStruct26.{u} R}

theorem aux_sym_206 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, aux_sym_47 M.W t x = y := Iff.rfl

theorem iff_of_matrix_lem {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.aux_sym_254 t).1 ↔ aux_sym_47 M.W t x ∈ S.1 := Iff.rfl

theorem aux_iff_lem_49 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem aux_sym_334 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem aux_iff_lem_1132 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.aux_sym_6126 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := AuxStruct26.Sub.ext h

theorem aux_eq_lem_195 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := AuxStruct26.Sub.aux_eq_lem_195 s t S

theorem aux_lem_78 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := AuxStruct26.Sub.aux_lem_78 S

theorem eq_of_matrix_lem_604 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : aux_sym_47 M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = aux_sym_47 M.W (s * t) x := by rw [h, aux_sym_4249.aux_sym_324]
    _ = 0 := by rw [aux_sym_4249.aux_sym_10662, h0, map_zero]

theorem aux_eq_lem_14459 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  AuxStruct26.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem le_of_matrix_lem_135 (N : AuxStruct318.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toAuxStruct26.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.toAuxStruct26.Sub κ).aux_sym_254 t = ⊥ := by
    simpa using eq_of_matrix_lem_604 (M := N.toAuxStruct26) h (⊤ : N.toAuxStruct26.Sub ι)
  have hY : (Y.map t).aux_sym_254 t = Y := by rw [AuxStruct26.Sub.aux_eq_lem_126, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at h2
  rw [← h2, h1, hY]

theorem aux_le_lem_9167 {N : aux_sym_3844.{u} R} (S : N.Sub ι) : 0 ≤ aux_sym_3844.aux_sym_6360 S := ENNReal.toReal_nonneg

theorem le_of_matrix_lem_64 {N : aux_sym_3844.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : aux_sym_3844.aux_sym_6360 (M := N) (S.map t) ≤ aux_sym_3844.aux_sym_6360 S := aux_sym_3844.le_of_matrix_lem_64 t S

theorem eq_of_matrix_lem_321 {N : aux_sym_3844.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : aux_sym_3844.aux_sym_6360 (M := N) (S.map t) = aux_sym_3844.aux_sym_6360 S := by
  have e := aux_sym_3844.eq_of_matrix_lem_354 t S
  rw [eq_of_matrix_lem_604 (M := N.toAuxStruct26) h S, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at e
  exact e.symm

end AuxStruct247

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrix_eq_lem_242 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_eq_lem_40 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * aux_sym_9362 ℚ g = 1 := by
  classical
  have aux_sym_5944 : LinearIndependent ℤ (aux_sym_9362 ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, aux_sym_9362, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (aux_sym_9362 ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 aux_sym_5944)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (aux_sym_9362 ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (aux_sym_9362 ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : aux_sym_279}
open aux_sym_279

theorem eq_of_matrix_lem_770 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 s (aux_sym_4418 t S) = aux_sym_4418 (s * t) S := by
  simp only [aux_sym_279.aux_sym_4418, AuxStruct26.Sub.aux_eq_lem_195, aux_sym_1172]

theorem eq_of_matrix_lem_586 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 g S) = aux_sym_3844.aux_sym_6360 S := by
  classical exact (aux_eq_lem_40 hg).elim fun _ hs => eq_of_matrix_lem_321 hs S

theorem eq_zero_of_matrix_lem_7 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.auxDef_10820 t S = 0 := by simp [aux_sym_279.auxDef_10820, aux_sym_279.eq_zero_of_matrix_lem_19 _ h S]

theorem log_ennreal_le_of_nnreal_lem {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem le_of_matrix_lem_170 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (s * t) S ≤ A.auxDef_10820 s (aux_sym_4418 t S) + A.auxDef_10820 t S := by
  unfold aux_sym_279.auxDef_10820
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (aux_sym_279.le_of_matrix_lem_185 ℓ s t S) zero_le

private theorem aux_eq_lem_7914 (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    aux_sym_2775 R e * aux_sym_2775 R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [aux_sym_2775, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [aux_sym_2775, Ne.symm hk]
  · simp

theorem eq_zero_of_matrix_lem_50 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = aux_sym_2775 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.AuxNs2679 κ (aux_sym_4418 t S) a c X y) :
    A.auxDef_10820 t S = 0 ∧ A.AuxNs2679 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨eq_zero_of_matrix_lem_7 (aux_eq_lem_7914 ℤ e) S, ?_⟩
  have hc : aux_sym_9362 ℚ (aux_sym_2775 ℤ e.symm) = aux_sym_2775 ℚ e.symm := by
    ext k i; simp only [aux_sym_9362, aux_sym_2775, Matrix.map_apply]; split_ifs <;> simp
  have hS : aux_sym_279.aux_decl_290 e (aux_sym_4418 (aux_sym_2775 ℤ e.symm) S) = S := by
    show AuxStruct26.Sub.map (aux_sym_2775 ℚ e) (AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_sym_2775 ℤ e.symm)) S) = S
    rw [AuxStruct26.Sub.aux_eq_lem_195, hc, aux_eq_lem_7914, AuxStruct26.Sub.aux_lem_78]
  exact hS ▸ h.aux_decl_290 e

end AuxNs6649
end aux_sym_4249
