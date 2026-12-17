import Proofs.NumberField.NumberFieldMatrixLog9

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 Matrix

namespace AuxNs4288

theorem injective_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem eq_of_matrix_lem_181 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • aux_sym_9362 F s) * aux_sym_9362 F g = 1 := by
  have hmul : aux_sym_9362 F s * aux_sym_9362 F g = (c : F) • 1 := by
    calc aux_sym_9362 F s * aux_sym_9362 F g = aux_sym_9362 F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end AuxNs4288

theorem aux_lem_10578 (zero : AuxNs5133) : AuxNs4288 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_step_5657 := A.dg.aux_sym_4418 g S hS (AuxNs4288.injective_of_matrix_lem hc hs)
  have aux_sym_5417 := mul_le_mul_of_nonneg_left (AuxNs5324.log_le_of_matrix_lem_7 hq) (aux_sym_3844.aux_le_lem_9167 S)
  rw [aux_sym_219, AuxStruct26.Sub.eq_of_matrix_lem_11 (AuxNs4288.eq_of_matrix_lem_181 hc hs), inf_bot_eq, (zero A).1]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6070

theorem aux_eq_lem_4765 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [aux_sym_9294, aux_sym_9362, aux_sym_2340]

theorem aux_eq_lem_14579 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_9362, aux_sym_8832]

theorem aux_lem_21925 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (aux_sym_2340 ι κ)) (⊥ : A.M.Sub ι) =
      AuxStruct26.Sub.aux_sym_6126 (⊥ : A.M.Sub ι) (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ))) := by
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_65,
    Submodule.mem_bot, aux_eq_lem_4765, aux_eq_lem_14579]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end AuxNs6070

open AuxNs6070 in
theorem aux_lem_22734 : ∀ (_ : AuxNs5133), AuxNs6070 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have aux_sym_5181 := A.dg.aux_sym_6126 (⊥ : A.M.Sub ι) (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ))) (AuxStruct26.AuxNs457.bot ι)
      (AuxStruct26.AuxNs457.comap _ hX)
  rw [(zero A).1] at aux_sym_5181
  rw [aux_sym_219, aux_lem_21925, aux_sym_5181]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

variable {A : AuxStruct6} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem aux_eq_lem_13923 (x : ι → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 A.F (aux_sym_8832 κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [aux_sym_9294, aux_sym_8832]

private theorem aux_lem_2449 (K : A.M.Sub ι) : K.map (aux_sym_9362 A.F (aux_sym_8832 κ ι)) =
    (⊥ : A.M.Sub κ).aux_sym_6126 K :=
  AuxStruct26.Sub.aux_eq_lem_16641 fun y => by
    simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_sym_334, aux_eq_lem_13923]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem of_matrix_lem_261 (q : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (q • t) =
    (q : A.F) • aux_sym_9362 A.F t := by
  ext
  simp

private theorem matrix_eq_lem_285 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * aux_sym_8832 κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, Matrix.one_apply]

private theorem aux_eq_lem_16414 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (q • aux_sym_8832 κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => AuxStruct26.Sub.aux_sym_334.2 ?_
  have h := AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hx.2)
  rw [of_matrix_lem_261, aux_eq_lem_12521, aux_eq_lem_13923] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem log_eq_lem_107 (smul : AuxNs1585) (split : matrixDef_303) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.aux_sym_358 (q • aux_sym_8832 κ ι) K = aux_sym_3844.aux_sym_6360 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : aux_sym_3844.aux_sym_6360 (K.map (aux_sym_9362 A.F (aux_sym_8832 κ ι))) = aux_sym_3844.aux_sym_6360 K := by
    rw [aux_lem_2449, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_zero_lem_1398, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ (q • aux_sym_8832 κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * aux_sym_3844.aux_sym_6360 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrix_eq_lem_285, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)), mul_assoc]
  rw [AuxNs4244.aux_sym_358, funext term, ((log_lem q).mul_right (aux_sym_3844.aux_sym_6360 K)).tsum_eq,
      mul_comm]

theorem aux_lem_25083 (smul : AuxNs1585) (split : matrixDef_303) (zero : AuxNs5133) : logDef_71 := by
  intro A ι κ _ _ K q hK hq
  rw [aux_sym_219, aux_eq_lem_16414 hq, of_matrix_lem_261,
      AuxStruct26.Sub.eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit,
    log_eq_lem_107 smul split hq, aux_lem_2449, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end
