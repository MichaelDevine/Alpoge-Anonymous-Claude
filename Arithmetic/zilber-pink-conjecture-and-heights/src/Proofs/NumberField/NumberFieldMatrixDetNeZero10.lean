module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixDetEnnrealLe3
public import Proofs.NumberField.NumberFieldNormEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace NumberFieldMatrixNs3
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrix_det_ne_zero_lem_23 (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (aux_sym_9362 ℚ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine matrix_injective_lem_8 ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have aux_sym_6395 : (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact aux_sym_6589 (hinj (by rw [aux_sym_10642, Matrix.mulVec_zero]))
  have hc : (aux_sym_9362 ℚ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast aux_sym_6395

omit [NumberField L] [Fintype κ] in
theorem matrix_eq_lem_77 (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end NumberFieldMatrixNs3

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def matrixEnnrealNnrealDef_4 (ℓ : Nat.Primes) (a : 𝓞 L) (S : aux_sym_6979.W.M.Sub κ) : ℝ≥0∞ :=
  A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S)

theorem matrix_eq_lem_295 (c : L) (hc : c ≠ 0) (S : aux_sym_6979.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply AuxStruct26.Sub.ext
  intro x
  simp only [AuxStruct26.Sub.aux_sym_206, eq_of_matrix_lem_88, aux_eq_lem_2299, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem matrix_eq_lem_67 (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : aux_sym_6979.W.M.Sub κ) :
    aux_sym_279.aux_sym_4418 (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) = aux_sym_6979.e κ S := by
  have hc : aux_sym_9362 ℚ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) = aux_decl_305 b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (eq_of_matrix_lem_641 ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show AuxStruct26.Sub.map _ (aux_sym_6979.e κ S) = _
  rw [hc, ← aux_sym_6979.e_map, NumberFieldMatrixNs3.matrix_eq_lem_77, aux_sym_6979.matrix_eq_lem_295 _ ha']

theorem matrix_eq_lem_197 (a : 𝓞 L) (ha : a ≠ 0) (S : aux_sym_6979.W.M.Sub κ) :
    aux_sym_279.aux_decl_255 (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) = ⊥ := by
  have hu : IsUnit (aux_sym_9362 ℚ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (NumberFieldMatrixNs3.matrix_det_ne_zero_lem_23 ω a ha)
  show aux_sym_6979.e κ S ⊓ AuxStruct26.Sub.aux_sym_254 _ ⊥ = ⊥
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), AuxStruct26.Sub.eq_of_matrix_lem_14,
    inf_bot_eq]

theorem aux_eq_lem_15470 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : aux_sym_6979.W.M.Sub κ) :
    aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ (a * a') S = aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S + aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := aux_sym_279.of_matrix_lem_37 ℓ (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_decl_305 ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (aux_sym_6979.e κ S)
  rw [← aux_lem_30819, ← hm, aux_sym_6979.matrix_eq_lem_67 ω hb a' ha' S, aux_sym_6979.matrix_eq_lem_197 ω a ha S,
    aux_sym_6979.matrix_eq_lem_197 ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold matrixEnnrealNnrealDef_4
  simpa [aux_sym_279.aux_eq_lem_7196, AuxStruct318.aux_eq_zero_lem_1373] using key

theorem ennreal_card_lem (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : aux_sym_6979.W.M.Sub κ) :
    aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * aux_sym_3844.aux_sym_6360 S)) := by
  have hr : aux_decl_305 ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [aux_decl_305, ← zsmul_eq_mul]
      · simp [aux_decl_305, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [aux_decl_305, Matrix.one_apply, hki]
  have h1 : aux_sym_279.aux_sym_4418 (1 : Matrix (κ × D) (κ × D) ℤ) (aux_sym_6979.e κ S) = aux_sym_6979.e κ S := by
    show AuxStruct26.Sub.map (aux_sym_9362 ℚ 1) _ = _
    rw [aux_sym_9362, Matrix.map_one _ Int.cast_zero Int.cast_one, AuxStruct26.Sub.aux_lem_78]
  unfold matrixEnnrealNnrealDef_4
  rw [hr, aux_sym_279.ennreal_eq_of_matrix_lem ℓ hq, aux_sym_279.eq_zero_of_matrix_lem_19 ℓ (s := 1) (Matrix.one_mul 1), h1, aux_sym_6979.card_fld_10, zero_add]

theorem norm_eq_lem_119 (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  NumberFieldNormNs2.norm_eq_lem_119 a

theorem ne_zero_of_norm_lem {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem aux_ne_lem_108 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : aux_sym_6979.W.M.Sub κ) : aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := norm_eq_lem_119 a ha
  have e := aux_sym_6979.aux_eq_lem_15470 ω hb ℓ a a' ha (ne_zero_of_norm_lem ha ha') S
  rw [ha', aux_sym_6979.ennreal_card_lem ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem aux_le_lem_4339 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : aux_sym_6979.W.M.Sub κ} (h : S ≤ S') : aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S ≤ aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S' :=
  MatrixDetNs50.le_of_matrix_det_lem_25 ℓ (NumberFieldMatrixNs3.matrix_det_ne_zero_lem_23 ω a ha)
    (OrderHomClass.mono (aux_sym_6979.e κ) h) (aux_sym_6979.matrix_eq_lem_67 ω hb a ha S) (aux_sym_6979.matrix_eq_lem_67 ω hb a ha S')

theorem aux_le_lem_9063 (S : aux_sym_6979.W.M.Sub κ) : 0 ≤ aux_sym_3844.aux_sym_6360 S := by
  simpa [aux_sym_3844.aux_eq_zero_lem_1398] using aux_sym_3844.aux_sym_4351.monotone (bot_le : (⊥ : aux_sym_6979.W.M.Sub κ) ≤ S)

theorem norm_ennreal_le_lem_2 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : aux_sym_6979.W.M.Sub κ} (h : S ≤ S') :
    aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S' ≤ aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (aux_sym_3844.aux_sym_6360 S' - aux_sym_3844.aux_sym_6360 S)) := by
  obtain ⟨a', ha'⟩ := norm_eq_lem_119 a ha
  have h_step_51665 := ne_zero_of_norm_lem ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := aux_sym_6979.aux_eq_lem_15470 ω hb ℓ a a' ha h_step_51665 S
  have e2 := aux_sym_6979.aux_eq_lem_15470 ω hb ℓ a a' ha h_step_51665 S'
  rw [ha', aux_sym_6979.ennreal_card_lem ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a' h_step_51665 S')
    (aux_sym_6979.aux_le_lem_4339 ω hb ℓ a' h_step_51665 h)
  have hl := aux_sym_3844.aux_sym_4351.monotone h
  have aux_sym_6589 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := aux_sym_6979.aux_le_lem_9063 S
  have h_step_51736 := aux_sym_6979.aux_le_lem_9063 S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg aux_sym_6589 (mul_nonneg hd h0)),
    ENNReal.toReal_add (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S) (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a' h_step_51665 S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg aux_sym_6589 (mul_nonneg hd h_step_51736)),
    ENNReal.toReal_add (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S') (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a' h_step_51665 S')] at r2
  rw [← ENNReal.ofReal_toReal (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg aux_sym_6589 hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem norm_card_le_lem_4 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : aux_sym_6979.W.M.Sub κ} (h : S ≤ S') :
    (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal ≤ (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal ∧
      (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal ≤ (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (aux_sym_3844.aux_sym_6360 S' - aux_sym_3844.aux_sym_6360 S) := by
  have aux_sym_6589 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := aux_sym_3844.aux_sym_4351.monotone h
  refine ⟨ENNReal.toReal_mono (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S') (aux_sym_6979.aux_le_lem_4339 ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (aux_sym_6979.norm_ennreal_le_lem_2 ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg aux_sym_6589 hd) (sub_nonneg.mpr hl))] at this

theorem norm_card_le_lem_5 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : aux_sym_6979.W.M.Sub κ) :
    |(aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal - (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * AuxStruct315.aux_decl_247 S S' := by
  obtain ⟨h1, h2⟩ := aux_sym_6979.norm_card_le_lem_4 ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := aux_sym_6979.norm_card_le_lem_4 ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have aux_sym_3024 := aux_sym_3844.aux_eq_lem_14465 S S'
  have aux_sym_1538 : AuxStruct315.aux_decl_247 S S' = aux_sym_3844.aux_sym_6360 (S ⊔ S') - aux_sym_3844.aux_sym_6360 (S ⊓ S') := by
    simp [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150]
  have aux_sym_6589 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have aux_sym_2961 := aux_sym_3844.aux_sym_4351.monotone (inf_le_left : S ⊓ S' ≤ S)
  have aux_sym_7560 := aux_sym_3844.aux_sym_4351.monotone (inf_le_right : S ⊓ S' ≤ S')
  have h_step_35170 := mul_nonneg aux_sym_6589 hd
  rw [aux_sym_1538, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg h_step_35170 (sub_nonneg.mpr aux_sym_2961), mul_nonneg h_step_35170 (sub_nonneg.mpr aux_sym_7560)]

end AuxNs3692

end aux_sym_9833.Field
