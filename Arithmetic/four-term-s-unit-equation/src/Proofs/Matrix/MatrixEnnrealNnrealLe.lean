module

public import Proofs.Measure.MeasureMatrixTendsto7
public import Proofs.Matrix.MatrixEnnrealCard
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem le_of_matrix_lem {R : Type} [CommRing R] {M : AuxStruct26.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact aux_iff_lem_4.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (aux_eq_lem_4112 t t' x).symm⟩

theorem le_of_matrix_lem_61 {ℓ : ℕ} (hT : T.AuxNs4 ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.aux_sym_9569 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ aux_mem_lem_2553 c hc, e]
  refine (le_of_matrix_lem _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← aux_eq_lem_195]
  exact aux_lem_91 _ ((aux_lem_91 _ hY).trans (le_of_matrix_lem_94 _ _))

theorem ennreal_eq_lem_11 (hI : T.AuxNs94 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.aux_sym_9569 q I) + T.rel Y (T.aux_sym_9569 q (T.o.pow ι)) = ENNReal.ofReal (q * T.aux_sym_332 I) := by
  have e : T.rel Y (T.aux_sym_9569 q (T.o.pow ι)) = T.rel Y (T.aux_sym_9569 q I) :=
    T.aux_eq_lem_146 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.aux_eq_lem_15046 Y, ← T.rel_add le_sup_right (sup_le hY (AuxNs2181.aux_le_lem_3558 hI hq)),
    AuxNs2181.ennreal_eq_lem_12 hI hq]

theorem aux_eq_lem_14532 (hI : T.AuxNs94 I) (hI' : T.AuxNs94 I') (hr : T.aux_sym_332 I = T.aux_sym_332 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.aux_sym_9569 q (T.o.pow ι) = Y' ⊔ T.aux_sym_9569 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.aux_sym_9569 q I) = T.rel I' (Y' ⊔ T.aux_sym_9569 q I') := by
  have e := ennreal_eq_lem_11 hI hY hq
  have e' := ennreal_eq_lem_11 hI' hY' hq
  have fin : T.rel Y' (T.aux_sym_9569 q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.aux_eq_lem_15046 Y (T.aux_sym_9569 q (T.o.pow ι)), h, T.aux_eq_lem_15046, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem aux_le_lem_157 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.aux_sym_9569 (n * q) I) ≤ n * T.rel I (Y ⊔ T.aux_sym_9569 q I) := by
  induction n with
  | zero => simp [T.aux_sym_7315, aux_eq_lem_845 hI]
  | succ n ih =>
    have aux_sym_8131 : T.rel (Y ⊔ T.aux_sym_9569 (n * q) I) (Y ⊔ T.aux_sym_9569 ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.aux_sym_9569 q I) := by
      have hC : Y ⊔ T.aux_sym_9569 q I ∈ T.C ι := (T.C ι).sup_mem hY (T.aux_sym_7336 _ _ hI)
      rw [T.aux_eq_lem_8750 le_sup_left, ← aux_eq_lem_9031 (n * q) hI hC, aux_eq_lem_4766 _ hY (T.aux_sym_7336 _ _ hI), ← aux_lem_19528 _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.aux_le_lem_9646 _ (sup_le_sup_right (T.aux_sym_2354 _ (by positivity) Y hY) _)
    refine (T.aux_le_lem_7259 _ (Y ⊔ T.aux_sym_9569 (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih aux_sym_8131

theorem ennreal_le_lem_18 {H : ℕ → T.Sub ι} (pure : ∀ i, T.AuxNs94 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.aux_sym_9569 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.aux_sym_332 (H 0)) ≤ ENNReal.ofReal (q * T.aux_sym_332 (H n)) := by
  induction n with
  | zero => rw [T.aux_sym_7315 h₀, zero_add]
  | succ n ih =>
    have aux_sym_8131 := ennreal_eq_lem_11 (pure (n + 1)) (mono n) hq
    rw [AuxNs2181.ennreal_eq_lem_23 (pure n) hq] at aux_sym_8131
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.aux_sym_9569 q (H (n + 1))) :=
      T.aux_le_lem_9646 _ (sup_le le_sup_left (step n))
    have h₂ := T.aux_le_lem_7259 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.aux_eq_lem_15046] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans aux_sym_8131.le

end aux_sym_4249.AuxNs4651
