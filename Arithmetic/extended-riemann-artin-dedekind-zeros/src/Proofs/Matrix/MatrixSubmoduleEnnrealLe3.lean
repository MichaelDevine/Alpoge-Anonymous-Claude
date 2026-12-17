module
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Matrix.MatrixEnnrealCard2
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem le_of_matrix_lem {R : Type} [CommRing R] {M : AuxStruct26.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (aux_sym_47 M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem le_of_matrix_lem_61 {ℓ : ℕ} (hT : T.AuxNs4 ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.aux_sym_9569 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.matrix_fld_28 _ _ aux_mem_lem_2553
  rw [ht]
  refine (le_of_matrix_lem _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [aux_eq_lem_195]; exact aux_lem_91 _ hY
    _ = T.aux_sym_9569 (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.aux_sym_9569 (padicValInt ℓ c) (T.o.pow κ) := (aux_sym_4375 _ hO aux_mem_lem_2553).2 (le_of_matrix_lem_94 _ T.o)

theorem ennreal_eq_lem_11 (hI : T.AuxNs94 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.aux_sym_9569 q I) + T.rel Y (T.aux_sym_9569 q (T.o.pow ι)) = ENNReal.ofReal (q * T.aux_sym_332 I) := by
  have h_step_3053 : T.rel Y (T.aux_sym_9569 q (T.o.pow ι)) = T.rel (Y ⊔ T.aux_sym_9569 q I) (T.aux_sym_9569 q I) := by
    rw [AuxStruct318.aux_eq_lem_15046]
    refine AuxStruct318.aux_eq_lem_146 _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [h_step_3053, ← T.rel_add le_sup_right (sup_le hY (T.aux_sym_2354 q hq I hI.1)), AuxNs2181.ennreal_eq_lem_12 hI hq]

theorem aux_eq_lem_14532 (hI : T.AuxNs94 I) (hI' : T.AuxNs94 I') (hr : T.aux_sym_332 I = T.aux_sym_332 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.aux_sym_9569 q (T.o.pow ι) = Y' ⊔ T.aux_sym_9569 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.aux_sym_9569 q I) = T.rel I' (Y' ⊔ T.aux_sym_9569 q I') := by
  have e := ennreal_eq_lem_11 hI hY hq
  have e' := ennreal_eq_lem_11 hI' hY' hq
  rw [← AuxStruct318.aux_eq_lem_15046 _ Y, h, AuxStruct318.aux_eq_lem_15046, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem aux_le_lem_157 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.aux_sym_9569 (n * q) I) ≤ n * T.rel I (Y ⊔ T.aux_sym_9569 q I) := by
  induction n with
  | zero => simp [aux_eq_lem_845 hI, T.aux_sym_7315 le_sup_right]
  | succ n ih =>
    have h_step_40193 : T.aux_sym_9569 q I ∈ T.C ι := T.aux_sym_7336 q I hI
    have h_step_25329 : T.rel (Y ⊔ T.aux_sym_9569 (n * q) I) (Y ⊔ T.aux_sym_9569 ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.aux_sym_9569 q I) := by
      rw [AuxStruct318.aux_eq_lem_8750 _ le_sup_left,
        ← aux_eq_lem_9031 ((n : ℝ) * q) hI ((T.C ι).supClosed hY h_step_40193),
        aux_eq_lem_4766 _ hY h_step_40193, show T.aux_sym_9569 ((n + 1 : ℕ) * q) I = T.aux_sym_9569 (n * q) (T.aux_sym_9569 q I) by
          rw [← aux_lem_19528 _ _ hI]; push_cast; ring_nf]
      exact AuxStruct318.aux_le_lem_9646 _ _ (sup_le_sup_right (T.aux_sym_2354 _ (by positivity) Y hY) _)
    refine (AuxStruct318.aux_le_lem_7259 _ _ _ _).trans ((add_le_add ih h_step_25329).trans_eq ?_)
    push_cast; ring

theorem ennreal_le_lem_18 {H : ℕ → T.Sub ι} (pure : ∀ i, T.AuxNs94 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.aux_sym_9569 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.aux_sym_332 (H 0)) ≤ ENNReal.ofReal (q * T.aux_sym_332 (H n)) := by
  induction n with
  | zero => rw [T.aux_sym_7315 h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.aux_sym_9569 q (T.o.pow ι)) = ENNReal.ofReal (q * T.aux_sym_332 (H n)) := by
      rw [← T.fld_2898, (pure n).2.2 q hq, AuxNs2181.ennreal_eq_lem_12 (pure n) hq]
    have e := ennreal_eq_lem_11 (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (AuxStruct318.aux_le_lem_7259 _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [AuxStruct318.aux_eq_lem_15046, add_assoc]
    exact add_le_add (AuxStruct318.aux_le_lem_9646 _ _ (sup_le le_sup_left (step n))) ih

end aux_sym_4249.AuxNs4651
