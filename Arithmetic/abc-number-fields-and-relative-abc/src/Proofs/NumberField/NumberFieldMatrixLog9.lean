import Proofs.NumberField.NumberFieldMatrixLog10

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def aux_sym_219 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (aux_sym_9362 A.F t)) +
    A.B.aux_sym_358 t S

def AuxNs5940 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.aux_sym_68 ℓ).T.o.pow ι ∧ A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.aux_sym_2528 ℓ (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) = A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ ∧
    (A.B.aux_sym_2528 ℓ S).map t ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t))

def AuxNs6275 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.matrixEnnrealNnrealDef_2 ℓ (s * t) S + A.B.matrixEnnrealNnrealDef_2 ℓ t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.matrixEnnrealNnrealDef_2 ℓ s (S.map (aux_sym_9362 A.F t)) + A.B.matrixEnnrealNnrealDef_2 ℓ t S

def AuxNs1585 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.matrixEnnrealNnrealDef_2 ℓ (q • t) S =
      A.B.matrixEnnrealNnrealDef_2 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t)))

def matrixDef_303 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.matrixEnnrealNnrealDef_2 ℓ t S = 0

def AuxNs4526 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ) → A.B.matrixEnnrealNnrealDef_2 ℓ t S =
        A.B.matrixEnnrealNnrealDef_2 ℓ t' S

def AuxNs5133 : Prop :=
  ∀ (A : AuxStruct6) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def AuxNs6510 : Prop :=
  ∀ (A : AuxStruct6) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toAuxStruct53.AuxNs457 S →
    aux_sym_219 A S (s * t) + aux_sym_219 A (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      aux_sym_219 A S t + aux_sym_219 A (S.map (aux_sym_9362 A.F t)) s

def AuxNs4288 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toAuxStruct53.AuxNs457 S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    aux_sym_219 A S g ≤ aux_sym_3844.aux_sym_6360 S * Real.log q + matrixLogFinsetDef g

def AuxNs6070 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toAuxStruct53.AuxNs457 X →
    aux_sym_219 A X (aux_sym_2340 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def logDef_71 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toAuxStruct53.AuxNs457 K → q ≠ 0 →
    aux_sym_219 A K (q • aux_sym_8832 κ ι) = aux_sym_3844.aux_sym_6360 K * Real.log |(q : ℝ)|

def matrixDef_99 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ) → aux_sym_219 A S t = aux_sym_219 A S t'

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6275
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem aux_lem_903 (A : AuxStruct6) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)).map (aux_sym_9362 A.F t) =
      S.map (aux_sym_9362 A.F t) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F s) ⊥ := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]

end AuxNs6275

open AuxNs6275 in
theorem aux_lem_23717 (aux_sym_2528 : AuxNs5940) : AuxNs6275 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (aux_sym_2528 A ℓ t S).2.2.2
  have hK : A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥ ⊓ (A.B.aux_sym_2528 ℓ S).map t =
      (A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥).map t := by
    rw [← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.matrixEnnrealNnrealDef_2 ℓ (s * t) S = A.B.matrixEnnrealNnrealDef_2 ℓ s (S.map (aux_sym_9362 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t))).map s) (((A.B.aux_sym_2528 ℓ S).map t).map s) := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_2, aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact (A.B.pl ℓ).T.rel_add (AuxStruct26.Sub.aux_lem_91 s hXY) (aux_sym_2528 A ℓ s (S.map (aux_sym_9362 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.eq_of_matrix_lem_835 s hXY
  rw [← (A.B.pl ℓ).T.fld_2898 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.matrixEnnrealNnrealDef_2 ℓ t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥)
        ((A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 (s * t) ⊥).map t) := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_2, aux_lem_903, (aux_sym_2528 A ℓ s (S.map (aux_sym_9362 A.F t))).2.2.1,
        (aux_sym_2528 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 AuxStruct26 AuxStruct26.Sub

namespace AuxNs1585
variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ennreal_of_matrix_lem_3 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (aux_sym_5181 : A.B.aux_sym_2528 ℓ (S ⊓ aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) = A.B.aux_sym_2528 ℓ S ⊓ aux_sym_254 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.aux_sym_68 ℓ).T.rel ((A.B.aux_sym_2528 ℓ S).map t) ((A.aux_sym_68 ℓ).T.aux_sym_9569 ϑ ((A.B.aux_sym_2528 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t))) := by
  have e := AuxNs2181.ennreal_of_matrix_lem t (A.B.fld_288 ℓ S).1 (aux_sym_5181 ▸ (A.B.fld_288 ℓ _).1) h
  rw [← aux_sym_5181, (A.B.fld_288 ℓ S).2, (A.B.fld_288 ℓ _).2, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _)) (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end AuxNs1585

theorem aux_lem_23124 (aux_sym_2528 : AuxNs5940) : AuxNs1585 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : aux_sym_9362 A.F (q • t) = (q : A.F) • aux_sym_9362 A.F t := by
    ext
    simp [aux_sym_9362]
  have hC := (A.aux_sym_68 ℓ).T.matrix_fld_28 t _ (A.B.fld_288 ℓ S).1.1
  have e' : (A.B.aux_sym_2528 ℓ S).map (q • t) = (A.aux_sym_68 ℓ).T.aux_sym_9569 (padicValInt ℓ q) ((A.B.aux_sym_2528 ℓ S).map t) := by
    rw [← A.B.aux_sym_3447 ℓ _ hC q hq, Sub.aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul]
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, e, eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit,
    (A.aux_sym_68 ℓ).T.rel_add (aux_le_lem_6595 q t _) (aux_sym_2528 A ℓ t S).2.2.2, e',
    AuxNs1585.ennreal_of_matrix_lem_3 A ℓ t S (aux_sym_2528 A ℓ t S).2.2.1 (Nat.cast_nonneg _), AuxNs4244.matrixEnnrealNnrealDef_2]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 AuxStruct26 AuxStruct26.Sub

theorem aux_lem_23515 (aux_sym_2528 : AuxNs5940) : matrixDef_303 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : aux_sym_9362 A.F s * aux_sym_9362 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - aux_sym_9362 A.F t * aux_sym_9362 A.F s = aux_sym_9362 A.F (1 - t * s) := by
    ext i j
    simp [aux_sym_9362, Matrix.mul_apply, Matrix.one_apply]
  have h_step_5657 : S.map (aux_sym_9362 A.F t) = (⊤ ⊓ S.aux_sym_254 (aux_sym_9362 A.F s)) ⊓ Sub.aux_sym_254
      (aux_sym_9362 A.F (1 - t * s)) ⊥ := by
    rw [aux_eq_lem_11470 hc, top_inf_eq, inf_comm, e]
  have h_step_36098 : A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) ≤ (A.B.aux_sym_2528 ℓ S).map t := by
    rw [h_step_5657, (aux_sym_2528 A ℓ (1 - t * s) _).2.2.1, A.B.aux_sym_4424, aux_eq_lem_11470 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.aux_sym_68 ℓ).T.aux_sym_7315 h_step_36098

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4526

theorem eq_of_matrix_lem_694 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    aux_sym_9362 R (t - t') = aux_sym_9362 R t - aux_sym_9362 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem le_of_matrix_lem_57 (aux_sym_2528 : AuxNs5940) (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.aux_sym_2528 ℓ S ≤ AuxStruct26.Sub.aux_sym_254 (t - t') ⊥ := by
  rw [← eq_of_matrix_lem_694] at h
  have aux_sym_5181 := (aux_sym_2528 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at aux_sym_5181
  rw [aux_sym_5181]
  exact inf_le_right

end AuxNs4526

theorem aux_lem_15444 (aux_sym_2528 : AuxNs5940) : AuxNs4526 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, AuxNs4244.matrixEnnrealNnrealDef_2, AuxNs5324.aux_eq_lem_31 h,
    AuxNs5324.aux_eq_lem_31 (AuxNs4526.le_of_matrix_lem_57 aux_sym_2528 A ℓ h)]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs5133

variable (A : AuxStruct6)

private theorem aux_eq_lem_7914 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    aux_sym_2775 A.F e * aux_sym_2775 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [aux_sym_2775, Ne.symm hk])
    (by simp)]
  simp [aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_415 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_14 (aux_sym_2775 A.F e), A.dg.reindex e ⊥ (AuxStruct26.AuxNs457.bot ι)]

theorem aux_eq_lem_12892 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_8 (aux_eq_lem_7914 A e), A.dg.reindex e ⊤ (AuxStruct26.AuxNs457.top ι)]

theorem aux_eq_lem_2345 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← AuxStruct26.Sub.aux_eq_lem_2298, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot ι) (AuxStruct26.AuxNs457.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.aux_lem_32774
  rw [unit, add_zero]

theorem aux_eq_lem_2308 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← AuxStruct26.Sub.aux_eq_lem_15037, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.top ι) (AuxStruct26.AuxNs457.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.aux_eq_zero_lem_858
  rw [unit, add_zero]

theorem aux_eq_zero_lem_1093 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← aux_eq_lem_2345, aux_eq_lem_415 A (Equiv.emptySum (Fin 0) Unit), ← aux_eq_lem_2308,
      aux_eq_lem_12892 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.aux_lem_32774, A.aux_eq_zero_lem_858⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← aux_eq_lem_415 A e, aux_eq_lem_2345, ← aux_eq_lem_12892 A e, aux_eq_lem_2308]
    exact ih

end AuxNs5133

theorem aux_lem_17505 : AuxNs5133 := fun A ι _ => by
  rw [AuxNs5133.aux_eq_lem_415 A (Fintype.equivFin ι),
      AuxNs5133.aux_eq_lem_12892 A (Fintype.equivFin ι)]
  exact AuxNs5133.aux_eq_zero_lem_1093 A _

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6510

variable {A : AuxStruct6} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (s * t) =
    aux_sym_9362 A.F s * aux_sym_9362 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem of_matrix_lem_255 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ) := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, inf_assoc, ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq]

theorem of_matrix_lem_67 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)).map (aux_sym_9362 A.F t) =
      S.map (aux_sym_9362 A.F t) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F s) (⊥ : A.M.Sub μ) := by
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]

theorem eq_of_matrix_lem_6 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F (s * t)) = (S.map (aux_sym_9362 A.F t)).map (aux_sym_9362 A.F s) := by
  rw [aux_sym_1172, AuxStruct26.Sub.aux_eq_lem_195]

theorem eq_of_matrix_lem_126 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.auxDef_10820 t S ≠ ∞) :
    A.B.aux_sym_358 t S = (A.B.auxDef_10820 t S).toReal := by
  rw [AuxNs4244.auxDef_10820, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), AuxNs4244.aux_sym_358]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem aux_lem_14930 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toAuxStruct53.AuxNs457 S) (hS' : A.B.toAuxStruct53.AuxNs457 S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.aux_sym_358 t S + A.B.aux_sym_358 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.matrixEnnrealNnrealDef_2 ℓ t S + A.B.matrixEnnrealNnrealDef_2 ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [eq_of_matrix_lem_126 h, eq_of_matrix_lem_126 h', ← ENNReal.toReal_add h h', AuxNs4244.auxDef_10820, AuxNs4244.auxDef_10820,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem aux_lem_18931 (mul : AuxNs6275) {S : A.M.Sub ι} (hS : A.B.toAuxStruct53.AuxNs457 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.aux_sym_358 (s * t) S + A.B.aux_sym_358 t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.aux_sym_358 s (S.map (aux_sym_9362 A.F t)) + A.B.aux_sym_358 t S := by
  have hK : A.B.toAuxStruct53.AuxNs457 (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    AuxStruct26.AuxNs457.inf hS (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot μ))
  rw [aux_lem_14930 hS hK, aux_lem_14930 (AuxStruct26.AuxNs457.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end AuxNs6510

theorem aux_lem_9382 (mul : AuxNs6275) : AuxNs6510 := by
  intro A ι κ μ _ _ _ s t S hS
  have := AuxNs6510.aux_lem_18931 mul hS s t
  simp only [aux_sym_219, AuxNs6510.of_matrix_lem_255, AuxNs6510.of_matrix_lem_67, AuxNs6510.eq_of_matrix_lem_6]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_19185 : AuxNs4526 → matrixDef_99 := by
  intro congr A ι κ _ _ t t' S h
  have h_step_13495 : A.B.aux_sym_358 t S = A.B.aux_sym_358 t' S := by
    unfold AuxNs4244.aux_sym_358
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold aux_sym_219
  rw [AuxNs5324.aux_eq_lem_6030 h, AuxNs5324.aux_eq_lem_31 h, h_step_13495]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

end
