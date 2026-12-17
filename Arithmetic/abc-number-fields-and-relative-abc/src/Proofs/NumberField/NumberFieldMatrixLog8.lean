import Proofs.NumberField.NumberFieldZmodDist2
import Proofs.Measure.MeasureEventuallyFilter12

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def finsetSumDef_89 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs5685 : Prop :=
  ∀ (A : AuxStruct6) (y : A.M.F) (R : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_377 (y.step i)

def AuxNs6256 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ), e ≤ 2 * E.aux_sym_5734 + 1 → 1 ≤ E.aux_sym_5734 →
    ∑ v, -A.D (E.z v) - 300 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ A.dg.deg (E.aux_decl_973 e)

def auxDef_4492 : Prop :=
  ∀ (A : AuxStruct6) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg S + A.B.aux_sym_358 (AuxNs4651.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).aux_sym_254 (aux_sym_9362 A.F (AuxNs4651.ev 0 e))) +
        A.dg.deg (S.map (aux_sym_9362 A.F (AuxNs4651.ev 0 e))) + 2 * aux_sym_9945 (e + 1)

def AuxNs3333 : Prop :=
  ∀ (A : AuxStruct6) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg (S.map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e))) ≤ A.dg.deg S + 2 * aux_sym_9945 (2 * e + 1)

def AuxNs3322 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k), E.aux_sym_10349 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1)) + A.aux_sym_377 ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
        4 * aux_sym_9945 (2 * e + 2)

def AuxNs5136 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k), E.aux_sym_10349 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, finsetSumDef_89 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.aux_sym_347 (0, 1)) + 400 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3333
universe u

def auxDef_8393 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem aux_eq_lem_1963 (F : Type) [Field F] (e : ℕ) :
    aux_sym_2775 F (auxDef_8393 e) * aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e)) = aux_sym_9362 F (AuxNs4651.aux_decl_1022 e) := by
  ext k j
  simp [Matrix.mul_apply, aux_sym_2775, aux_sym_8832, aux_sym_10033.auxDef_4167, auxDef_8393]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem matrix_eq_lem_175 (F : Type) [Field F] (e : ℕ) :
    (aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e))).transpose * aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, Matrix.one_apply, eq_comm]

theorem eq_of_matrix_lem_747 {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).aux_sym_254 t = A := by
  rw [AuxStruct26.Sub.aux_eq_lem_126]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).aux_sym_254 t = (((⊥ : M.Sub κ).aux_sym_254 t).map t).map s := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.aux_lem_78]
    _ ≤ (⊥ : M.Sub κ).map s := AuxStruct26.Sub.aux_lem_91 s ((AuxStruct26.Sub.of_matrix_lem t).l_u_le ⊥)
    _ = ⊥ := AuxStruct26.Sub.eq_of_matrix_lem_14 s

theorem log_card_le_lem_72 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * aux_sym_9945 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, aux_sym_9945]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end AuxNs3333

open AuxNs3333 in
theorem aux_lem_23083 : AuxNs3333 := by
  intro A e S hS
  have hY : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))) := AuxStruct26.AuxNs457.map _ hS
  have hX : S.map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e)) =
      (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))).map (aux_sym_2775 A.F (auxDef_8393 e)) := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_1963]
  have cut := A.dg.cut _ hY
  rw [eq_of_matrix_lem_747 (matrix_eq_lem_175 A.F e)] at cut
  have left := A.dg.nonpos _ (AuxStruct26.AuxNs457.map (aux_sym_9362 A.F (aux_sym_2340 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 (Fin 1) (Fin e)) (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := log_card_le_lem_72 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs3322

theorem aux_lem_12051 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_lem_1375 (F : Type) [Field F] (e : ℕ) : aux_sym_9362 F (AuxNs4651.ev 0 e) =
    aux_sym_8762 ((0 : F), 1) e := by
  ext k i
  simp [aux_sym_8762]

theorem aux_eq_lem_15180 (F : Type) [Field F] (e : ℕ) : aux_sym_9362 F (AuxNs4651.aux_decl_1022 e) = auxDef_4167 (1 : F) 0 e := by
  ext i j
  simp [auxDef_4167]

theorem aux_lem_1089 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    E.aux_decl_973 (e + 1) ⊓ (⊥ : A.M.Sub Unit).aux_sym_254 (aux_sym_9362 A.F (AuxNs4651.ev 0 (e + 1))) =
      (E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e)) := by
  have off : E.aux_sym_10349 (0, -1) := ⟨by simp, fun v => by simpa [AuxStruct29.aux_sym_378] using h₀.2 v⟩
  rw [aux_lem_1375, aux_eq_lem_15180, aux_eq_lem_10214 (by simp), neg_zero, ← E.aux_eq_lem_15587 off e,
      AuxStruct26.Sub.aux_eq_lem_36,
    inf_comm]

theorem aux_lem_23776 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (h₀ : E.aux_sym_10349 (0, 1)) (e : ℕ) :
    (E.aux_decl_973 (e + 1)).map (aux_sym_9362 A.F (AuxNs4651.ev 0 (e + 1))) =
        (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - e) = e + 1 := by
    show ((E.aux_sym_5734 : ℤ) - ⌈(E.aux_sym_5734 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.aux_sym_5734 : ℝ) - e⌉ = (E.aux_sym_5734 : ℤ) - e := by
      rw [show (E.aux_sym_5734 : ℝ) - e = (((E.aux_sym_5734 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 h₀, hidx, aux_lem_1375]

end AuxNs3322

open AuxNs3322 in
theorem aux_lem_33182 : ∀ (_ : auxDef_4492) (_ : AuxNs3333), AuxNs3322 := by
  intro h_step_30335 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
      A.B.aux_sym_358 (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (AuxNs4651.ev 0 (e + 1)) _
        (aux_lem_12051 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_step_30335 A _ (aux_lem_12051 A E (e + 1))
  have h₂ := hMul A _ (aux_lem_12051 A E e)
  rw [aux_lem_1089 A E h₀, aux_lem_23776 A E h₀] at h₁
  have h₄ : aux_sym_9945 (e + 1 + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  have h₅ : aux_sym_9945 (2 * e + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  unfold AuxStruct6.aux_sym_377
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5136
variable {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_lem_12051 (e : ℕ) : A.B.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_lem_29929 (h₀ : E.aux_sym_10349 (0, 1)) : A.AuxNs1526 (E.aux_sym_347 (0, 1)) := by
  rw [← E.aux_eq_lem_13012 h₀]
  refine ⟨(E.aux_lem_23067.image (·.aux_sym_347 (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9634, E.aux_eq_lem_8791 _ h₀.1]
  exact AuxStruct26.AuxNs457.map _ (E.aux_lem_23312 (fun v => (E.fin v).2) _ _).1

theorem aux_lem_3719 (h₀ : E.aux_sym_10349 (0, 1)) : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 :=
  E.aux_eq_lem_13012 h₀ ▸ E.aux_lem_3719 h₀.1

theorem aux_sym_6723 (hR : 1 ≤ E.aux_sym_5734) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.aux_sym_9587 v = 0 := by
    ext i j
    have : (E.aux_sym_9587 v i j).natAbs ≤ aux_sym_109 (E.aux_sym_9587 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.aux_sym_9587 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem aux_le_lem_7763 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * aux_sym_9945 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_step_47210 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_step_47210
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [aux_sym_9945]
  push_cast at this ⊢
  linarith

theorem finset_sum_mem_lem_7 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.aux_sym_377 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_377 (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end AuxNs5136

open AuxNs5136 in
theorem aux_decl_660 (h_step_49494 : AuxNs3322) (h_step_6888 : AuxNs6256) (h_step_5812 : AuxNs5685) :
    AuxNs5136 := by
  intro A k E h₀ s
  have hD := h_step_5812 A _ E.aux_sym_5734 (aux_lem_29929 E h₀) (aux_lem_3719 E h₀)
  have lhs : ∑ ℓ ∈ s, finsetSumDef_89 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.aux_sym_5734),
      ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ := by
    simp only [finsetSumDef_89, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.aux_sym_3481 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have h_step_23817 : A.D (E.aux_sym_347 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [h_step_23817, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.aux_sym_5734),
        ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1))) + A.aux_sym_377
              ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
            4 * aux_sym_9945 (4 * E.aux_sym_5734) := fun e he => by
      have step := h_step_49494 A E h₀ s e
      have aux_sym_2476 : aux_sym_9945 (2 * e + 2) ≤ aux_sym_9945 (4 * E.aux_sym_5734) :=
          aux_lem_27594 (by have := Finset.mem_range.1 he; omega)
      linarith
    have aux_sym_749 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1))) =
        A.dg.deg (E.aux_decl_973 0) - A.dg.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_377 ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) =
        -A.D (E.aux_sym_347 (0, 1)) := by
      rw [finset_sum_mem_lem_7, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, aux_sym_749, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have aux_sym_9676 := h_step_6888 A E (2 * E.aux_sym_5734) (by omega) hR
    rw [Finset.sum_neg_distrib] at aux_sym_9676
    have top := A.dg.nonpos _ (aux_lem_12051 E 0)
    have hH := aux_sym_6723 E hR
    have aux_sym_2476 := aux_le_lem_7763 hR hH
    have aux_sym_5417 : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.aux_sym_5734 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := mul_nonneg (by positivity) aux_sym_5417
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs6017 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.aux_sym_10349 (0, 1) → u ≠ 0 →
    E.aux_sym_10349 ((u : A.F), 1) → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.aux_sym_7152 e).matrixDef_241 1 z R - z.aux_sym_181 * E.aux_sym_7793 e) -
        2 * R * (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 e) (E.aux_decl_973 e)).toReal ≤
      A.B.aux_sym_7820 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.ev u e)))
          ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))

def AuxNs5213 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.aux_sym_10349 (0, 1) → u ≠ 0 →
    E.aux_sym_10349 ((u : A.F), 1) → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 z R →
    padicValInt ℓ u * ((E.h A.aux_sym_127).matrixDef_241 1 z R - z.aux_sym_181 * ∑ v, (E.z v).aux_sym_181) - 2 * R *
        finsetSumDef_89 A E ℓ ≤
      (A.aux_sym_68 ℓ).b (E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_3878 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (s : A.F) (j : ℕ), 2 ≤ k → E.aux_sym_10349 (s, 1) →
    E.aux_decl_973 (j + 1) ≤ (aux_sym_10033.aux_sym_3244 fun i : Fin (j + 1) =>
      (E.aux_sym_347 (s, 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)).map (aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1))

def AuxNs3947 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) (s u : A.AuxStruct4) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : A.F), 1) →
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
      (A.B.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : A.F), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.aux_sym_68 ℓ).T.o) ≤
      A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end
