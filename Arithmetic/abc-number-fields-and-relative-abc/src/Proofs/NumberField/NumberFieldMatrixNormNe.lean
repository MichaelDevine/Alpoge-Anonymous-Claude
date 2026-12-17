import Proofs.NumberField.NumberFieldMatrixLog8
import Proofs.NumberField.NumberFieldNnreal9
import Proofs.NumberField.NumberFieldMatrixLog12
import Proofs.NumberField.NumberFieldMatrixLog10
import Proofs.NumberField.NumberFieldMatrixEnnrealEq4
import Proofs.NumberField.NumberFieldMatrixLog9
import Proofs.Matrix.MatrixFinsetEq3
import Proofs.Prime.PrimeLogFinsupp

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs661
variable {A : AuxStruct6} {k : ℕ}

theorem aux_ne_lem_9 (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 e) (E.aux_decl_973 e) ≠ ⊤ := by
  have sum := A.dg.summable (AuxNs4651.ev 0 e) (E.aux_decl_973 e) (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_le_of_finset_lem_32 (aux_sym_4697 : AuxNs2064.AuxNs3947) (E : A.B.AuxNs3693 k) {s u : A.AuxStruct4} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.aux_sym_10349 (0, 1)) (h1 : E.aux_sym_10349 ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.auxDef_13309 ℓ (u ^ G) ((E.aux_sym_347 (0, 1)).step a)
        ((E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      AuxNs2064.finsetSumDef_89 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.auxDef_13309 ℓ (u ^ G) ((E.aux_sym_347 (0, 1)).step a)
    ((E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 := E.aux_eq_lem_13012 h0 ▸ E.aux_lem_3719 h0.1
  have hI1 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((s : A.F), 1)) E.aux_sym_5734 := E.aux_eq_lem_13012 h1 ▸ E.aux_lem_3719 h1.1
  have h_step_36882 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.aux_sym_5734)).image (fun j : ℕ => (E.aux_sym_5734 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.aux_sym_5734 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.aux_sym_5734 : ℝ) := by exact_mod_cast h
      have e0 : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.aux_sym_347 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.aux_sym_347 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.aux_sym_5734 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AuxNs4244.auxDef_13309, e0, e1]
      rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.aux_sym_5734 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.aux_sym_5734 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.aux_sym_5734 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.aux_sym_347 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AuxNs4244.auxDef_13309, e0]
      rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 (((A.B.aux_sym_2528 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have aux_sym_7472 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734),
      f ((E.aux_sym_5734 : ℤ) - j) ≤ (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))).toReal := by
    intro j _
    have aux_sym_5024 := aux_sym_4697 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, AuxNs4244.auxDef_13309]
    push_cast
    exact ENNReal.toReal_mono (aux_ne_lem_9 E ℓ (j + 1)) aux_sym_5024
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), f ((E.aux_sym_5734 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1))
        (E.aux_decl_973 (j + 1))).toReal :=
        Finset.sum_le_sum aux_sym_7472
    _ = AuxNs2064.finsetSumDef_89 A E ℓ := rfl

theorem aux_le_lem_7763 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        aux_sym_10964 2000 k R H := by
  have aux_sym_5417 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold aux_sym_10964
  push_cast at aux_sym_5417 hsq ⊢
  nlinarith [mul_nonneg hsq aux_sym_5417]

end AuxNs661

open AuxNs661 in
theorem aux_lem_952 (h_step_5812 : AuxNs2064.AuxNs5136) (aux_sym_4697 : AuxNs2064.AuxNs3947) : sumDef_19 := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.aux_sym_10349 (0, 1) := by
    have h := AuxNs3802.AuxNs1164.aux_sym_90 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.aux_sym_10349 ((s : A.F), 1) := AuxNs3802.AuxNs1164.aux_sym_90 C hsN
  have h_step_11699 : C.aux_sym_347 0 = C.E.aux_sym_347 (0, 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347]
  have h_step_10213 : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  set aux_sym_953 : ℝ := ∑ v, A.D (z v) - A.D (C.aux_sym_347 0) + aux_sym_10964 2000 k R H with h_step_41642
  set f : ℤ → ℝ := fun a => A.B.normLogSumDef q (u ^ G) ((C.aux_sym_347 0).step a)
      ((C.aux_sym_347 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ aux_sym_953 := by
    classical
    set S := (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_step_5812 A C.E h0 S
    rw [h_step_10213, C.aux_sym_7207] at hT
    simp only [C.aux_sym_5829] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.auxDef_13309 ℓ (u ^ G) ((C.E.aux_sym_347 (0, 1)).step a)
            ((C.E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AuxNs4244.normLogSumDef, Finset.mul_sum, AuxStruct6.AuxStruct209.aux_sym_347, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * AuxNs2064.finsetSumDef_89 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_finset_lem_32 aux_sym_4697 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, AuxNs2064.finsetSumDef_89 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ aux_sym_953 := by
          rw [h_step_41642, h_step_11699]
          linarith [aux_le_lem_7763 k R H]
  have aux_sym_8036 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => aux_sym_953) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs2549

theorem aux_le_lem_4474 (e : ℕ) (k : Unit) (i : Fin e) : (AuxNs4651.ev 0 e k i).natAbs ≤ 1 := by
  rw [AuxNs4651.aux_eq_lem_10329]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end AuxNs2549

theorem aux_lem_32985 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_4492 := by
  intro h_step_48409 A e S hS
  have h := h_step_48409 A (AuxNs4651.ev 0 e) S 1 hS one_ne_zero (AuxNs2549.aux_le_lem_4474 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs2890

theorem aux_lem_12051 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_le_lem_10627 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem aux_le_lem_9271 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (aux_sym_8762 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [aux_sym_8762, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem aux_lem_26508 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : ℤ × ℤ}
    (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.aux_decl_973 (j + 1)).map (aux_sym_9362 A.F (aux_sym_8762 p (j + 1))) =
      (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    show ((E.aux_sym_5734 : ℤ) - ⌈(E.aux_sym_5734 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.aux_sym_5734 : ℝ) - j⌉ = (E.aux_sym_5734 : ℤ) - j := by
      rw [show (E.aux_sym_5734 : ℝ) - j = (((E.aux_sym_5734 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 hp, hidx]
  exact congrArg (fun t => (E.aux_decl_973 (j + 1)).map t) (eq_of_ring_hom_lem_368 (Int.castRingHom A.F) p (j + 1))

end AuxNs2890

open AuxNs2890 in
theorem aux_lem_17909 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_3456 := by
  intro h_step_48409 A k E p j hcop hp hj
  have pos := aux_le_lem_10627 hcop
  have K := h_step_48409 A (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (aux_lem_12051 A E (j + 1)) (pow_ne_zero j (by omega)) (aux_le_lem_9271 p j)
  rw [aux_lem_26508 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : aux_sym_9945 (j + 1 + 1) ≤ aux_sym_9945 (4 * E.aux_sym_5734 + 1) := aux_lem_27594 (by omega)
  have h₀ := aux_le_lem_949 (4 * E.aux_sym_5734 + 1)
  have hK : aux_sym_219 A (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j)) * (j * ht p) + 2 * aux_sym_9945
          (j + 1 + 1) := by
    unfold aux_sym_219
    rw [ht, aux_lem_26508 A E hp j]
    exact K
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4378
open aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116

theorem aux_le_lem_6318 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem aux_le_lem_1809 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (aux_sym_10033.matrixDef_155 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold aux_sym_10033.matrixDef_155
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := aux_le_lem_6318 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem aux_le_lem_751 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (aux_sym_10033.matrixDef_174 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold aux_sym_10033.matrixDef_174
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := aux_le_lem_6318 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : AuxStruct6) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem aux_sym_1172 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 A.F (s * t) =
    aux_sym_9362 A.F s * aux_sym_9362 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrix_lem_40 [DecidableEq ι] (q : ℤ) : aux_sym_9362 A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem eq_of_matrix_lem_201 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (aux_sym_9362 A.F l)).map (aux_sym_9362 A.F t) = S := by
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_1172, h, matrix_lem_40,
    AuxStruct26.Sub.eq_of_matrix_lem_555 (Int.cast_ne_zero.2 hq).isUnit, AuxStruct26.Sub.aux_lem_78]

theorem aux_eq_lem_10012 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F l) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.aux_eq_lem_255, ← aux_sym_1172, h, matrix_lem_40,
    AuxStruct26.Sub.eq_of_matrix_lem_911 (Int.cast_ne_zero.2 hq).isUnit, AuxStruct26.Sub.aux_lem_27450, inf_bot_eq,
        AuxStruct26.Sub.eq_of_matrix_lem_14]

theorem le_of_matrix_lem_183 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (aux_sym_9362 A.F l) ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_255, ← AuxNs4526.eq_of_matrix_lem_694, ← aux_sym_1172,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show aux_sym_9362 A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    AuxStruct26.Sub.matrix_eq_lem]
  exact le_top

theorem le_of_matrix_lem_96 [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l))) :
    padicValInt ℓ q * aux_sym_3844.aux_sym_6360 S ≤ (A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l))).toReal := by
  have aux_sym_8036 : A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have aux_sym_8119 : (S.map (aux_sym_9362 A.F l)).map (aux_sym_9362 A.F s) = S := by
    simpa using eq_of_matrix_lem_201 A one_ne_zero (by rw [hs, one_smul]) S
  have e := aux_lem_15444 aux_lem_10123 A ℓ t (q • s) (S.map (aux_sym_9362 A.F l)) (le_of_matrix_lem_183 A h hs S)
  rw [e, aux_lem_23124 aux_lem_10123 A ℓ q s _ hq, aux_sym_8119] at aux_sym_8036 ⊢
  rw [ENNReal.toReal_add (fun h' => aux_sym_8036 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_le_of_matrix_lem [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l))) :
    aux_sym_3844.aux_sym_6360 S * Real.log |(q : ℝ)| ≤ A.B.aux_sym_358 t (S.map (aux_sym_9362 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ t (S.map (aux_sym_9362 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((log_lem q).mul_left (aux_sym_3844.aux_sym_6360 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (le_of_matrix_lem_96 A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem aux_le_lem_4132 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem aux_le_lem_4379 (h_step_48409 : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toAuxStruct53.AuxNs457 S) :
    A.dg.deg (S.map (aux_sym_9362 A.F l)) ≤ A.dg.deg S - aux_sym_3844.aux_sym_6360 S * Real.log (c.natAbs : ℝ) + 2 * aux_sym_9945
        (2 * e + 1) := by
  have hX : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F l)) := AuxStruct26.AuxNs457.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_step_48409 A t (S.map (aux_sym_9362 A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [aux_eq_lem_10012 A hq h, eq_of_matrix_lem_201 A hq h, (aux_lem_17505 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_le_of_matrix_lem A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := aux_le_lem_4132 e (L := aux_sym_3844.aux_sym_6360 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [AuxStruct26.Sub.aux_eq_lem_13290 S ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end AuxNs4378

open AuxNs4378 in
theorem aux_lem_33113 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_446 := by
  intro h_step_48409 A p e S hcop hS
  obtain ⟨s, hs⟩ := aux_sym_10033.matrix_eq_lem_318 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := aux_le_lem_4379 A h_step_48409 hc hs (aux_sym_10033.aux_eq_lem_16648 _ _ e)
      (aux_le_lem_1809 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := aux_le_lem_4379 A h_step_48409 hc hs (aux_sym_10033.aux_eq_lem_429 _ _ e)
      (aux_le_lem_751 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end
