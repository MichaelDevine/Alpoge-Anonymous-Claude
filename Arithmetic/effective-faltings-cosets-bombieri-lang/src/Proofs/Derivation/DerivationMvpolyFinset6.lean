module
public import Proofs.MvPolynomial.MvpolyMatrixDet147
public import Proofs.Derivation.DerivationMvpolyAlgHom8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5173
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {aux_sym_6867 : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem mvpoly_of_aeval_lem {aux_sym_879 : ℕ} (hD : ∀ t l, aux_sym_388 aux_sym_879 (aux_sym_6867 t l))
    (h_step_10580 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (aux_sym_6867 t l)) (t : T) (l : ι) :
    AuxNs302 w J 1 aux_sym_879 (MvPowerSeries.pderiv t (w l)) :=
  ⟨aux_sym_6867 t l, hD t l, by rw [pow_one, mul_comm]; exact h_step_10580 t l⟩

theorem AuxNs302.aux_decl_121 {m N b aux_sym_6023 aux_sym_879 : ℕ} (hcard : Fintype.card ι ≤ m) (aux_sym_5952 : aux_sym_388 aux_sym_6023 J)
    (hD : ∀ t l, aux_sym_388 aux_sym_879 (aux_sym_6867 t l))
    (h_step_10580 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (aux_sym_6867 t l))
    {f : MvPowerSeries T F} (h : AuxNs302 w J N b f) (t : T) :
    AuxNs302 w J (N + 2) (N + 2 * b + 2 * aux_sym_6023 + aux_sym_879 + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * aux_sym_6867 t l) := by
    intro P
    rw [AuxNs5524.mvpoly_aeval_lem_20, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← h_step_10580 t l]
    ring
  have aux_sym_5406 : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * aux_sym_5406
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * aux_sym_6867 t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * aux_sym_6867 t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), aux_sym_388 g P →
        aux_sym_388 (2 * g + aux_sym_879 + m) (∑ l, MvPolynomial.pderiv l P * aux_sym_6867 t l) := fun P hP =>
      aux_sym_388.mono (by rw [Finset.card_univ]; omega)
        (aux_sym_388.aux_sym_39 Finset.univ _ fun l _ =>
          aux_sym_388.mul (aux_sym_388.aux_decl_121 l hP) (hD t l))
    have hN : aux_sym_388 N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      mvpoly_lem_66 _ (by simpa using Nat.lt_two_pow_self.le)
    exact aux_sym_388.aux_sym_60
      (aux_sym_388.mono (by omega) (aux_sym_388.mul aux_sym_5952 (hsum A hA)))
      (aux_sym_388.mono (by omega)
        (aux_sym_388.mul (aux_sym_388.mul hN hA) (hsum J aux_sym_5952)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end AuxNs3019.AuxNs4389.AuxNs5173
