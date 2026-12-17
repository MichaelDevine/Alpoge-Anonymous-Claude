import Proofs.NumberField.NumberFieldMatrixLog4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs6244

theorem aux_lem_12051 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_eq_lem_13625 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    aux_sym_9362 F (aux_sym_8762 p e) = aux_sym_8762 ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [aux_sym_8762, aux_sym_9362]

theorem aux_eq_lem_15484 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    aux_sym_9362 F (auxDef_4167 α β e) = auxDef_4167 (α : F) (β : F) e := by
  ext i j
  simp [auxDef_4167, aux_sym_9362]

theorem aux_lem_13087 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : ℤ × ℤ} (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.aux_decl_973 (j + 1) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8762 p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.aux_decl_973 j).map (aux_sym_9362 A.F (auxDef_4167 p.2 (-p.1) j)) := by
  have off : E.aux_sym_10349 (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have aux_sym_6589 := hp.2 v
      simp only [AuxStruct29.aux_sym_378] at h aux_sym_6589
      exact aux_sym_6589 (by linear_combination -h)
  rw [aux_eq_lem_13625, aux_eq_lem_10214 hp.1, aux_eq_lem_15484, Int.cast_neg, ← E.aux_eq_lem_15587 off j,
    AuxStruct26.Sub.aux_eq_lem_36, inf_comm]

theorem aux_lem_26508 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : ℤ × ℤ} (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.aux_decl_973 (j + 1)).map (aux_sym_9362 A.F (aux_sym_8762 p (j + 1))) =
      (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    show ((E.aux_sym_5734 : ℤ) - ⌈(E.aux_sym_5734 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.aux_sym_5734 : ℝ) - j⌉ = (E.aux_sym_5734 : ℤ) - j := by
      rw [show (E.aux_sym_5734 : ℝ) - j = (((E.aux_sym_5734 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 hp, hidx, aux_eq_lem_13625]

theorem log_sum_le_of_matrix_lem_3 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toAuxStruct53.AuxNs457 S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ t S).toReal ≤ A.B.aux_sym_358 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end AuxNs6244

open AuxNs6244 in
theorem aux_lem_12925 : ∀ (_ : auxDef_446) (_ : AuxNs1596), AuxNs6244 := by
  intro hDiv h_step_54099 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.aux_decl_973 j) hc (aux_lem_12051 A E j)
  have tau := log_sum_le_of_matrix_lem_3 A (aux_sym_8762 p (j + 1)) (aux_lem_12051 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_step_54099 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [aux_lem_26508 A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (auxDef_8944 E v p) * Real.log ℓ) *
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).aux_sym_181) * padicValInt ℓ (auxDef_8944 E v p) *
        aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold aux_sym_219 AuxStruct6.aux_sym_377
  rw [aux_lem_13087 A E hp, aux_lem_26508 A E hp]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
