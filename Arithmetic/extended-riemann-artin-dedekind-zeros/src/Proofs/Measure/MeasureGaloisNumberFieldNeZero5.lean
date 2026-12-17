module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe36
public import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs211
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_ne_zero_lem_321 {m : ℕ} {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, h_step_49283, hlo, -, hfl, h_step_49311, -⟩⟩, -⟩, -, h_step_23016⟩ := ha
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_10751 : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (h_step_49311 P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ h_step_45884 (by omega)).trans hlo) h_step_10751
  exact fun τ => aux_sym_9833.AuxNs3631.ne_zero_of_exp_nnreal_lem (h_step_23016 τ).2.1 h_step_10953 hK hlt

theorem dist_le_lem_321 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (aux_sym_8534 : aux_sym_788) :
    sc.ω.AuxNs6603 (1 / 10) fun P => dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_27 P (aux_sym_8534.aux_sym_191 w.W)) ≤
      sc.e + √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hst : ∀ τ, AuxNs5949 m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, h_step_23016⟩ := ha
    exact (h_step_23016 τ).1
  obtain ⟨-, -, hM⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have aux_sym_2720 := aux_ne_zero_lem_321 hc ha hP
  have h_step_4308 := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
  rw [← hn] at h_step_4308
  obtain ⟨E, aux_sym_4735, aux_sym_2947⟩ := h_step_4308
  set x := R.aux_sym_3555 a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = aux_sym_4518 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.aux_sym_27 P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨aux_sym_4735, fun α τ' => (aux_sym_2947 α τ').trans (by linarith [sc.aux_sym_3445] : sc.τ / 4 ≤ sc.τ)⟩
  have h_step_23599 : w.aux_sym_27 P (aux_sym_8534.aux_sym_191 w.W) = aux_sym_8534.aux_sym_191 (w.A.res P) := by
    unfold aux_sym_788.aux_sym_191
    rw [w.aux_eq_lem_7466 hSp, w.eq_of_finset_lem_344 hSp]
  have hnB : aux_sym_2804 (aux_sym_8534.aux_sym_191 (w.A.res P)) = aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) := by
    rw [← h_step_23599]; exact (w.aux_eq_lem_16468 hSp _).2
  rw [h_step_23599]
  have h_step_50981 : ∀ i, AuxNs2909 (E i) := fun i => ((aux_iff_lem_1763 (E := fun i o => E i o)).1 (by convert aux_sym_4735)).1 i
  have h_step_12338 : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -integralNnrealFinsetDef_3 m (a i.2) ≤ aux_sym_6129 (aux_sym_8534.aux_sym_191 (w.A.res P)) (w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a i.2) (E i)) := by
    intro i
    have h_step_51589 : AuxNs5949 (AuxStruct286.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.aux_sym_345.le_of_zmod_prime_lem P h7 h_step_51589 (h_step_50981 i) aux_sym_8534
    have h_step_42243 : aux_sym_9833.Cone.aux_sym_127 P (AuxStruct286.depth sc m).n (a i.2) = integralNnrealFinsetDef_3 m (a i.2) :=
      (aux_sym_9833.eq_of_measurable_prime_lem w.aux_sym_545 P h_step_51589.1 (aux_sym_2720 i.2) le_rfl).trans (by rw [hn])
    rw [h_step_42243] at h
    exact h.trans_eq (aux_sym_876 _ _)
  have hpos : -sumDef_210 m a ≤ aux_sym_6129 c0 (aux_sym_8534.aux_sym_191 (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -integralNnrealFinsetDef_3 m (a i.2) = -sumDef_210 m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [sumDef_210]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => h_step_12338 i).trans (sum_lem_175 _ Finset.univ _)).trans_eq (aux_sym_876 _ _)
  have hnc : aux_sym_2804 c0 ≤ aux_sym_2804 x + sc.e := by
    have h_step_35581 := dist_triangle c0 (w.aux_sym_27 P x) 0
    have h_step_48525 : dist c0 (w.aux_sym_27 P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have h_step_34625 : aux_sym_2804 c0 = dist c0 0 := rfl
    have hr0 : aux_sym_2804 (w.aux_sym_27 P x) = dist (w.aux_sym_27 P x) 0 := rfl
    have hr : aux_sym_2804 (w.aux_sym_27 P x) = aux_sym_2804 x := (w.aux_eq_lem_16468 hSp _).2
    linarith
  have hdc : dist c0 (aux_sym_8534.aux_sym_191 (w.A.res P)) ≤
      √((aux_sym_2804 x + sc.e) ^ 2 + aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem, hnB]
    have h0 := aux_sym_6881 c0
    nlinarith
  calc dist (w.aux_sym_27 P x) (aux_sym_8534.aux_sym_191 (w.A.res P))
      ≤ dist (w.aux_sym_27 P x) c0 + dist c0 (aux_sym_8534.aux_sym_191 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((aux_sym_2804 x + sc.e) ^ 2 + aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a) := add_le_add h1 hdc

end aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs211
