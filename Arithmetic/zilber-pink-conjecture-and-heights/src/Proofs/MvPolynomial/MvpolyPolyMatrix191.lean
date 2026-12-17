module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3
import Proofs.MvPolynomial.MvpolyPolySubmodule46

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def aux_sym_7393 (c : ℝ) (Q : AuxStruct4 K dep) : Ideal (AuxStruct4 K dep) :=
  Ideal.span {x | ∃ I : aux_sym_87 dep, aux_sym_377 p 1 I ≤ c ∧ x = D p K I Q}

theorem aux_ne_zero_lem_655 [CharP K p] [Infinite K] {y : aux_sym_384 dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleDef_85 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ aux_sym_7393 p 1 Q ∧
      Q₁ ∈ supported K {u : aux_sym_384 dep | u ≠ y} := by
  open AuxNs3267 in
  obtain ⟨x, hx, hxp⟩ := aux_lem_159 (p := p) (K := K) hy hy0
  have hdx : aux_sym_377 p 1 (Finsupp.single x 1) = aux_sym_3308 p x := by simp [finsupp_eq_lem_38]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : AuxNs2322 T := finsupp_lem_10 hy x
  have h_step_18917 (g : Polynomial (aux_sym_10349 K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← eq_of_poly_lem_185 g, aux_eq_lem_11138, hxp, mvpoly_poly_eq_lem_66]
  have aux_sym_6565 (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    aux_eq_lem_11138 _ i Q
  have aux_sym_706 : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (eq_of_mvpoly_lem_8 (y := y) Q).symm)
  have aux_sym_8921 : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      aux_sym_706 (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := aux_iff_lem_956.1 (coeff_mem_lem_3 hγ (θ K y Q).natDegree) a ha
    have h2 := aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, aux_eq_lem_14356 hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast aux_sym_8921.trans_lt hp
  haveI : CharP (aux_sym_10349 K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    AuxStruct4 K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * aux_sym_3308 p x - i), fun h =>
    hT.det_ne_zero_lem h_step_18917 aux_sym_706 hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine det_sum_mem_of_matrix_lem (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, aux_sym_6565]
    convert coeff_mem_lem_3 (y := y) (aux_mem_lem_1771 hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, aux_eq_lem_14356 hy]
  · have h_step_29846 : 0 ≤ γ := (Nat.cast_nonneg _).trans aux_sym_8921
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (aux_lt_lem_377 (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_29846
  · obtain ⟨g, hg⟩ := matrix_det_eq_of_poly_lem_3 fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.poly_le_lem_164 (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [poly_eq_lem_116, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, aux_sym_6565, eq_of_mvpoly_lem_8]
    refine Ideal.mul_mem_left _ _ (ideal_le_lem_39 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(aux_lt_lem_377 (p := p) x).le]

end aux_sym_4249.AuxNs4096.aux_sym_9450
