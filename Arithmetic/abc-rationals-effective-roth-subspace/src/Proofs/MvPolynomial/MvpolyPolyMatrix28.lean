module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq9

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def aux_sym_7393 (c : ℝ) (Q : AuxStruct4 K dep) : Ideal (AuxStruct4 K dep) := Ideal.span {x | ∃ I : aux_sym_87 dep, aux_sym_377 p 1 I ≤ c ∧ x = D p K I Q}

theorem aux_ne_zero_lem_655 [CharP K p] [Infinite K] {y : aux_sym_384 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleDef_85 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ aux_sym_7393 p 1 Q ∧
      Q₁ ∈ supported K {u : aux_sym_384 dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := AuxNs3267.aux_lem_159 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := AuxNs3267.θ K y Q with hf
  have aux_sym_706 : f ≠ 0 := fun h => hQ (by rw [← AuxNs3267.eq_of_mvpoly_lem_8 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * aux_sym_3308 p y = 1 := by rw [AuxNs3267.aux_eq_lem_14356 hy, Pi.one_apply, one_mul]
  have hdx : aux_sym_377 p 1 (Finsupp.single x 1) = aux_sym_3308 p x := by
    rw [AuxNs3267.finsupp_eq_lem_38, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : AuxStruct4 K dep) ≠ 0 := fun h =>
      aux_sym_706 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := aux_iff_lem_956.1 (AuxNs3267.coeff_mem_lem_3 hγ f.natDegree) a ha
    have h2 := aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have aux_sym_4142 : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (AuxNs3267.aux_sym_10349 K y) p := charP_of_injective_algebraMap (algebraMap K (AuxNs3267.aux_sym_10349 K y)).injective p
  have h_step_35581 : AuxNs3267.AuxNs2322 (AuxNs3267.conj K y E) := AuxNs3267.finsupp_lem_10 hy x
  have aux_sym_5102 (g : Polynomial (AuxNs3267.aux_sym_10349 K y)) : (AuxNs3267.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← AuxNs3267.eq_of_poly_lem_185 g, AuxNs3267.aux_eq_lem_11138, hxp, AuxNs3267.mvpoly_poly_eq_lem_66]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((AuxNs3267.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : AuxNs3267.aux_sym_10349 K y), ∑ i : Fin (f.natDegree + 1), (γ - i * aux_sym_3308 p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => h_step_35581.det_ne_zero_lem aux_sym_5102 aux_sym_706 aux_sym_4142 (Subtype.ext h)
  · have aux_sym_6395 : ((M.det : AuxNs3267.aux_sym_10349 K y) : AuxStruct4 K dep) = ((AuxNs3267.aux_sym_10349 K y).val.mapMatrix M).det :=
      AlgHom.map_det (AuxNs3267.aux_sym_10349 K y).val M
    rw [aux_sym_6395]
    refine AuxNs3267.det_sum_mem_of_matrix_lem (c := fun k => (k : ℝ)) fun i k => ?_
    have := AuxNs3267.coeff_mem_lem_3 (y := y) (AuxNs3267.aux_mem_lem_1771 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← AuxNs3267.aux_eq_lem_11138] at this
  · have h_step_29846 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * aux_sym_3308 p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (aux_lt_lem_377 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := AuxNs3267.matrix_det_eq_of_poly_lem_3 fun i : Fin (f.natDegree + 1) => h_step_35581.poly_le_lem_164 f i
    rw [← AuxNs3267.poly_eq_lem_116, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, AuxNs3267.aux_eq_lem_11138, AuxNs3267.eq_of_mvpoly_lem_8]
    refine Ideal.mul_mem_left _ _ (AuxNs3267.ideal_le_lem_39 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans aux_sym_4142.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (aux_lt_lem_377 x).le

end aux_sym_4249.AuxNs4096.aux_sym_9450
