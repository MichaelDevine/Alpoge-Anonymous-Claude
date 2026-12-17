import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixComplexEventually
import Proofs.Matrix.MatrixComplexDeriv10
import Proofs.MvPolynomial.MvpolyMatrixFinrankLe3
import Proofs.MvPolynomial.MvpolyPolyFinrankEqZero2
import Proofs.NumberField.NumberFieldMatrixComplexLe
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero9

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem of_ring_hom_complex_lem_64 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : aux_sym_6119 (Fin g) r → k} (h : AuxNs2290 ζ D ⊤ y) :
    AuxNs2290 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → aux_sym_6119 (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → aux_sym_6119 (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_eq_zero_of_mvpoly_complex_lem_14 (z : r ≠ 0) {D : ℕ} {y : aux_sym_6119 (Fin g) r → ℂ} (h : AuxNs2290 (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (aux_sym_6119 (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ complexDef_413 g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (aux_sym_4191.H.aux_iff_lem_2044 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (aux_sym_6674 z x).1 (fun Ω s => (hx (aux_sym_8261 r Ω)).symm.trans (aux_sym_3715.aux_sym_5777.eval_eq_zero_of_mvpoly_complex_lem_7 (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • aux_sym_8261 r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem mem_of_mvpoly_finrank_lem_3 (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (AuxNs30 g) + 1) → aux_sym_6119 (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ complexDef_413 g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : aux_sym_6119 (Fin g) r → ℂ}
    (p : aux_sym_3755 (y · ≠ 0)) (h : AuxNs2290 (ex (1 / r ^ 2)) D ⊤ y) : y ∈ complexDef_413 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := aux_nonempty_lem_62 (g := g)
  have im := fun u (s : u ∈ {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)}) => complex_deriv_injective_lem ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : AuxNs30 g | aux_sym_4990 (aux_sym_10448 u)}, aux_decl_458 r u ∈ complexDef_413 g r := fun u s => aux_eq_lem_13514 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, aux_sym_6695, hI⟩ := aux_sym_3715.aux_sym_5777.mvpoly_complex_lem_9 o c ⟨u₀, s₀⟩ (complex_lem_169 (r := r))
  obtain ⟨w, hw⟩ := aux_sym_3715.aux_sym_5777.complex_eval_eq_zero_of_deriv_lem (complex_lem_169 u₀ s₀) (im u₀ s₀)
  have a := aux_sym_3715.aux_sym_5777.aux_sym_23 aux_sym_6695 D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [aeval_eval_eq_of_mvpoly_lem_4]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => eval_eq_zero_of_mvpoly_complex_lem_14 z h k (by
        rw [← aux_eq_lem_13514]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using aux_ne_zero_lem_452 ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine aux_decl_184 d z ?_ p
  rw [← aux_eq_lem_13514]
  refine aux_sym_4807 o c complex_lem_169 im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, aux_decl_458] using b₂
  · rw [aux_eq_lem_13514] at k ⊢
    refine aux_decl_184 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem ne_zero_of_matrix_complex_lem_17 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : aux_sym_4990 Ω) :
    aux_sym_3755 fun b : aux_sym_6119 (Fin g) r => aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) ≠ 0 := aux_ne_zero_lem_452 ((by norm_num : 2 ∣ 8).trans d) z s

open aux_sym_4191.H in
theorem ring_hom_complex_ne_zero_lem : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : aux_sym_6119 (Fin g) r → k, aux_sym_3755 (y · ≠ 0) →
      AuxNs2290 ζ (D (g + r)) ⊤ y → AuxNs796 e y := by
  obtain ⟨A, aux_sym_10311, hA⟩ := aux_sym_3750
  obtain ⟨B, aux_sym_519, hB⟩ := le_of_computable_lem aux_sym_10311
  have q := aux_lem_26101.mul aux_lem_26101
  refine ⟨_, ((q.add (aux_lem_6600 2)).mul (((aux_sym_519.aux_decl_411.mul (q.add (aux_lem_6600 3))).pow (q.add (aux_lem_6600 1))).add
    (aux_lem_6600 1))).1, fun g r k _ e ζ h_step_6212 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := mem_of_mvpoly_finrank_lem_3 d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := aux_sym_3715.aux_sym_5777.mvpoly_complex_ne_zero_of_lin_indep_lem (fun u : complexDef_413 g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (AuxNs30 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (h_step_6212 ▸ of_ring_hom_complex_lem_64 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, aux_sym_8261]

end aux_sym_4240.K.aux_sym_2504

end
