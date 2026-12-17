import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixLinearMapRingHomEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs3812
open Matrix
open aux_sym_9078 (aux_sym_6975)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem aux_decl_156 {I : Type} [Fintype I] {f : I → Matrix α (aux_sym_6975 h) ℚ} {S : Matrix (aux_sym_6975 g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem aux_sym_378 {W : aux_sym_9078.aux_sym_3628 h} (s : W ∈ aux_sym_9078.aux_sym_5808 h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (aux_sym_6975 h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : aux_sym_6975 h → ℚ,
      (P *ᵥ fun i => ((aux_sym_364 ℚ f *ᵥ x) i : ℂ)) = N *ᵥ aux_sym_9078.aux_sym_9036 W *ᵥ fun i => ((D • x) i : ℂ)) :
    aux_sym_364 ℝ f * -aux_sym_9078.aux_sym_822 W = j * aux_sym_364 ℝ f := by
  have a : P * aux_sym_364 ℂ f = (D : ℂ) • (N * aux_sym_9078.aux_sym_9036 W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : aux_sym_6975 h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (aux_sym_364 ℝ f).map Complex.ofReal = aux_sym_364 ℂ f := by ext; simp
  have b : P * (aux_sym_364 ℝ f * -aux_sym_9078.aux_sym_822 W).map Complex.ofReal = P * (j * aux_sym_364 ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      aux_eq_lem_14745 s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (aux_sym_364 ℝ f * -aux_sym_9078.aux_sym_822 W) p q) (a₂ := fun p => (j * aux_sym_364 ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem aux_sym_307 {f : Matrix α (aux_sym_6975 h) ℤ} {ρ : Matrix α α aux_sym_6885} {U : aux_sym_9078.AuxNs196 h aux_sym_6885} {u : ℕ → aux_sym_9078.AuxNs196 h ℤ}
    (e : ∀ N : ℕ+, aux_sym_3555 N U = aux_sym_364 (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : aux_sym_6975 h → ℤ),
      aux_sym_3555 N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    aux_sym_364 aux_sym_6885 f * U = ρ * aux_sym_364 aux_sym_6885 f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [aux_sym_3555, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (aux_sym_2648 : aux_sym_655) {σ} {W : aux_sym_9078.aux_sym_3628 h} {u} (mk : aux_sym_9078.AuxNs1714 σ W W u) :
    ∃ U : aux_sym_9078.AuxNs196 h aux_sym_6885, ∀ N : ℕ+, aux_sym_3555 N U = aux_sym_364 (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (aux_sym_2648.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.aux_sym_6375 N N' N'.2 d a b)

end aux_sym_9716.P.AuxNs3812
