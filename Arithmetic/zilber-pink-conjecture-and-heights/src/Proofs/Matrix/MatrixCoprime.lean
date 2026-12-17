import Proofs.Matrix.MatrixRingHomCoprime
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixMod29
import Proofs.Matrix.MatrixSubringLe
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_7508
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (AuxNs1249)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : aux_sym_5046 n F}
variable {H : AuxNs4060 n l} {μ : Fin l → ℤ}
def coprimeDef_17 : Prop := aux_sym_4504.AuxNs3454 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → AuxStruct77 H O.toSubring ∧ ∀ A A' : aux_sym_5046 n F, aux_sym_10576 H.L A → A * A' = 1 →
    AuxStruct101 O (A * aux_sym_1158 F H μ 1 * A') → AuxStruct101 O (A * aux_sym_1158 F H (-μ) 1 * A') →
    ∃ m m', aux_sym_10576 H.L m' ∧ m' * m = 1 ∧ m' ∈ AuxStruct242 H F (aux_sym_1389 ⊤ μ) ∧ AuxStruct101 O (A * m) ∧ AuxStruct101 O (m' * A')
theorem aux_sym_3525 : coprimeDef_17 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := aux_lem_4227 n l H σ
  obtain ⟨c', h'⟩ := aux_sym_10.aux_le_lem_7140 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := aux_sym_10.aux_eq_lem_11576 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toAuxStruct77, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact aux_sym_5325 γ w a e (aux_sym_8422 (γ.map O.toSubring.subtype).two ▸ hk) (AuxStruct101.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end aux_sym_6671.aux_sym_6390.aux_sym_7508
