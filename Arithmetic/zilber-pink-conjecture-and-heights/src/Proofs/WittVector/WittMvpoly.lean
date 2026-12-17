import Proofs.WittVector.WittMvpolyPrime11
import Proofs.WittVector.WittMvpolyRingHomEq2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_9925 algHomDef_25 aux_lem_29088 eq_of_witt_lem_16 witt_eq_of_coeff_lem_8)

theorem aux_lem_3992 : primeCoeffDef_10 := by
  intro ι s n k τ p _ P x v _ hx aux_sym_6589
  rw [show algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => aux_sym_3790 p (fun _ : auxDef_1121 ι Unit s => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl l) *
        aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l)) P from rfl, aux_lem_29088]
  refine eq_of_witt_lem_16 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := witt_eq_of_coeff_lem_8 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ aux_sym_10288 n k τ l * WittVector.truncate n (x aux_sym_6521) ^ aux_sym_10288 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, aux_sym_6589, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ aux_sym_10288 n k τ l := by
    calc b = (WittVector.truncate n v ^ aux_sym_10288 n k τ l * WittVector.truncate n (x aux_sym_6521) ^ aux_sym_10288 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ aux_sym_10288 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end aux_sym_5167.aux_sym_10058.AuxNs5223
