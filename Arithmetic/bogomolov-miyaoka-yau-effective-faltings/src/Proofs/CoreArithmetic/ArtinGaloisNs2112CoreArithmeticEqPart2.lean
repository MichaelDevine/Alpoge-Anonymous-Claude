import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem core_arithmetic_eq_lem_24692 : MatrixLinearNs2838 := by
  intro h_step_hyp_260 h_step_hyp_5488 log_height_le_lem_26 L K _ _ _ _ X n b q w hn hX hw
  refine h_step_hyp_5488 L K n (X.artin_galois_eq_lem_7100 b) (h_step_hyp_260 L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, h_eq_hyp_1350⟩ := log_height_le_lem_26 L K n (X.artin_galois_eq_lem_7100 b) (h_step_hyp_260 L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq h_eq_hyp_1350
  rw [← h_eq_hyp_1350]
  exact h

end Arithmetic2.ArtinGaloisNs2112
