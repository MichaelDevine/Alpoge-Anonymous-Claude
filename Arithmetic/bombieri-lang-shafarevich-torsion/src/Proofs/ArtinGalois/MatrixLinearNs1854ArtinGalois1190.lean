import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.MatrixLinear.ContainsSpecialLinearAlgClosureLoc10
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2160.MatrixLinearNs1854
open ArtinGaloisNs2890 MvPolynomial Module IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal
noncomputable section

def artinGaloisDef_1190 (σ : CoreArithmeticNs3364) : PolynomialRingsNs2312.ContainsSpecialLinear.AlgClosureLoc10 where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.artin_galois_eventually_lem_6 _).trans (σ.artin_galois_eq_zero_lem_444 ofReal_ne_top)
theorem artin_galois_iff_lem_132 (σ : CoreArithmeticNs3364) (a : σ.Q) : (artinGaloisDef_1190 σ).ArtinGaloisNs846 a ↔ ArtinGaloisNs2632 a ∧ σ.artinGaloisDef_1432 ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem artin_galois_iff_lem_274 (σ : CoreArithmeticNs3364) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ ArtinGaloisNs2632 a ∧ σ.artinGaloisDef_1432 ![1, a] ≠ ⊤ :=
  (artinGaloisDef_1190 σ).val_iff_lem_32.imp fun _ h a => (h a).trans (artin_galois_iff_lem_132 σ a)
theorem artin_galois_ne_lem_78 (σ : CoreArithmeticNs3364) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, ArtinGaloisNs2632 (a i) ∧ σ.artinGaloisDef_1432 ![1, a i] ≠ ⊤) : σ.artinGaloisDef_1432 a ≠ ⊤ :=
  (artinGaloisDef_1190 σ).artin_galois_ne_lem_78 a fun i => (artin_galois_iff_lem_132 σ _).2 (h i)

end
end MatrixLinearNs2160.MatrixLinearNs1854
