import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs1627

variable {ι : Type} {dep : ι → ℕ}

def auxDef_4976 {R : Type} [One R] (u : ι → R) : AuxStruct196 dep → R
  | (_, false) => 1
  | (β, true) => u (G.aux_sym_788.aux_sym_73 β)

theorem aux_lem_28705 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : AuxStruct196 dep) :
    IsUnit (auxDef_4976 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrix_lem_107 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (AuxNs265 p))
    (c : σ → AuxNs265 p) (hc : ∀ α, IsUnit (c α)) (hw : AuxNs564 w) :
    AuxNs564 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold AuxNs564
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end AuxNs1627

open AuxNs1627 in
theorem aux_lem_26688 : auxDef_11592 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => auxDef_4976 u α * P.2 (K.aux_sym_6674 (AuxStruct196 dep) α l),
    matrix_lem_107 _ _ (aux_lem_28705 hu) (((hR K).1 (AuxStruct196 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.aux_sym_53 dep y fun α l => auxDef_4976 u α * P.2 (K.aux_sym_6674 (AuxStruct196 dep) α l)) =
      Matrix.of fun α l => auxDef_4976 u α * P.2 (auxDef_5215 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.aux_sym_53, auxDef_5215, auxDef_4976, ← hy]
      ring
    · rfl
  simp only [auxDef_2123, aux_sym_4865, AuxNs218.aux_sym_283, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).aux_sym_5969.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (aux_lem_28705 hu))

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
