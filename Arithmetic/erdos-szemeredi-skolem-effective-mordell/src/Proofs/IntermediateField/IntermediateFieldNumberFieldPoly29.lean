module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.General.TraceDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe27
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly50
public import Proofs.NumberField.NumberFieldPolyAlgHom

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

theorem AuxNs1083.AuxNs5898.aux_decl_225 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b) {V : AuxNs1083 hT s d Ω}
    (hV : V.AuxNs5898 b) (o : Ω) (η : s.auxDef_1933) {sc : auxDef_12251 s.σ.g → (V.X o).F}
    (aux_sym_9897 : ∀ c, (auxDef_6454 (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : AuxNs1363 (auxDef_12251 s.σ.g) s.auxDef_3911 (V.X o).F}
    (ht : t.AuxNs3658 ((V.C o).aux_sym_288 η) fun c => sc c • (V.C o).aux_decl_524 (V.f o) η c) :
    t.AuxNs5898 (auxDef_6454 (V.X o).F (V.J o)) (aux_sym_1727^[6] G b) := by
  have hH : aux_sym_8606 (aux_sym_1727^[5] G) := hG.aux_sym_9103 5
  have hC : (V.C o).AuxNs193 (V.J o) ((aux_sym_1727^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact AuxStruct320.AuxNs5898.aux_lem_377 hG hs hd hV.aux_sym_3527 o
  have h1 : b ≤ (aux_sym_1727^[5] G)^[1] b := hH.aux_sym_224 1 le_rfl
  have h12 : (aux_sym_1727^[5] G)^[1] b ≤ (aux_sym_1727^[5] G)^[12] b := hH.aux_sym_3857 (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).auxDef_11353 (V.J o) (s.auxDef_10157 η) ((aux_sym_1727^[5] G)^[2] b)
      ((V.C o).aux_decl_524 (V.f o) η c) := fun c =>
    (AuxNs3311.AuxNs193.aux_decl_524 hG (hs.mono h1) hC (s.auxDef_10157 η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.aux_le_lem_10429 (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).auxDef_11353 (V.J o) (s.auxDef_10157 η) ((aux_sym_1727^[5] G)^[12] b)
      (sc c • (V.C o).aux_decl_524 (V.f o) η c) :=
    fun c => (AuxNs4991.smul hH (hL c) (hH.aux_sym_224 2 (aux_sym_9897 c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).aux_sym_288 η).AuxNs19 (sc c • (V.C o).aux_decl_524 (V.f o) η c) := fun c =>
    (((V.C o).aux_lem_7610 (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have h_step_692 := hC.mono h12
  have h_step_25224 : s.AuxNs5898 ((aux_sym_1727^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (auxDef_12251 s.σ.g) ≤ (aux_sym_1727^[5] G)^[12] b :=
    hH.up (card_le_lem_273 hH (i := 0) hs.model.aux_sym_2928) (by norm_num)
  have hT : s.auxDef_3911 ≤ (aux_sym_1727^[5] G)^[12] b := hH.up (AuxNs1294.AuxNs5898.aux_le_lem_9500 hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.aux_le_lem_2422 (k := 5) (n := 13) (by norm_num)
      (hG.aux_le_lem_10429 (k := 2) (l := 5) (i := 12) (by norm_num)
        (AuxNs3311.AuxNs193.aux_le_lem_9891 hG h_step_25224 h_step_692 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.aux_le_lem_2422 (k := 5) (n := 13) (by norm_num)
      (hG.aux_le_lem_10429 (k := 2) (l := 5) (i := 12) (by norm_num)
        (AuxNs3311.AuxNs193.prod_le_of_card_lem hG h_step_692 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end aux_sym_5167.aux_sym_3096
