module
public import Proofs.Measure.MeasurableMeasureIntegrable40
public import Proofs.ZMod.ZmodPrimeNnreal14
import Proofs.Measure.MeasureZmodPrimeDefs4

@[expose] public section
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

structure aux_sym_10109 (D : AuxNs413 W) where
  Z : (ℝ → ℝ≥0) → ∀ j, aux_sym_6687 W j
  aux_sym_9678 : 7 ≤ p
  zero : ∀ γ E, aux_sym_8188 p γ → AuxNs2909 E → Z γ 0 E = 0
  aux_sym_2841 : ∀ γ j, aux_sym_8188 p γ → AuxStruct273 (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, aux_sym_8188 p γ → AuxNs2909 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), aux_sym_8188 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  aux_sym_3679 : ∀ γ j E, aux_sym_8188 p γ → AuxNs2909 E → aux_sym_7087 (aux_sym_6141 W j E) (Z γ j E) (nnreal_aux_3 D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, aux_sym_8188 p γ → aux_sym_8188 p γ' → j ≤ n → j' ≤ n → AuxNs2909 E →
    aux_sym_6129 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ'
  mass : ∀ γ j E, aux_sym_8188 p γ → AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (Z γ j E) = j * integralPrimeNnrealDef_3 p γ
  link : ∀ η l, aux_sym_1256.aux_sym_5591 p η l → aux_sym_3054 η l ⊆ aux_decl_165 p → ∀ (L : AuxNs896 D η l) j E, AuxNs2909 E → Z (aux_sym_6937 η l) j E = L.G j E

abbrev aux_sym_10109.G {D : AuxNs413 W} (S : aux_sym_10109 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : aux_sym_6687 W n := (S.Z γ j).up n

variable [W.IsDense] {D : AuxNs413 W}

theorem aux_lem_6710 (D : AuxNs413 W) (hp : 7 ≤ p) : Nonempty (aux_sym_10109 D) := by
  classical
  let A := fun γ (h : aux_sym_8188 p γ) => (AuxNs4085.aux_nonempty_lem_114 D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, aux_sym_6687 W j := fun γ => if h : aux_sym_8188 p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : aux_sym_8188 p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    aux_sym_9678 := hp
    zero γ E h hE := eq h ▸ (A γ h).aux_sym_256 hE
    aux_sym_2841 γ j h := eq h ▸ (A γ h).aux_sym_2841 j
    unit γ j β E h hE := eq h ▸ (A γ h).aux_sym_303 β hE
    sh γ n j j' i h := eq h ▸ (A γ h).aux_sym_76 i
    aux_sym_3679 γ j E h hE := eq h ▸ (A γ h).aux_sym_3679 hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).aux_decl_156 (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).aux_sym_127 hE
    link η l h hI L j E hE := eq (aux_lem_17675 hI) ▸ (A _ (aux_lem_17675 hI)).eq_of_zmod_lem_353 (AuxNs4085.aux_lem_15766 h hI L) hE }⟩

end aux_sym_4249.AuxNs4096
