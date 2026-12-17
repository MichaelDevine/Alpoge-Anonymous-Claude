import Proofs.NumberField.NumberFieldMvpolyPoly108
import Proofs.WittVector.WittNumberFieldMvpolyEq5
import Proofs.MvPolynomial.MvpolyPolyPrimeLe2
import Proofs.WittVector.WittMvpolyPoly68
import Proofs.Computability.ExpComputableProd2
import Proofs.General.AuxLemmas1335
import Proofs.MvPolynomial.MvpolyCard4
import Proofs.NumberField.NumberFieldMvpolyPoly21
import Proofs.NumberField.NumberFieldMvpolyPolyLe61

noncomputable section

namespace aux_sym_4781.AuxNs6255

open aux_sym_5167 aux_sym_5167.D

theorem aux_lem_4173 {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hF : wittNumberFieldMvpolyDef_4 aux_sym_10316) (hA : wittMvpolySubmoduleDef_8)
    (hP : wittMvpolySubmoduleDef_17) {a N d J₀ Q : ℕ}
    (hO : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 (auxDef_3609 a N d) J₀ Q) :
    AuxNs5300 a N d ((aux_sym_10316 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, aux_sym_5294, m0, z, h_step_44867, M, h_step_35628, h_step_23533, h_step_31128, hz, hρ, hnx, hγ, aux_sym_7333, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, h_step_41104, hkp, -, aux_sym_6589⟩ := hO F hd J z (mvpolyDef_220 aux_sym_5294 m0) (fun _ => 0)
    (fun _ => auxDef_9966 a N + 1) (fun l => h_step_44867 * auxDef_4596 a l)
    (fun _ => d * auxDef_9966 a N * h_step_44867) M h_step_35628 h_step_23533 hz hρ
    (fun _ _ => ⟨(D.aux_le_lem_7265 a N).trans
      (D.aux_le_lem_1202 a N d), hnx, by positivity, hγ⟩) aux_sym_7333 hMk
  have hk : auxDef_6314 a N < p :=
    (D.aux_le_lem_1202 a N d).trans_lt hkp
  obtain ⟨AuxStruct77, h_step_43943, aux_sym_8036⟩ := hP a N d (auxDef_3609 a N d) p σ aux_sym_5294 m0 z h_step_44867 h_step_31128
    (D.aux_le_lem_725 a N d) fun i => by
      obtain ⟨α', β', h_step_53604, h_step_41516, h_step_41128, aux_sym_3145, hxz, hx, hm, aux_sym_398⟩ := hp p (σ i) h_step_41104 hkp
      exact hA a N p hk (aux_sym_5294.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        h_step_53604 h_step_41516 h_step_41128 aux_sym_3145 hxz hx hm aux_sym_398
  exact aux_sym_8036 (aux_sym_6589 AuxStruct77 h_step_43943)

def auxDef_8372 (B aux_sym_10515 : ℕ → ℕ) (aux_sym_10316 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  aux_sym_10316 a N d * (B (aux_sym_10515 (auxDef_3609 a N d)) +
    (B (aux_sym_10515 (auxDef_3609 a N d)) + 1) * aux_sym_10515 (auxDef_3609 a N d) + 1)

theorem aux_lem_23953 {B aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hB : cardDef_25 B)
    (hO : cardDef_132 aux_sym_10515)
    (hF : wittNumberFieldMvpolyDef_4 aux_sym_10316) (hA : wittMvpolySubmoduleDef_8) (hP : wittMvpolySubmoduleDef_17) :
    aux_sym_2011 (auxDef_8372 B aux_sym_10515 aux_sym_10316) := by
  intro a N d
  have h5 := D.aux_le_lem_3487 a N d
  have h_step_21370 := D.aux_le_lem_4412 a N d
  generalize hk : auxDef_3609 a N d = k at h5 h_step_21370
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) (hO.1 k)
  have hc : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 k (B (aux_sym_10515 k)) ((B (aux_sym_10515 k) + 1) * aux_sym_10515 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact aux_lem_4173 hF hA hP hc

theorem aux_lem_1169 : wittMvpolySubmoduleDef_8 :=
  aux_lem_13819 aux_lem_30228

def auxDef_11656 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_8372 auxDef_9532 AuxNs4956.auxDef_10304 (auxDef_8212 aux_sym_8218)

def auxDef_2584 : ℕ → ℕ → ℕ → ℕ := auxDef_11656 auxDef_4872

theorem aux_lem_5653 : aux_sym_2011 auxDef_2584 :=
  aux_lem_23953 aux_lem_18504 AuxNs4956.aux_lem_21518 aux_lem_26089
    aux_lem_1169 aux_lem_29345

theorem aux_sym_3671 : auxDef_3550 :=
  fun a N d => ⟨_, aux_lem_5653 a N d⟩

end aux_sym_4781.AuxNs6255
