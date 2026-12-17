import Proofs.WittVector.WittNumberFieldMvpoly19
import Proofs.MvPolynomial.MvpolyComputableCard

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem aux_le_lem_1374 (a N : ℕ) : 5 ≤ aux_sym_1615 a N := Nat.le_add_left 5 _

theorem aux_le_lem_7265 (a N : ℕ) : aux_decl_457 a N + 1 ≤ aux_sym_1615 a N := by
  unfold aux_sym_1615
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem aux_le_lem_1202 (a N d : ℕ) : aux_sym_1615 a N ≤ aux_sym_825 a N d := by
  unfold aux_sym_825
  nlinarith [Nat.zero_le (aux_sym_1615 a N)]

theorem aux_le_lem_725 (a N d : ℕ) : 2 * d * aux_sym_1615 a N ≤ aux_sym_825 a N d := by
  unfold aux_sym_825
  nlinarith [Nat.zero_le (aux_sym_1615 a N)]

theorem aux_le_lem_4412 (a N d : ℕ) : 5 * d ≤ aux_sym_825 a N d := by
  have := aux_le_lem_1374 a N
  unfold aux_sym_825
  nlinarith

theorem aux_le_lem_3487 (a N d : ℕ) : 5 ≤ aux_sym_825 a N d := le_trans (aux_le_lem_1374 a N) (aux_le_lem_1202 a N d)

theorem aux_lem_4173 {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hF : wittNumberFieldMvpolyDef_13 aux_sym_10316) (hA : wittPrimeDef_9) (hP : wittMvpolySubmoduleDef_11) {a N d J₀ Q : ℕ}
    (hO : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 (aux_sym_825 a N d) J₀ Q) :
    AuxNs5300 a N d ((aux_sym_10316 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, aux_sym_5294, m0, z, h_step_44867, M, h_step_35628, h_step_23533, h_step_31128, hz, hρ, hnx, hγ, aux_sym_7333, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_step_41104, hkp, -, aux_sym_6589⟩ := hO F hd J z (aux_sym_7793 aux_sym_5294 m0) (fun _ => 0) (fun _ => aux_decl_457 a N + 1)
    (fun l => h_step_44867 * wt a l) (fun _ => d * aux_decl_457 a N * h_step_44867) M h_step_35628 h_step_23533 hz hρ
    (fun j _ => ⟨le_trans (aux_le_lem_7265 a N) (aux_le_lem_1202 a N d), hnx, by positivity, hγ⟩)
    aux_sym_7333 hMk
  have hk : aux_sym_1615 a N < p := lt_of_le_of_lt (aux_le_lem_1202 a N d) hkp
  obtain ⟨AuxStruct77, h_step_43943, aux_sym_8036⟩ := hP a N d (aux_sym_825 a N d) p σ aux_sym_5294 m0 z h_step_44867 h_step_31128 (aux_le_lem_725 a N d) fun i => by
    obtain ⟨α', β', h_step_53604, h_step_41516, h_step_41128, aux_sym_3145, hxz, hx, hm, aux_sym_398⟩ := hp p (σ i) h_step_41104 hkp
    exact hA a N p hk (aux_sym_5294.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_step_53604 h_step_41516 h_step_41128 aux_sym_3145 hxz hx hm aux_sym_398
  exact aux_sym_8036 (aux_sym_6589 AuxStruct77 h_step_43943)

theorem list_le_lem_14 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515) (d k : ℕ) (hk : 5 * d ≤ k) (aux_sym_969 : 5 ≤ k) :
    ∃ 𝒯 : List AuxNs4834, (∀ T ∈ 𝒯, T.AuxNs406 ∧ T.k ≤ aux_sym_5464 (aux_sym_10515 k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.AuxNs1608 J₀ Q) →
      wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * aux_sym_5464 (aux_sym_10515 k)) (((Q + 1) * aux_sym_5464 (aux_sym_10515 k) + 1) * aux_sym_10515 k) := by
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (aux_sym_10515 k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem aux_lem_26518 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515)
    (hF : wittNumberFieldMvpolyDef_13 aux_sym_10316) (hA : wittPrimeDef_9) (hP : wittMvpolySubmoduleDef_11) : auxDef_3550 := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := list_le_lem_14 hC hO d (aux_sym_825 a N d) (aux_le_lem_4412 a N d) (aux_le_lem_3487 a N d)
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, aux_lem_4173 hF hA hP (h J₀ Q hH)⟩

end aux_sym_5167.D

namespace aux_sym_5167.D

def aux_sym_3344 (B aux_sym_10515 : ℕ → ℕ) (aux_sym_10316 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  aux_sym_10316 a N d * (B (aux_sym_10515 (aux_sym_825 a N d)) + (B (aux_sym_10515 (aux_sym_825 a N d)) + 1) * aux_sym_10515 (aux_sym_825 a N d) + 1)

theorem aux_lem_23953 {B aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hB : cardDef_25 B) (hO : cardDef_132 aux_sym_10515)
    (hF : wittNumberFieldMvpolyDef_13 aux_sym_10316) (hA : wittPrimeDef_9) (hP : wittMvpolySubmoduleDef_11) : aux_sym_2011 (aux_sym_3344 B aux_sym_10515 aux_sym_10316) := by
  intro a N d
  have h5 := aux_le_lem_3487 a N d
  have h_step_21370 := aux_le_lem_4412 a N d
  generalize hk : aux_sym_825 a N d = k at h5 h_step_21370
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  have hc : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 k (B (aux_sym_10515 k)) ((B (aux_sym_10515 k) + 1) * aux_sym_10515 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact aux_lem_4173 hF hA hP hc

end aux_sym_5167.D
