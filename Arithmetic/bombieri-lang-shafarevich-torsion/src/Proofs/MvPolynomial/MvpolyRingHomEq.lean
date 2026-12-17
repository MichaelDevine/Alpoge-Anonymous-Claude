import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs2951

theorem aux_lem_31534 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : aux_sym_3711 s r φ) (c : γ → R)
    (x : aux_sym_758 s r φ → R) (z : AuxNs117 s r φ R)
    (hν : ∀ l k, z.ν l k = aux_sym_636 c x (aux_sym_7892 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    aux_sym_636 c x (P.aux_sym_288 (auxDef_10086 (γ := γ)) j l k) = P.aux_sym_288 z j l k := by
  unfold aux_sym_3711.aux_sym_288
  split_ifs <;> simp [auxDef_10086, hν]

end AuxNs2951

theorem aux_lem_5940 : AuxNs2951 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨AuxNs2951.aux_lem_31534 P c x z hν, fun j => ?_⟩
  rw [detDef_24, RingHom.map_det]
  congr 1
  ext a b
  simp [AuxNs2951.aux_lem_31534 P c x z hν]

end aux_sym_5167.AuxNs1036
