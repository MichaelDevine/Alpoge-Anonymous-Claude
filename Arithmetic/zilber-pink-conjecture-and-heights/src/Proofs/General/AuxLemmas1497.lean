import Proofs.Scheme.SchemeNumberFieldMvpoly3

set_option autoImplicit false

namespace AuxNs893.AuxNs34
open aux_sym_3620

variable {k k' g g' M M' : ℕ}

theorem aux_sym_7269 (g : ℕ) : aux_sym_6058 (g + 65536) := Nat.le_add_left _ _

theorem aux_sym_224 (h : AuxNs34 k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : AuxNs34 k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : AuxNs34 k g M) (hk : k' ≤ k) (hg : g' ≤ g) : AuxNs34 k' g' M :=
  h.aux_sym_224 ((aux_le_lem_7464 k' (Nat.add_le_add_right hg _)).trans (aux_le_lem_9176 hk _))

theorem aux_sym_148 (h : AuxNs34 k g M) (h0 : 0 < M') (d : M ∣ M') : AuxNs34 k g M' := ⟨h0, h.2.trans d⟩

theorem aux_lem_104 (h : AuxNs34 k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : AuxNs34 k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem aux_decl_868 (h : AuxNs34 k g M) : aux_sym_6058 M := ((aux_sym_7269 g).E k).mono h.le

theorem aux_sym_1786 (h : AuxNs34 k g M) : g ≤ M := (aux_sym_8093 k (Nat.le_add_right _ _)).trans h.le

theorem aux_sym_302 (h : AuxNs34 (k + 1) g M) (l : Le 98 (g + 65536) g') : AuxNs34 k g' M :=
  h.aux_sym_224 (aux_eq_lem_9873 k 1 _ ▸ aux_le_lem_7464 k (aux_sym_10407 (aux_sym_7269 g) (Le.add l Le.aux_sym_373)))

theorem aux_decl_394 (h : AuxNs34 (k + 1) g M) : AuxNs34 k (g + g) M :=
  h.aux_sym_302 (Le.add (Le.aux_decl_256 (Nat.le_add_right _ _)) (Le.aux_decl_256 (Nat.le_add_right _ _)))

theorem aux_decl_289 (h : AuxNs34 (k + 1) g M) : AuxNs34 k (g + 1) M := h.aux_sym_302 (Le.add (Le.aux_decl_256 (Nat.le_add_right _ _)) Le.aux_sym_373)

theorem aux_sym_5807 {P : ℕ → Prop} (h : ∀ M, AuxNs34 k g M → P M) : aux_sym_9078.AuxNs1460 P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end AuxNs893.AuxNs34
