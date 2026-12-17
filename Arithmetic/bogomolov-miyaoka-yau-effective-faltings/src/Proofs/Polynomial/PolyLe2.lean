module
public import Proofs.Polynomial.PolyFinsetCardLe2
public import Proofs.General.TraceDefs

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R] {ν : AuxStruct2 R} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294}
include hG

namespace AuxNs1848.AuxNs5898

variable {t : AuxNs1848 s R} (ht : t.AuxNs5898 ν (G^[i] b))
include ht

theorem aux_le_lem_6667 (q : aux_sym_5642 (Fin s.β.r)) : ν.size (t.aux_sym_177 q) ≤ G^[i + 2] b := by
  unfold AuxNs1848.aux_sym_177 AuxNs1848.aux_sym_42 AuxNs4401.auxDef_7728
  exact ν.aux_sym_351 hG (ν.aux_lem_490 hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem aux_le_lem_2343 (η : s.auxDef_1933) : ν.size (t.aux_decl_415 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.aux_le_lem_111 hG
  | inr v => exact ht.branch _

theorem aux_le_lem_5911 (η : s.auxDef_1933) : ν.size (t.aux_sym_91 η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.aux_sym_95 hG
  | inr v => exact ν.aux_lem_490 hG (ht.branch _) (ht.branch _)

theorem aux_le_lem_4763 (η : s.auxDef_1933) : ν.size (t.aux_sym_8676 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.aux_sym_95 hG
  | inr v => exact ht.branch _

variable (hs : s.AuxNs5898 (G^[i] b))
include hs

theorem aux_le_lem_1197 (c : s.σ.Γ) : ν.aux_sym_3472.size (t.aux_sym_4716 c) ≤ G^[i + 10] b :=
  hs.model.aux_le_lem_1197 hG ht.core c

theorem aux_le_lem_2444 (c : s.σ.Γ) (a : s.σ.aux_sym_4509) : ν.aux_sym_3472.size (t.aux_sym_1845 c a) ≤ G^[i + 10] b :=
  hs.model.aux_le_lem_2444 hG ht.core c a

theorem aux_le_lem_9013 (η : s.auxDef_1933) : ν.aux_decl_80.size (t.auxDef_6200 η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.aux_le_lem_6656 hG (i := i)) (by omega)
  | inr v => exact hs.branch.aux_le_lem_9714 hG ht.branch

theorem aux_le_lem_2031 (η : s.auxDef_1933) : ν.aux_decl_80.size (t.aux_sym_4650 η) ≤ G^[i + 7] b := by
  unfold AuxNs1848.aux_sym_4650
  refine ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG (ht.aux_le_lem_4763 hG η)) (by omega)) ?_
  exact ν.aux_decl_80.aux_lem_490 hG (ht.aux_le_lem_9013 hG hs η) (hG.up (ν.aux_sym_7420 hG (ht.aux_le_lem_2343 hG η)) (by omega))

theorem aux_le_lem_2993 (η : s.auxDef_1933) : ν.aux_sym_3472.size (t.aux_sym_6956 η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [AuxNs1848.aux_sym_6956]
    have hd := ν.aux_decl_80.aux_sym_3250 hG (ht.aux_le_lem_1197 hG hs c)
    exact hG.up (ν.aux_sym_3472.aux_sym_32 hG hd (hG.up (hs.model.aux_le_lem_3215 hG) (by omega))) (by omega)
  | inr v =>
    simp only [AuxNs1848.aux_sym_6956]
    have aux_sym_6589 := ν.le_of_card_lem_11 hG (hG.card_le_lem_283 (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.aux_le_lem_6667 hG) v
    have hc := ν.aux_lem_23831 hG aux_sym_6589 (ht.aux_le_lem_2031 hG hs (.inr v))
    exact hG.up (ν.aux_decl_80.aux_sym_7420 hG hc) (by omega)

theorem aux_sym_288 {sc : auxDef_12251 s.σ.g → R} (aux_sym_9897 : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.auxDef_1933) :
    (t.aux_sym_288 sc η).AuxNs5898 ν (G^[i + 20] b) where
  aux_sym_4716 := hG.up (ht.aux_le_lem_1197 hG hs _) (by omega)
  poly := hG.up (ht.aux_le_lem_9013 hG hs η) (by omega)
  centre := hG.up (ht.aux_le_lem_2343 hG η) (by omega)
  radius := hG.up (ht.aux_le_lem_5911 hG η) (by omega)
  aux_sym_8676 := hG.up (ht.aux_le_lem_4763 hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.aux_sym_3472.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.aux_decl_80.aux_sym_7420 hG (ν.aux_sym_7420 hG (aux_sym_9897 c))) (by omega)
    refine hG.up (ν.aux_sym_3472.aux_sym_351 hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (aux_le_lem_1310 hG hs.model.aux_sym_2928 k.1) (by omega)
      have hp := ν.aux_sym_3472.aux_sym_32 hG (hG.up (ht.aux_sym_9082 η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (ht.aux_le_lem_2444 hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.aux_decl_80.aux_le_lem_6656 hG (i := i)) (by omega)
    · exact hG.up (ht.aux_le_lem_2993 hG hs η) (by omega)
  weight c := hG.up (hs.aux_le_lem_1952 hG c) (by omega)

end AuxNs1848.AuxNs5898

theorem AuxNs3029.AuxNs5898.aux_le_lem_2031 {κ : Type} {L : AuxNs3029 κ R} (h : L.AuxNs5898 ν (G^[i] b)) :
    ν.aux_decl_80.size L.aux_sym_4650 ≤ G^[i + 2] b := by
  unfold AuxNs3029.aux_sym_4650
  exact ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG h.aux_sym_8676) (by omega)) (ν.aux_decl_80.aux_lem_490 hG h.poly (ν.aux_sym_7420 hG h.centre))

theorem AuxNs484.AuxNs5898.aux_le_lem_363 {P : AuxNs484 R} (h : P.AuxNs5898 ν (G^[i] b)) :
    ν.aux_decl_80.size P.polyCoeffDef_32 ≤ G^[i + 2] b := by
  unfold AuxNs484.polyCoeffDef_32
  exact ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG h.lcInv) (by omega)) (ν.aux_decl_80.aux_le_lem_10105 hG h.eqn 0)

end aux_sym_5167.aux_sym_3096
