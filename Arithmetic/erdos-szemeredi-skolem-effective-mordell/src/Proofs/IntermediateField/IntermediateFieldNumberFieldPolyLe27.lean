module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly49
import Proofs.NumberField.NumberFieldPolyFinsetMem
import Proofs.NumberField.NumberFieldDerivationPoly2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (h : C.AuxNs193 J b)
include hG hs h

omit hs h in
private theorem aux_le_lem_9382 {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ aux_sym_1727^[k] G b :=
  hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 hn hx) hk

omit hs in
private theorem aux_lem_960 {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.auxDef_11353 J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.auxDef_11353 J c' (G^[i + 11] b) w :=
  AuxNs4991.trans hG hw ((h.aux_sym_10431 c' c).mono (hG.aux_sym_224 i le_rfl)) ((h.aux_sym_2797 c' c).mono (hG.aux_sym_224 i le_rfl))

omit hs in
private theorem aux_lem_27795 (c c' : s.σ.Γ) : C.auxDef_11353 J c (G^[14] b) (C.aux_sym_382 c') :=
  AuxNs4991.poly_lem_2 hG (i := 4) ((h.aux_sym_10431 c c').mono (hG.aux_sym_224 4 le_rfl))
    ((h.aux_sym_2797 c c').mono (hG.aux_sym_224 4 le_rfl)) ((auxDef_6454 X.F J).aux_decl_80.aux_sym_3250 hG (i := 0) (h.aux_sym_4716 c'))

omit hs in
theorem AuxNs193.aux_sym_382 (c c' : s.σ.Γ) : C.auxDef_11353 J c (aux_sym_1727 G b) (C.aux_sym_382 c') :=
  (aux_lem_27795 hG h c c').mono (aux_le_lem_9382 hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem aux_lem_5436 (c : s.σ.Γ) (η : s.auxDef_1933) : C.auxDef_11353 J c (G^[7] b) (C.auxDef_5747 η) := by
  rcases η with c' | v
  · exact (h.aux_sym_10431 c c').mono (hG.aux_sym_224 7 le_rfl)
  · have hπ : C.auxDef_11353 J c (G^[5] b) (aeval (C.aux_sym_10431 s.σ.aux_decl_918) C.π) :=
      AuxNs4991.aeval hG (i := 0) (h.aux_sym_10431 c _) h.poly
    have ha : (auxDef_6454 X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.aux_sym_224 5 (h.value _)
    have hd : (auxDef_6454 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((auxDef_6454 X.F J).aux_lem_490 hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact AuxNs4991.aux_decl_448 hG (AuxNs4991.aux_sym_60 hG hπ (AuxNs4991.const ha)) (AuxNs4991.const hd)

private theorem aux_lem_24897 (c : s.σ.Γ) (η : s.auxDef_1933) : C.auxDef_11353 J c (G^[15] b) (C.auxDef_12983 η) := by
  rcases η with c' | v
  · exact AuxNs4991.pow hG (aux_lem_27795 hG h c c') (hG.up (hs.model.aux_le_lem_3215 hG (i := 0)) (by omega))
  · have hr : ∀ q, (auxDef_6454 X.F J).size (AuxNs150.auxDef_3910 C.a q) ≤ G^[2] b := fun q => by
      unfold AuxNs150.auxDef_3910
      exact (aux_le_lem_1397 _ _).trans (hG.aux_sym_266 ((auxDef_6454 X.F J).aux_lem_490 hG (i := 0) (h.value _) (h.value _))
        ((auxDef_6454 X.F J).aux_lem_490 hG (i := 0) (h.value _) (h.value _)))
    have hp := (auxDef_6454 X.F J).le_of_card_lem_11 hG (hG.up (hG.card_le_lem_283 (i := 0) hs.branch.values) (by omega)) hr v
    exact (AuxNs4991.aeval hG (i := 7) (aux_lem_5436 hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem aux_lem_27134 (c : s.σ.Γ) (η : s.auxDef_1933) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.AuxNs5980 J e (la s.σ.aux_decl_918) k (G^[5] b) t) : C.auxDef_11353 J c (G^[55] b) ((C.aux_sym_288 η).triv k t) := by
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G s.σ.aux_decl_918) ≤ G^[15] b := hG.aux_sym_224 15 (h.aux_sym_4716 _)
  have hr := (C.aux_sym_4741 s.σ.aux_decl_918).aux_lem_11925.of_derivation_lem_121 hG hE (aux_sym_1376 X.F X.x)
    ((aux_lem_5436 hG h s.σ.aux_decl_918 η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.auxDef_11353 J s.σ.aux_decl_918 (G^[41] b) (C.auxDef_12983 η) :=
    (aux_lem_24897 hG hs h s.σ.aux_decl_918 η).mono (hG.up le_rfl (by omega))
  have hw := AuxNs4991.mul hG (i := 43)
    (AuxNs4991.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (AuxNs4991.pow hG hM hk'))
    ((AuxNs4991.pow hG (AuxNs4991.aux_decl_130 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.aux_sym_288 η).triv k t = t / aux_sym_1376 X.F X.x (C.aux_sym_10431 s.σ.aux_decl_918) ^ k * C.auxDef_12983 η ^ k *
      (aux_sym_1376 X.F X.x (C.auxDef_5747 η) / aux_sym_1376 X.F X.x (C.aux_sym_10431 s.σ.aux_decl_918))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.aux_ne_zero_lem_1107 η
    have h0 := (C.aux_sym_4741 s.σ.aux_decl_918).aux_sym_356.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.aux_eq_lem_15035, AuxNs3311.aux_sym_288]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact aux_lem_960 hG h (i := 44) hw c

theorem AuxNs193.triv (c : s.σ.Γ) (η : s.auxDef_1933) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.AuxNs5980 J e (la s.σ.aux_decl_918) k b t) : C.auxDef_11353 J c (aux_sym_1727^[3] G b) ((C.aux_sym_288 η).triv k t) :=
  (aux_lem_27134 hG hs h c η (hG.aux_sym_224 5 hk) (ht.mono (hG.aux_sym_224 5 le_rfl))).mono
    (aux_le_lem_9382 hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem AuxNs193.aux_decl_524 (c : s.σ.Γ) (η : s.auxDef_1933) {f : auxDef_13761 s.σ.g → X.K}
    (hf : ∀ a, X.AuxNs5980 J e (la s.σ.aux_decl_918) a.1.1 b (f a)) (a : auxDef_12251 s.σ.g) :
    C.auxDef_11353 J c (aux_sym_1727^[4] G b) (C.aux_decl_524 f η a) := by
  refine AuxNs4991.mono ?_ (aux_le_lem_9382 hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact aux_lem_27134 hG hs h c η (aux_le_lem_1310 hG (i := 0) hs.model.aux_sym_2928 a.1) ((hf a).mono (hG.aux_sym_224 5 le_rfl))
  · exact (h.aux_sym_2797 c _).mono (hG.aux_sym_224 55 le_rfl)
  · exact (aux_lem_24897 hG hs h c η).mono (hG.up le_rfl (by omega))

end AuxNs3311

end aux_sym_5167.aux_sym_3096
