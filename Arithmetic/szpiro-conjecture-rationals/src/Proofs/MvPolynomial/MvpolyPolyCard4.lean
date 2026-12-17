module
public import Proofs.General.AuxLemmas601
public import Proofs.Galois.GaloisNumberFieldMvpolyLe
public import Proofs.MvPolynomial.MvpolyPolyRingHom63
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq33
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom21

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldMvpolyNs3

def auxDef_7229 (b : ℕ) : ℕ := (3 * auxDef_5330 b + 2) * (b + 1) ^ (b + 1) + 2 * auxDef_5330 b + (b + 1) * b + 2 * b + 1

theorem aux_sym_388.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : aux_sym_388 g P) (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem AuxNs4315.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : AuxNs4315 g q) (hg : g ≤ g') :
    AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem AuxNs4843.mono {γ Φ B : Type} {s : ℕ} {𝓜 : AuxNs400 γ s Φ B} {g g' : ℕ} (h : AuxNs4843 g 𝓜) (hg : g ≤ g') :
    AuxNs4843 g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem card_le_lem_309 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (auxDef_35 Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (auxDef_35 Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem aux_lem_8846 : auxDef_4750 auxDef_7229 := by
  intro aux_sym_10288 aux_sym_7575 hV d G h_step_515 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs aux_sym_4289 hdb hX aux_sym_4595 aux_sym_5952 hat ht hw hsum
  obtain ⟨𝒢, -, aux_sym_7917, cover⟩ := aux_lem_26298 (finsetDef_344 d s S) S s b
  obtain ⟨𝓖, h_step_50167, c, aux_sym_2720, hc⟩ := cover X 𝓜 aux_sym_4595
  have aux_sym_8090 : s ≤ b := aux_sym_4289.trans hdb
  have hΦ : Fintype.card (finsetDef_344 d s S) ≤ auxDef_5330 b := card_le_of_finset_lem_17 hdb aux_sym_8090 S
  have hB : Fintype.card S ≤ auxDef_5330 b :=
    (Fintype.card_le_of_injective (fun β' : S => (auxDef_11337 β' 0 : finsetDef_344 d s S))
      fun _ _ h => by simpa [auxDef_11337] using h).trans hΦ
  have hγ := card_le_lem_309 (finsetDef_344 d s S) S aux_sym_8090 hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ aux_sym_8090)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * auxDef_5330 b + 2) * (b + 1) ^ (b + 1) + 2 * auxDef_5330 b + (b + 1) * b + 2 * b + 1 = auxDef_7229 b := rfl
  generalize (3 * auxDef_5330 b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ auxDef_7229 b := by linarith [Nat.zero_le A, Nat.zero_le (auxDef_5330 b)]
  have h₅ : b ^ 2 + 1 ≤ auxDef_7229 b := by linarith [Nat.zero_le A, Nat.zero_le (auxDef_5330 b)]
  have h_step_31185 := hV _ _ _ s 𝓖 b (auxDef_7229 b) m hs (hs.trans_le aux_sym_8090) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((aux_sym_7917 𝓖 h_step_50167).mono h₄)
  have hN : 2 * (aux_sym_7575 (auxDef_7229 b) m + aux_sym_7575 (auxDef_7229 b) m * b ^ 2) ≤ 2 * auxDef_7485 auxDef_7229 aux_sym_7575 b m :=
    Nat.mul_le_mul_left 2 <|
      calc aux_sym_7575 (auxDef_7229 b) m + aux_sym_7575 (auxDef_7229 b) m * b ^ 2 = aux_sym_7575 (auxDef_7229 b) m * (b ^ 2 + 1) := by ring
        _ ≤ (aux_sym_7575 (auxDef_7229 b) m + 1) * auxDef_7229 b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, aux_sym_4240, aux_sym_9913⟩ := GaloisNumberFieldNs67.of_galois_number_field_lem_14 aux_lem_21227 aux_sym_2720 hc hX h_step_31185 hN aux_sym_5952 hat ht hw hsum
  exact ⟨H, H0, ⟨aux_sym_4240.1.trans (h_step_515 b), aux_sym_4240.2⟩, aux_sym_9913⟩

end aux_sym_5167.aux_sym_10678.AuxNs239
