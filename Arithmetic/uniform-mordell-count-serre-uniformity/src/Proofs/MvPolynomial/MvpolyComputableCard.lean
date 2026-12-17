module
public import Proofs.WittVector.WittNumberFieldMvpolyEq2
public import Proofs.Computability.Computable13

@[expose] public section

namespace aux_sym_5167
open aux_sym_349

def auxDef_12660 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (d t : ℕ) : ℕ := aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))
def auxDef_7946 (B aux_sym_10515 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  aux_sym_5446 cF d t (B (aux_sym_10515 (auxDef_12660 s aux_sym_2417 kf d t))) ((B (aux_sym_10515 (auxDef_12660 s aux_sym_2417 kf d t)) + 1) * aux_sym_10515 (auxDef_12660 s aux_sym_2417 kf d t))
def auxDef_7001 (B aux_sym_5464 : ℕ → ℕ) (k : ℕ) : ℕ := (B (aux_sym_5464 k) + B (aux_sym_5464 k) + 1) * aux_sym_5464 k
def auxDef_11603 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def auxDef_6090 (B : ℕ → ℕ) : Prop := ∀ T : AuxNs4834, T.AuxNs406 → T.AuxNs1608 (B T.k) (B T.k)
def cardDef_25 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → AuxStruct12 ι κ φ n s k (B k) (B k)
def auxDef_8966 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) : Prop := ∀ l, auxDef_1961 s l (aux_sym_2417 l) (kf l)

theorem AuxStruct12.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : AuxStruct12 ι κ φ n s k J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : AuxStruct12 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 aux_sym_10106
  have aux_sym_4420 : ∀ {f : MvPolynomial ι ℤ}, AuxNs296 k Q₁ J f → AuxNs296 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (aux_le_lem_8631 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 aux_sym_5952).trans h1) h2 (fun i => ⟨aux_sym_4420 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨aux_sym_4420 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 aux_sym_10106

theorem aux_lem_27661 {B aux_sym_5464 : ℕ → ℕ} (aux_sym_8287 : Monotone B) (hM : auxDef_6090 B) (hC : cardListDef aux_sym_5464) :
    cardDef_25 (auxDef_7001 B aux_sym_5464) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 aux_sym_10106
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 aux_sym_10106
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (aux_sym_8287 (hT T hT').2) (aux_sym_8287 (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem aux_lem_11868 {B aux_sym_10515 aux_sym_2417 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : cardDef_25 B) (hO : cardDef_132 aux_sym_10515)
    (hF : numberFieldFinrankDef_95 cF) (hA : primeProdDef_3) (hc : auxDef_8966 s aux_sym_2417 kf) (d t : ℕ) :
    aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_7946 B aux_sym_10515 cF s aux_sym_2417 kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_sym_7083 _ _
  refine aux_sym_229 cF hF hA s _ _ d t _ _ hd (hc (aux_sym_9989 s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_374 s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) hd (aux_le_lem_6752 d t)
  rw [auxDef_12660]
  generalize aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_step_3248) (h3.trans h_step_3248))

theorem computable_lem_173 {B aux_sym_5464 : ℕ → ℕ} (aux_sym_519 : Computable B) (aux_sym_6769 : Computable aux_sym_5464) : Computable (auxDef_7001 B aux_sym_5464) :=
  aux_sym_828 (aux_sym_10502 (aux_sym_10502 (aux_sym_519.comp aux_sym_6769) (aux_sym_519.comp aux_sym_6769)) (aux_sym_435 1)) aux_sym_6769

theorem computable_lem_694 {B aux_sym_10515 aux_sym_2417 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (aux_sym_519 : Computable B) (h_step_42461 : Computable aux_sym_10515)
    (cc : Computable₂ cF) (cm : Computable aux_sym_2417) (aux_sym_3549 : Computable kf) : Computable₂ (auxDef_7946 B aux_sym_10515 cF s aux_sym_2417 kf) := by
  have cl := computable_lem_517 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => auxDef_12660 s aux_sym_2417 kf a.1 a.2 :=
    computable_lem_62 s Computable.fst (computable_lem_726 Computable.fst Computable.snd) cl (cm.comp cl) (aux_sym_3549.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => aux_sym_10515 (auxDef_12660 s aux_sym_2417 kf a.1 a.2) := h_step_42461.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (aux_sym_10515 (auxDef_12660 s aux_sym_2417 kf a.1 a.2)) := aux_sym_519.comp h1
  exact computable_lem_224 cc Computable.fst Computable.snd h2 (aux_sym_828 (aux_sym_10502 h2 (aux_sym_435 1)) h1)

theorem computable_lem_120 {A : ℕ → ℕ → ℕ} (aux_sym_10311 : Computable₂ A) : Computable (auxDef_11603 A) :=
  aux_lem_67 (aux_sym_435 3) (aux_sym_10311.comp (aux_sym_435 1) Computable.id)

end aux_sym_5167
