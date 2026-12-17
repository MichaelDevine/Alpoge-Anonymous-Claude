module
public import Proofs.NumberField.NumberFieldComputableCard2

@[expose] public section

noncomputable section
namespace aux_sym_5167
open aux_sym_349

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem aux_sym_10502 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem aux_sym_828 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem aux_lem_67 (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem aux_sym_435 (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computable_lem_726 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => aux_sym_9056 (d a) (t a) :=
  aux_sym_828 (aux_sym_828 (aux_sym_435 22) (aux_sym_10502 ht (aux_sym_435 2))) (aux_lem_67 (aux_sym_435 2) (aux_sym_10502 hd (aux_sym_435 2)))
theorem computable_lem_517 (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => aux_sym_9989 s (d a) (t a) :=
  aux_sym_828 (aux_sym_828 (aux_sym_435 (40 * (s + 1))) (aux_sym_10502 ht (aux_sym_435 2))) (aux_lem_67 (aux_sym_435 2) (aux_sym_10502 hd (aux_sym_435 2)))
theorem computable_lem_62 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => aux_sym_5822 (d a) (r a) s (l a) (m a) (κ a) :=
  aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 100) hd) (aux_lem_67 hr (aux_sym_435 4)))
    (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_lem_67 (aux_sym_10502 hm (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_10502 (aux_sym_10502 hl (aux_sym_435 s)) (aux_sym_435 1)))
      (aux_sym_828 (aux_lem_67 (aux_sym_828 (aux_sym_435 8) hd) (aux_sym_10502 hd (aux_sym_435 1))) (aux_sym_10502 hκ (aux_sym_435 1))))
theorem computable_lem_224 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (aux_sym_5952 : Computable J) (hQ : Computable Q) : Computable fun a => aux_sym_5446 cF (d a) (t a) (J a) (Q a) :=
  aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (computable_lem_726 hd ht) (hc.comp hd (computable_lem_726 hd ht))) aux_sym_5952) hQ) (aux_sym_435 1)
end Calculus

theorem of_computable_lem_14 {aux_sym_5464 aux_sym_10515 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (aux_sym_6769 : Computable aux_sym_5464) (h_step_42461 : Computable aux_sym_10515)
    (cc : Computable₂ cF) (hM : computableDef_10) (hE : computableDef_193) (hC : cardListDef aux_sym_5464) (hO : cardDef_132 aux_sym_10515)
    (hF : numberFieldFinrankDef_95 cF) (hA : primeProdDef_3) (hG : AuxNs1830) : aux_sym_4157.computableDef_123 := by
  obtain ⟨B, aux_sym_519, aux_sym_8287, hB⟩ := hM
  obtain ⟨s, aux_sym_2417, kf, cm, aux_sym_3549, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))
  have cl := computable_lem_517 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_lem_62 s Computable.fst (computable_lem_726 Computable.fst Computable.snd) cl (cm.comp cl) (aux_sym_3549.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => aux_sym_10515 (k a.1 a.2) := h_step_42461.comp hk
  have h2 : Computable fun a : ℕ × ℕ => aux_sym_5464 (aux_sym_10515 (k a.1 a.2)) := aux_sym_6769.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (aux_sym_5464 (aux_sym_10515 (k a.1 a.2))) := aux_sym_519.comp h2
  refine ⟨fun d t => aux_sym_5446 cF d t ((B (aux_sym_5464 (aux_sym_10515 (k d t))) + B (aux_sym_5464 (aux_sym_10515 (k d t))) + 1) * aux_sym_5464 (aux_sym_10515 (k d t)))
    (((B (aux_sym_5464 (aux_sym_10515 (k d t))) + 1) * aux_sym_5464 (aux_sym_10515 (k d t)) + 1) * aux_sym_10515 (k d t)),
    computable_lem_224 cc Computable.fst Computable.snd (aux_sym_828 (aux_sym_10502 (aux_sym_10502 h3 h3) (aux_sym_435 1)) h2)
      (aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_10502 h3 (aux_sym_435 1)) h2) (aux_sym_435 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_sym_7083 _ _
  obtain ⟨𝒯, hT, h⟩ := list_le_lem_3 hC hO hF hA hG hd (hs (aux_sym_9989 s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (aux_sym_8287 (hT T hT').2) (aux_sym_8287 (hT T hT').2)

end aux_sym_5167
