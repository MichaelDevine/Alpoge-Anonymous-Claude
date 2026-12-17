module

public import Proofs.Finset.FinsetCardOption17

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2139
variable {𝓛 : aux_sym_4874} {x c s α sc h_step_11445 : ℕ}

def aux_sym_204 (γ : 𝓛.aux_sym_1905) (g : zmodDef 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : AuxNs405 𝓛 x) (aux_sym_8115 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → F) → aux_sym_7418)
    (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) (γ : 𝓛.aux_sym_1905) (u : zmodDef 𝓛.T → aux_sym_9075 𝓛 → F) : aux_sym_7418 :=
  aux_sym_294 (P.good (aux_sym_204 γ)) * ((P.aux_sym_8509 (aux_sym_204 γ)).auxDef_12734 γ (auxDef_2411 w) * (P.aux_sym_8509 (aux_sym_204 γ)).auxDef_8937 0 γ (auxDef_13158 0 w) (aux_sym_2838 u 0)) *
    (P.aux_sym_8509 (aux_sym_204 γ)).auxDef_8937 1 γ (auxDef_13158 1 w) (aux_sym_2838 u (.last _)) *
    ∏ c, aux_sym_8115 c fun g i => aux_sym_473 (P.aux_sym_8509 (aux_sym_204 γ)) w γ u g (auxDef_13931 c i)

def auxDef_9073 (𝓛 : aux_sym_4874) : (zmodDef 𝓛.T → aux_sym_9075 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.aux_sym_4990) where
  toFun := aux_sym_2838
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma aux_lem_11449 (P : AuxNs405 𝓛 x) (aux_sym_8115 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → F) → aux_sym_7418)
    (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) :
    ∑ b : zmodDef 𝓛.T → aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛 → F, term P aux_sym_8115 w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.aux_sym_198 (auxDef_2411 w) (fun c z a b => aux_sym_8115 c (aux_decl_351 z a b)) (auxDef_13158 0 w) (auxDef_13158 1 w) := by
  rw [@sum_eq_lem_218 Val.aux_sym_209]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (auxDef_9073 𝓛) _ _ fun u => ?_
  simp only [term, aux_lem_27496]
  rfl

def auxDef_9976 (𝓛 : aux_sym_4874) (x sc h_step_11445 : ℕ) : Prop :=
  @aux_sym_4497 Val.aux_sym_209 _ _ _ sc h_step_11445 fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → Fin 𝓛.k₀ ⊕ aux_sym_1212 𝓛 → F) =>
    aux_sym_294 (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = aux_decl_424 (P.aux_sym_8509 fun g k => y g (.inl k)))

lemma aux_iff_lem_1025 {p : aux_sym_3711 𝓛} {y : zmodDef 𝓛.T → aux_sym_1212 𝓛 → F} : y = aux_decl_424 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.aux_sym_6388 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.aux_sym_110 (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = aux_sym_294 (p.aux_sym_935 (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma aux_lem_8733 (V : Val) : Val.aux_sym_209.Le V := fun t => Empty.elim t

variable [V : Val] {aux_sym_8115 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → F) → aux_sym_7418}

lemma card_lem_159 (hc : auxDef_9976 𝓛 x sc h_step_11445) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, auxDef_2463 s α (aux_sym_8115 c)) :
    aux_sym_4497 (card (aux_sym_1212 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055) + 2 * (c * card 𝓛.aux_sym_4462 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (h_step_11445 + (𝓛.H + 1) * α)
      fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → aux_sym_5668 𝓛 ⊕ aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛 → F) => term P aux_sym_8115 (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨h_step_49152, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_1503 (𝓛 := 𝓛)
  obtain ⟨h_step_6318, l1, aux_sym_1247⟩ := card_lem_142 hn hb 0 0
  obtain ⟨h_step_2921, r1, r2⟩ := card_lem_142 hn hb 1 (.last _)
  have aux_sym_6388 := (aux_sym_4497.lift' (aux_lem_8733 V) hc).aux_sym_9758
    (κ := aux_sym_8656 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := aux_sym_4497.aux_decl_100 fun c => ((hB c).aux_sym_425 fun _ : AuxNs405 𝓛 x => ()).aux_sym_9758 (auxDef_13931 c)
  have aux_sym_10171 := aux_sym_6388.mul ((aux_sym_4497.aux_decl_157 (aux_sym_267.mul (aux_sym_267.mul aux_sym_8407 l1) r1)).mul cells)
  refine (aux_sym_4497.elim aux_sym_10171 (fun P y => aux_decl_424 (P.aux_sym_8509 fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = aux_decl_424 (P.aux_sym_8509 fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (aux_decl_424 (P.aux_sym_8509 fun g k => y g (.inr (.inl (.inl k)))) g)) =
        aux_sym_473 (P.aux_sym_8509 (aux_sym_204 fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (aux_sym_204 fun g k => y g (.inr (.inl k))) := hg
    rw [aux_eq_lem_2840 ⟨hg, rfl⟩, aux_eq_lem_2840 rfl, term, aux_eq_lem_2840 hg', e, aux_sym_6691, aux_sym_1247 _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [aux_sym_7818 hg, zero_mul]
    by_cases h : b = aux_decl_424 (P.aux_sym_8509 fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (aux_sym_204 fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, aux_sym_7818 hg']
      simp only [zero_mul, mul_zero]
    · rw [aux_sym_7818 h, zero_mul]

lemma card_eq_lem_50 (𝓛 : aux_sym_4874) : auxDef_2463 (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.aux_sym_4462 + 𝓛.aux_sym_4055)) 𝓛.T
    fun y : zmodDef 𝓛.T → 𝓛.aux_sym_360 ⊕ aux_sym_5668 𝓛 → F =>
      aux_sym_294 ((fun g k => y g (.inr k)) = fun g (k : aux_sym_5668 𝓛) => 𝓛.auxDef_5156 (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((aux_sym_4497.lift' (aux_lem_8733 V) (card_eq_lem_170 𝓛.ε (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) fun _ => True)).aux_sym_9758
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => aux_eq_lem_4920 ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [aux_sym_4874.auxDef_5156] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [aux_sym_4874.auxDef_5156] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma card_lem_154 (hc : auxDef_9976 𝓛 x sc h_step_11445) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, auxDef_2463 s α (aux_sym_8115 c)) :
    aux_sym_4497 (card (aux_sym_5668 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.aux_sym_4462 + 𝓛.aux_sym_4055) + (card (aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛) +
             (card (aux_sym_1212 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055) + 2 * (c * card 𝓛.aux_sym_4462 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (h_step_11445 + (𝓛.H + 1) * α)) fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) =>
      P.aux_sym_198 (fun a => 𝓛.auxDef_5156 y (a.1, .inr a.2)) (fun c z a b => aux_sym_8115 c (aux_decl_351 z a b)) (𝓛.aux_sym_8482 0 y) (𝓛.aux_sym_8482 1 y) := by
  have aux_sym_4681 : aux_sym_4497 _ _ fun (P : AuxNs405 𝓛 x) (w : zmodDef 𝓛.T → aux_sym_5668 𝓛 → F) =>
      P.aux_sym_198 (auxDef_2411 w) (fun c z a b => aux_sym_8115 c (aux_decl_351 z a b)) (auxDef_13158 0 w) (auxDef_13158 1 w) :=
    (card_lem_159 hc hn hb hB).aux_sym_39.mono le_rfl le_rfl fun P w => aux_lem_11449 P aux_sym_8115 w
  refine aux_sym_4497.elim (((card_eq_lem_50 𝓛).aux_sym_425 fun _ => ()).mul (aux_sym_4681.aux_sym_9758 (κ := 𝓛.aux_sym_360 ⊕ aux_sym_5668 𝓛) .inr))
    (fun _ y g k => 𝓛.auxDef_5156 y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.auxDef_5156 y (g, k.1) k.2
  · subst h; rfl
  · rw [aux_sym_7818 h, zero_mul, zero_mul]

omit V in
lemma aux_le_lem_8727 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (aux_sym_10106 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have aux_sym_8421 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have aux_sym_9739 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans aux_sym_9739)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (aux_sym_10106.trans aux_sym_9739)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) aux_sym_8421).trans h7
  have aux_sym_6438 : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma aux_lem_13701 (W aux_sym_4055 aux_sym_4644 aux_sym_9152 H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + aux_sym_4055) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + aux_sym_4055) + (aux_sym_4644 + (aux_sym_9152 + aux_sym_4055)) * (L * 2) + (H + 1 + 1) * (W * L) + aux_sym_9152 +
      L * 2 * (aux_sym_9152 + aux_sym_4055) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (aux_sym_4644 + (aux_sym_9152 + aux_sym_4055))) := by
  have := Nat.mul_le_mul_left aux_sym_9152 hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (aux_sym_4055 * L), Nat.zero_le (aux_sym_4644 * L), Nat.zero_le (aux_sym_9152 * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * aux_sym_4055 * L), Nat.zero_le (l * aux_sym_4644 * L), Nat.zero_le (l * aux_sym_9152 * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma aux_lem_23 (h5 : 10 ^ 8 ≤ 𝓛.T) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (aux_sym_5668 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.aux_sym_4462 + 𝓛.aux_sym_4055) + (card (aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛) +
        (card (aux_sym_1212 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055) +
        2 * (c * card 𝓛.aux_sym_4462 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.aux_sym_4462 + (𝓛.l + 2) * card 𝓛.auxDef_12035) := by
  have h1 := aux_le_lem_8727 (A := (𝓛.H + 1) * card 𝓛.aux_sym_2428) h5 aux_sym_10106 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := aux_lem_13701 (card 𝓛.aux_sym_4462) 𝓛.aux_sym_4055 𝓛.aux_sym_4644 𝓛.aux_sym_9152 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (aux_sym_5668 𝓛) = (card 𝓛.aux_sym_4462 + 𝓛.aux_sym_4055) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (aux_sym_5294 𝓛 ⊕ aux_sym_9075 𝓛) = 𝓛.k₀ + (𝓛.aux_sym_4644 + (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.aux_sym_4462 * 2 ^ 𝓛.l) := by simp [pow_succ]
  have aux_sym_10146 : card (aux_sym_1212 𝓛) = (𝓛.H + 1) * card 𝓛.aux_sym_2428 + (card 𝓛.aux_sym_4462 * 𝓛.b + 𝓛.aux_sym_9152) := by simp
  have aux_sym_10046 : card 𝓛.auxDef_12035 = 𝓛.aux_sym_4644 + (𝓛.aux_sym_9152 + 𝓛.aux_sym_4055) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, aux_sym_10146, aux_sym_10046, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.aux_sym_4462)]
  omega

omit V in
lemma aux_le_lem_7449 {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end AuxNs2139

end
end aux_sym_4249.AuxNs385
