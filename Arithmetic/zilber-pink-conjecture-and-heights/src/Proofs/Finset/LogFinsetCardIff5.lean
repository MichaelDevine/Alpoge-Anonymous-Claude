module
public import Proofs.Finset.LogFinsetCard34

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_9762
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J P P' C Kv h_step_41137 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma aux_iff_lem_53 {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma AuxNs2813.rename (h : AuxNs2813 Ψ) : AuxNs2813 (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := aux_iff_lem_53 ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := aux_iff_lem_53 ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma aux_eq_lem_10224 (p : P) : aux_sym_192 (rename ρ Ψ) v (g, ρ p) = aux_sym_192 Ψ v (g, p) := by
  refine eq_of_option_lem_66 fun o => ?_
  rw [aux_iff_lem_53]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma aux_eq_zero_lem_1613 {p' : P'} (h : ¬ ∃ p, ρ p = p') : aux_sym_192 (rename ρ Ψ) v (g, p') = 0 :=
  aux_eq_zero_lem_271 fun o e => h <| by obtain ⟨p, -, e⟩ := (aux_iff_lem_53 ρ).1 e; exact ⟨p, e⟩
end

lemma AuxNs2885.rename [Fintype P'] [Fintype C] [Fintype Kv] {aux_sym_8606 : (zmodDef T × J → C → F) → Prop}
    {Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × P)} (h : AuxNs2885 Kv s aux_sym_8606 Ψ) (ρ : P ↪ P') :
    AuxNs2885 Kv (s + card P' * (card C + card Kv)) aux_sym_8606 fun c => rename ρ (Ψ c) := by
  have hA := aux_sym_267.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.aux_sym_9419.aux_sym_353 _
  have hB : aux_sym_5976 (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      aux_sym_294 (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.aux_sym_9419.aux_sym_353 (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    aux_lem_18852 (card_lem_107 fun i => aux_sym_8141 (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine aux_lem_11290 (aux_sym_267.mul hA (aux_sym_267.loc hB)) le_rfl fun x => ?_
  rw [← prod_eq_lem_133, ← aux_eq_lem_15625]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, aux_eq_lem_10224],
    fun g i hi => by rw [H, aux_eq_zero_lem_1613 _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, aux_eq_lem_10224]
  · rw [H.2 g (p', r) hp, aux_eq_zero_lem_1613 _ _ _ hp]

private def aux_decl_406 (ε : h_step_41137 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × h_step_41137) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => aux_sym_47 (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma of_option_lem_43 [Nonempty P] (ε : h_step_41137 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.aux_sym_9419 fun y => aux_decl_406 (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.aux_sym_9419.aux_sym_353 _
  · exact aux_lem_2087 (ι := (J × Fin b ⊕ (J ⊕ P) × h_step_41137) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.aux_sym_9419.aux_sym_353 _
  · exact Comp.aux_sym_9419.aux_sym_353 _
  · exact aux_lem_2087 (ι := (J × Fin b ⊕ (J ⊕ P) × h_step_41137) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma AuxNs2885.card_of_option_lem_4 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {aux_sym_8606 : (zmodDef T × J → Option (Fin b) → F) → Prop}
    {Ψ : (zmodDef T × J → Option (Fin b) → F) → zmodDef T × J → Option (zmodDef T × P)} (h : AuxNs2885 Kv s aux_sym_8606 Ψ)
    (ε : h_step_41137 ↪ I × Kv) : AuxNs5964 (card P * (b + 1) + card I * s) fun x : zmodDef T → J × Fin b ⊕ (J ⊕ P) × h_step_41137 → F =>
      aux_sym_294 (aux_sym_8606 (fun o => aux_sym_47 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        aux_sym_192 (Ψ fun o => aux_sym_47 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have aux_sym_3246 := card_lem_131 (I := I) fun i => aux_sym_267.comp (f := aux_decl_406 ε i) h (of_option_lem_43 ε i)
  refine aux_lem_11290 (card_lem_167 aux_sym_3246 (fun x g pt => aux_sym_192 (Ψ fun o => aux_sym_47 fun t => x o.1 (.inl (o.2, t)))
    (fun o => aux_sym_47 (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x aux_sym_1749 => ?_) (by simp) fun _ => rfl
  simp only [aux_decl_406, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : aux_sym_1749 = _ := funext fun g => funext fun pt => by simpa [aux_decl_406] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [aux_decl_406, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, aux_sym_6589⟩ := hu
        simpa [aux_decl_406, ← aux_sym_6589, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, aux_sym_864]

lemma of_card_lem_102 {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : AuxStruct21 J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma eq_of_option_lem_30 {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : aux_sym_192 φ v p = aux_sym_864 (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma aux_lem_23 {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (h_step_36821 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

theorem log_card_le_lem_9 {c₁ : ℕ} (hM : cardOptionDef_3 c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (zmodDef T × Fin B × Fin π → Fin b → F) → zmodDef T × Fin B × Fin π → zmodDef T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | aux_sym_8261 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, aux_sym_8261 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → aux_sym_8261 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (zmodDef T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → aux_sym_7418,
        AuxNs5964 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : zmodDef T × Fin B × Fin π | aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : zmodDef T × Fin B × Fin π, aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = aux_sym_294 (∀ g p v, x g (.inr (.inr p, v)) = aux_sym_864 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, hc⟩ := aux_sym_162 hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB h_step_16121 h_step_6004 h5 aux_sym_10106 h7 h_step_21241 => ?_⟩
  obtain ⟨J', _, aux_sym_8606, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB h_step_16121 h_step_6004 h5 aux_sym_10106
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have h_step_49090 : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := of_card_lem_102 (J := Fin B × Fin π) h_step_49090
  let d : zmodDef T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (zmodDef T × Fin B × Fin π → Fin b → F) → zmodDef T × Fin B × Fin π → zmodDef T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => aux_sym_47 (k o)) o).getD d
  have hsome : ∀ k : zmodDef T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | aux_sym_8261 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, aux_sym_8261 (k o) < B) → ∀ o, rename ρ (Ψ fun o => aux_sym_47 (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (aux_iff_lem_53 ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, aux_sym_267.mono ((hG.rename ρ).card_of_option_lem_4 ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have h_step_36821 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have aux_sym_5010 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact aux_lem_23 h_step_21241 hbw aux_sym_5010 h_step_36821
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have h_step_27897 : ∀ (u : zmodDef T × Fin B × Fin π → F) gp, aux_sym_192 (rename ρ (Ψ fun o => aux_sym_47 fun t => x o.1 (.inl (o.2, t)))) u gp
          = aux_sym_864 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        eq_of_option_lem_30 (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [h_step_27897]
      exact congrArg aux_sym_294 (propext (and_iff_right hk'.1))

end
end aux_sym_4249.AuxNs385.aux_sym_9762
