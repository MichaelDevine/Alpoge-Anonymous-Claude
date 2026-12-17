module

public import Proofs.Finset.FinsetCardOption25

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2204

section aux_sym_7055
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : aux_sym_190 (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : AuxNs4427}

lemma sum_lem_102 {ν : (R → F) → N} (h : aux_sym_3631 Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : aux_sym_10453 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : aux_sym_3631 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (aux_lem_1546 hι (aux_le_lem_1591 L)))
    (aux_sym_2007 (c := 0) zero_le)).mono ((aux_lem_1546 (aux_le_lem_1591 2) le_rfl).trans (aux_sym_2007 (by omega))) le_rfl

lemma card_lem_72 : aux_sym_10453 z (card H + 4) (aux_sym_9017 z H) :=
  (aux_sym_10453.aux_decl_100 (aux_sym_10453.aux_decl_100 aux_sym_10453.fin (aux_sym_10453.aux_sym_2745 H)) (aux_sym_10453.aux_sym_2745 (Bool ⊕ Unit))).mono (by simp; omega)

lemma aux_le_lem_6954 (h β ld : ℕ) (s : optionDef_97) : auxDef_6900 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [auxDef_6900]

variable {r : (R → F) → ℕ} (hr : aux_sym_3631 Γ c r) (aux_sym_3823 : aux_sym_9017 z H → R)
include hr

lemma card_sum_lem_12 : aux_sym_3631 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, cardDef_69 β ld (r ω) (fun i => ω (aux_sym_3823 i)) i :=
  sum_lem_102 hr aux_sym_3823 (fun i n t => if i.1.1 < n ∧ t = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 i.2) else 0) card_lem_72
    fun i n t => by split_ifs; exacts [aux_le_lem_6954 .., zero_le]

lemma card_lem_8 (i : aux_sym_9017 z H) : aux_sym_3631 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => aux_sym_90 (cardDef_69 β ld (r ω) fun i => ω (aux_sym_3823 i)) i :=
  sum_lem_102 hr aux_sym_3823 (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 i'.2) else 0) else 0) card_lem_72
    fun i n t => by split_ifs; exacts [aux_le_lem_6954 .., zero_le, zero_le]

lemma card_of_option_lem_5 (i : Option (Fin z × H)) : aux_sym_3631 Γ (2 * c + 2 * card H + 2000) fun ω => aux_sym_8494 (r ω) (fun i => ω (aux_sym_3823 i)) i := by
  rcases i with _ | j
  · have h := (hr.aux_sym_4293 aux_sym_3823 (fun i n t => ¬ i.1.1 < n ∧ t = 1) card_lem_72).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [aux_sym_8494]
  · exact ((hr.aux_sym_352 (aux_sym_3631.aux_decl_151 fun t => aux_sym_3631.aux_decl_158 (aux_sym_3823 (j, t)))).map fun s => j.1 < s.1 ∧ ¬ auxDef_10814 s.2).mono
      (by simp; omega)

lemma card_of_option_lem (fl : G → Equiv.Perm H) (A : H → aux_sym_8605 𝓦.W H G β ld) (aux_sym_1945 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : aux_sym_9017 z H ⊕ Option (Fin z × H)) : aux_sym_3631 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => optionDef_116 fl A aux_sym_1945 (r ω) (fun i => ω (aux_sym_3823 i)) v i := by
  rcases i with i | i
  · exact (((hr.aux_sym_352 (aux_sym_3631.aux_decl_158 (aux_sym_3823 i))).aux_sym_352 (card_lem_8 (β := β) (ld := ld) hr aux_sym_3823 i)).map fun s =>
      auxDef_2657 (z := z) (aux_decl_391 fl) (fun v w => A i.1.2 (aux_sym_8140 i.2) v fun l => w (l.map (aux_sym_1945 v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((card_of_option_lem_5 hr aux_sym_3823 i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (aux_sym_294 (¬ s) : aux_sym_7418)).mono (by omega)
end aux_sym_7055

section aux_sym_4169
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {aux_sym_5829 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev optionDef_110 (aux_sym_5829 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma aux_lem_26777 {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 U i) ω) : aux_sym_8606 σ aux_sym_5829 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma aux_le_lem_4117 {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 U i) ω) (c : Bool) : aux_sym_5 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_le_lem_461 {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, aux_sym_5 fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (aux_lem_21254 fun _ h => h.2).trans_eq (by simp only [sum_eq_lem_83]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (sum_eq_lem_362 fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (aux_le_lem_4117 h c)

lemma aux_le_lem_10198 {β ld : ℕ} {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, cardDef_69 β ld (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_le_lem_461 h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        aux_sym_8943 (r o) fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (aux_le_lem_3181 _) 2).trans add_sq_le).trans ?_
        have := (aux_le_lem_6891 (r := r o) fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end aux_sym_4169

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def AuxNs2506 {W Λ : Type} {z β : ℕ} (aux_sym_1945 : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (aux_sym_1945 v u (true, t)) = x (v + u.2) (aux_sym_1945 (v + u.2) u (false, t))

theorem aux_sym_2768 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : AuxNs6218) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (aux_sym_5829 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (aux_sym_1945 : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.AuxNs149 → 𝒜.k < 𝒜.km →
    aux_sym_7051 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V → (∀ o, aux_sym_3631 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.aux_decl_53 c' ≤ 𝒜.nb →
    (∀ κ, aux_sym_8606 𝒜.σ₁ aux_sym_5829 κ → ∑ o, (r o κ + 1) ≤ N') →
    AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V (fun κ a => aux_sym_294 (q κ a ∧ ∀ o, AuxNs2506 aux_sym_1945 (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (aux_sym_10838 : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ AuxNs62 𝒜.P (𝒜.k + 1) 𝒜.f aux_sym_10838 V' ∧
      (∀ ω, aux_sym_8606 𝒜.σ₁ aux_sym_10838 ω → aux_sym_8606 𝒜.σ₁ aux_sym_5829 fun i => ω (ι i)) ∧ (∀ o, aux_sym_3631 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, aux_sym_8606 𝒜.σ₁ aux_sym_10838 ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      AuxStruct23 (𝒜.next 1) c' (N + c' * N') (aux_sym_8606 𝒜.σ₁ aux_sym_10838) V' fun ω (a : X → Λ' → 𝒜.W) =>
        aux_sym_294 (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, AuxStruct114 (auxDef_5585 fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε aux_sym_5829 V q r aux_sym_1945 N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have aux_sym_10234 : 𝒜.z ≤ 𝒜.Γ.aux_decl_53 c' := ((pow_one _).ge.trans aux_le_lem_325).trans (aux_le_lem_9505 (by omega))
  obtain ⟨V', hR', s1⟩ := AuxStruct23.aux_sym_302 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (aux_sym_1945 v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (aux_sym_1945 (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      cardSumProdDef (𝓦 := (𝒜.next 1).auxDef_573) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t)) s else aux_sym_294 (s = none))
    (fun κ a u => aux_sym_293 (u.2.1 < r u.1 κ)
      (cardSumProdDef (𝓦 := (𝒜.next 1).auxDef_573) fl (A u.2.2) fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using AuxNs2322.aux_decl_60 𝒜.p)
    (fun κ a u s => by convert sum_eq_lem_485 _ _ s) (fun κ a u b => aux_eq_zero_lem_2149 _ _) h1
    ((Nat.mul_le_mul_left _ (aux_le_lem_9505 (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ aux_sym_10234).trans h2)
    (h.congr fun κ a => by simp only [prod_eq_lem_128, aux_eq_lem_2442, AuxNs2506, Prod.forall])
  let aux_sym_3823 : X' → aux_sym_9017 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i => ω (aux_sym_3823 o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (card_sum_le_lem_22 _).trans (Nat.mul_le_mul_right _ (by omega))
  have h_step_32750 : ∀ o, aux_sym_3631 𝒜.Γ c₁ (M o) := fun o => (card_sum_lem_12 ((hr o).comp Sum.inl) (aux_sym_3823 o)).mono (by omega)
  have s2 := AuxStruct23.aux_sym_1666 (𝒜 := 𝒜.next 1) (Q := Unit) (en := auxDef_5585 fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := aux_sym_9017 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (aux_sym_6097 := fun ω a => aux_sym_294 (q (fun i => ω (.inl i)) a)) ((aux_sym_10453.aux_decl_100 (aux_sym_10453.aux_sym_2745 _) aux_sym_10453.fin).mono (by omega))
    ((aux_sym_10453.aux_sym_39 card_lem_72 (show aux_sym_10453 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [aux_sym_10453, Fintype.card_option]
      exact aux_sym_7340 (c := 1 + card H) (c' := 0) (aux_sym_10453.aux_decl_100 aux_sym_10453.fin (aux_sym_10453.aux_sym_2745 H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (h_step_32750 o).map fun m => (∃ c, auxDef_5585 fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ card_of_option_lem (𝓦 := (𝒜.next 1).auxDef_573) ((hr o).comp Sum.inl) (aux_sym_3823 o) fl A aux_sym_1945 v i)
    (fun _ o ω => card_sum_lt_lem_3 (𝓦 := (𝒜.next 1).auxDef_573) fl A hA' aux_sym_1945 (fun i => ω (aux_sym_3823 o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (aux_lem_26777 hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => aux_lem_26777,
    fun o => (h_step_32750 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (aux_le_lem_10198 hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [aux_eq_lem_2442, Unique.forall_iff, id]; rfl

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
