module
public import Proofs.Finset.FinsetCardOption75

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
    (hf : ∀ j n t, f j n t ≤ L) : aux_sym_3631 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have aux_sym_619 := hz.out
  have aux_sym_10234 : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (aux_le_lem_1591 L)
  have hι' : aux_sym_10453 z (c' + L) ι := hι.trans (Nat.pow_le_pow_right aux_sym_10234 (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ aux_sym_619
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right aux_sym_10234 (by omega)

lemma card_lem_72 : aux_sym_10453 z (card H + 4) (aux_sym_9017 z H) := by
  have aux_sym_619 := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (aux_sym_9017 z H) ≤ _
  simp only [aux_sym_9017, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma aux_le_lem_6954 (h β ld : ℕ) (s : optionDef_97) : auxDef_6900 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [auxDef_6900]

private lemma card_lem_95 : aux_sym_10453 z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have aux_sym_619 := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma card_option_lem : aux_sym_10453 z (2 * card H + card (H × G) + 10) (aux_sym_9017 z H ⊕ Option (Fin z × H)) := by
  have aux_sym_619 := hz.out
  have hX : card (aux_sym_9017 z H) ≤ z ^ (card H + 4) := card_lem_72
  have hY : card (Fin z × H) ≤ card (aux_sym_9017 z H) := by
    simp only [aux_sym_9017, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (aux_sym_9017 z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (aux_sym_9017 z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left aux_sym_619 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : aux_sym_3631 Γ c r) (aux_sym_3823 : aux_sym_9017 z H → R)
include hr

lemma card_sum_lem_12 : aux_sym_3631 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, cardDef_69 β ld (r ω) (fun i => ω (aux_sym_3823 i)) i := by
  refine sum_lem_102 hr aux_sym_3823 (fun i n t => if i.1.1 < n ∧ t = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 i.2) else 0) card_lem_72
    fun i n t => ?_
  split_ifs
  exacts [aux_le_lem_6954 .., Nat.zero_le _]

lemma card_lem_8 (i : aux_sym_9017 z H) : aux_sym_3631 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => aux_sym_90 (cardDef_69 β ld (r ω) fun i => ω (aux_sym_3823 i)) i := by
  refine sum_lem_102 hr aux_sym_3823 (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then auxDef_6900 (card H) β ld (aux_sym_8140 j.2) else 0 else 0) card_lem_72 fun j n t => ?_
  split_ifs
  exacts [aux_le_lem_6954 .., Nat.zero_le _, Nat.zero_le _]


lemma card_of_option_lem_5 (i : Option (Fin z × H)) : aux_sym_3631 Γ (2 * c + 2 * card H + 2000) fun ω => aux_sym_8494 (r ω) (fun i => ω (aux_sym_3823 i)) i := by
  cases i with
  | none =>
    have := (hr.aux_sym_4293 aux_sym_3823 (fun j n t => ¬ j.1.1 < n ∧ t = 1) card_lem_72).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [aux_sym_8494]; congr 2; ext; simp
  | some j =>
    exact ((hr.aux_sym_352 (aux_sym_3631.aux_decl_151 fun t : Bool ⊕ Unit => aux_sym_3631.aux_decl_158 (Γ := Γ) (aux_sym_3823 (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ auxDef_10814 p.2).mono (by simp; omega)

lemma card_of_option_lem (fl : G → Equiv.Perm H) (A : H → aux_sym_8605 𝓦.W H G β ld) (aux_sym_1945 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : aux_sym_9017 z H ⊕ Option (Fin z × H)) : aux_sym_3631 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => optionDef_116 fl A aux_sym_1945 (r ω) (fun i => ω (aux_sym_3823 i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.aux_sym_352 ((aux_sym_3631.aux_decl_158 (Γ := Γ) (aux_sym_3823 i)).aux_sym_352 (card_lem_8 hr aux_sym_3823 (β := β) (ld := ld) i))).map fun p =>
      auxDef_2657 (aux_decl_391 fl) (fun v w => A i.1.2 (aux_sym_8140 i.2) v fun l => w (l.map (aux_sym_1945 v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (card_of_option_lem_5 hr aux_sym_3823 i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (aux_sym_294 (¬ p) : aux_sym_7418)
    exact this.mono (by omega)
end aux_sym_7055

section aux_sym_4169
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {aux_sym_5829 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev optionDef_110 (aux_sym_5829 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma aux_le_lem_4117 {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 U i) ω) (c : Bool) : aux_sym_5 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [optionDef_110], hu⟩
  · simpa using e

lemma sum_le_lem_461 {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [aux_sym_8943, sum_eq_lem_83, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← sum_eq_lem_83]
        exact aux_le_lem_4117 h c
    _ = 2 * σ := by simp

lemma aux_le_lem_10198 {β ld : ℕ} {ω} (h : aux_sym_8606 σ (optionDef_110 aux_sym_5829 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, cardDef_69 β ld (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set aux_sym_6589 := fun o => aux_sym_8943 (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, cardDef_69 β ld (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * aux_sym_6589 o := by
    intro o
    have h1 := aux_le_lem_3181 (β := β) (ld := ld) (r := r o) fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))
    have h2 : aux_sym_6589 o ≤ 2 * z * card H :=
      (aux_le_lem_6891 _).trans (by have := hr o; nlinarith)
    set S := ∑ j, cardDef_69 β ld (r o) (fun i : aux_sym_9017 z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * aux_sym_6589 o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * aux_sym_6589 o := by
      rw [mul_pow, sq (aux_sym_6589 o), mul_assoc]; gcongr
    change S ≤ a + B * aux_sym_6589 o at h1
    have h4 : (a + B * aux_sym_6589 o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * aux_sym_6589 o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * aux_sym_6589 o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * aux_sym_6589 o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, aux_sym_6589 o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := sum_le_lem_461 h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, aux_sym_6589 o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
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
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε aux_sym_5829 V q r aux_sym_1945 N N' h_step_6258 hk h_step_51876 h_step_35311 h_step_25697 h_step_28515 h1 h2 hN' hst
  have := 𝒜.hz
  have aux_sym_619 := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at h_step_28515 h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have aux_sym_1439 : 𝒜.z ≤ 𝒜.Γ.aux_decl_53 c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) aux_le_lem_325
  have hD : 𝒜.𝓕.D = 𝒜.P.aux_sym_2504.D := h_step_6258.1
  choose A hA h_step_31185 using h_step_51876
  have hst' : AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V fun κ a => aux_sym_294 (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      aux_sym_294 ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (aux_sym_1945 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (aux_sym_1945 (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [prod_eq_lem_128, aux_eq_lem_2442]
      exact aux_eq_lem_4920 ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      AuxNs2322 𝒜.P.aux_sym_2504.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (aux_sym_1945 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (aux_sym_1945 (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        cardSumProdDef (𝓦 := 𝒜.auxDef_573) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t)) s else aux_sym_294 (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact AuxNs2322.aux_decl_60 _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ aux_sym_1439
  obtain ⟨V', h_step_20357, h_step_28653⟩ := AuxStruct23.aux_sym_302 (U := X' × Fin 𝒜.z × H) (B := Unit) h_step_6258 hk h_step_35311 q _ _
    (fun κ a u b => aux_sym_293 ((u.2.1 : ℕ) < r u.1 κ)
      (cardSumProdDef (𝓦 := 𝒜.auxDef_573) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (aux_sym_1945 v u.2 t))) b)
    hg (fun κ a u s => by convert sum_eq_lem_485 _ _ s) (fun κ a u b h0 h1 => aux_eq_zero_lem_2149 _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (aux_le_lem_9505 (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have h_step_12117 : AuxStruct23 (𝒜.next 1) c N (aux_sym_8606 𝒜.σ₁ (optionDef_110 aux_sym_5829 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => aux_sym_294 (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, aux_sym_293 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (cardSumProdDef (𝓦 := (𝒜.next 1).auxDef_573) fl (A j.2) fun v t => x v (aux_sym_1945 v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    h_step_28653.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).auxDef_573.aux_sym_6738 _ (A q s v) := h_step_31185
  have h_step_4263 : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (card_sum_le_lem_22 _).trans (Nat.mul_le_mul_right _ (by omega))
  have aux_sym_9003 : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), aux_sym_3631 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, auxDef_5585 fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((card_sum_lem_12 (β := β) (ld := ld) ((h_step_25697 o).comp Sum.inl)
      (fun i : aux_sym_9017 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, auxDef_5585 fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have aux_sym_6212 : ∀ (_ : Unit) o v (i : aux_sym_9017 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      aux_sym_3631 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        optionDef_116 (𝓦 := (𝒜.next 1).auxDef_573) fl A aux_sym_1945 (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (card_of_option_lem (𝓦 := (𝒜.next 1).auxDef_573) (β := β) (ld := ld) ((h_step_25697 o).comp Sum.inl) (fun i : aux_sym_9017 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A aux_sym_1945 v i).mono ?_
    omega
  have h_step_46016 : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      aux_sym_2508 (𝓦 := (𝒜.next 1).auxDef_573) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (auxDef_5585 fl)
        (fun _ => ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, aux_sym_293 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (cardSumProdDef (𝓦 := (𝒜.next 1).auxDef_573) fl (A j.2) fun v t => x v (aux_sym_1945 v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, auxDef_5585 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (optionDef_116 (𝓦 := (𝒜.next 1).auxDef_573) fl A aux_sym_1945 (r o fun i => ω (.inl i))
          fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => card_sum_lt_lem_3 (𝓦 := (𝒜.next 1).auxDef_573) (r := r o fun i => ω (.inl i)) fl A hA' aux_sym_1945
      (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((h_step_4263 o ω).trans (h_step_28515 o _))
  have hU : aux_sym_10453 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := card_lem_95
  have hC : aux_sym_10453 𝒜.z (2 * card H + card (H × G) + 10) (aux_sym_9017 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := card_option_lem
  have hrw := AuxStruct23.aux_sym_1666 (𝒜 := 𝒜.next 1) (Q := Unit) (aux_sym_3723 := X') (aux_sym_7438 := H) (P := H × G) (en := auxDef_5585 fl)
    (U := (H × G) × Fin 𝒜.z) (C' := aux_sym_9017 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, aux_sym_293 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (cardSumProdDef (𝓦 := (𝒜.next 1).auxDef_573) fl (A j.2) fun v t => x v (aux_sym_1945 v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, auxDef_5585 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => optionDef_116 (𝓦 := (𝒜.next 1).auxDef_573) fl A aux_sym_1945 (r o fun i => ω (.inl i))
          fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (aux_sym_6097 := fun ω (a : X → Λ → 𝒜.W) => aux_sym_294 (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (AuxStruct77 := aux_sym_8606 𝒜.σ₁ (optionDef_110 aux_sym_5829 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    aux_sym_9003 aux_sym_6212 h_step_46016 (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (aux_sym_8606.aux_lem_60 hω))) h_step_12117
  have aux_sym_4200 : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, optionDef_110 aux_sym_5829 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, cardDef_69 β ld (r o fun i => ω (.inl i)) (fun i : aux_sym_9017 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, h_step_20357, fun ω hω => aux_sym_8606.aux_lem_60 hω, fun o => ?_, fun o ω => h_step_4263 o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (card_sum_lem_12 (β := β) (ld := ld) ((h_step_25697 o).comp Sum.inl)
      (fun i : aux_sym_9017 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (aux_le_lem_10198 (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (h_step_28515 o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ aux_sym_4200) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [aux_eq_lem_2442]
      exact aux_eq_lem_4920 ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
