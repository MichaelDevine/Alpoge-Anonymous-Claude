module

public import Proofs.Finset.FinsetCardSum41
public import Proofs.Finset.FinsetCardSum24

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G aux_sym_9652 AuxStruct196 N X : Type} [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : AuxNs6024 H G AuxStruct196 ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.AuxNs149 D j (j + 1)) (hd : aux_sym_5976 1 T.aux_sym_9411) (aux_sym_6589 : ∀ v, aux_sym_5976 1 (T.aux_sym_10369 v))
    (hF : AuxNs2627 H G aux_sym_9652 AuxStruct196 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : aux_sym_9652 × N ≃ zmodDef l) (v₀ : H) (i₀ : G)
    (e : aux_sym_4874 κ H aux_sym_9652 AuxStruct196 ((Bool × Fin β) × N) (zmodDef l)) {fl : G → Equiv.Perm H} (hc : AuxNs4271 fl) (hβ : 0 < β)
    {B : aux_sym_788 X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : aux_sym_9652 → _), T.aux_sym_10171 fl κ s x = B.aux_sym_133 lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : AuxNs841}
    (h1 : p.e + 2 * card aux_sym_9652 ≤ acc * κ) (h2 : lo * card aux_sym_9652 ≤ p.b) (h3 : p.ζ + lo * card aux_sym_9652 ≤ hi * κ)
    (h4 : 804 * aux_sym_303 (card aux_sym_9652) R σ ≤ p.m) : ∃ A : AuxNs429.aux_sym_8605 (aux_sym_7815 l) H G β ld, AuxNs429.cardSumProdDef_3 D j p fl π A ∧
      ∀ s v, aux_sym_1448 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * aux_sym_303 (card aux_sym_9652) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := aux_sym_6913 ε v₀ i₀ e hd aux_sym_6589 hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × zmodDef l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, aux_sym_2804 D (B.aux_sym_133 lo hi j κ I (fun b => toX (aux_decl_1013 ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (card_lem_105 hd aux_sym_6589 hF fl s (X := fun (a : H × (Bool × Fin β) × zmodDef l → F) => aux_decl_1013 ε fun u t k => a (u, t, k))
      fun _ _ => aux_sym_9419.aux_sym_353 _).aux_sym_9458 hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (aux_decl_1013 ε x b)) := by
    simp only [hI, aux_decl_1013, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert of_scheme_card_lem hB h1 h2 h3 (fun b => toX (aux_decl_1013 ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma of_submodule_lem_13 {k d : ℕ} {g : Fin d → zmodDef k} (h : Submodule.span aux_sym_4354 (Set.range g) = ⊤) :
    AuxNs4271 fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' aux_sym_6589
  have key : ∀ a ∈ Submodule.span aux_sym_4354 (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : aux_sym_4354, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [aux_sym_6589] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def aux_sym_227 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma aux_lem_5453 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (aux_sym_227 j φ).AuxNs346 j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def auxDef_10668 (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def aux_sym_1123 (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (auxDef_10668 h d β ld + 2))

lemma aux_le_lem_5583 {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    aux_sym_303 m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * aux_sym_6360 (2 ^ l)) := by
  rw [aux_sym_6360, Nat.log_pow one_lt_two, ← h, aux_sym_303]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma aux_le_lem_449 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma aux_le_lem_6633 {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma aux_le_lem_62 {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma aux_le_lem_2710 {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma aux_le_lem_10623 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @aux_le_lem_5087 Val.aux_sym_209 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma aux_sym_3100 {Q H G AuxStruct196 L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype AuxStruct196] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → aux_sym_788 X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, AuxNs6664 Y fl toX ((B q).t j))
    (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card AuxStruct196) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.AuxNs346 j φ → ∀ q,
      ∃ T : AuxNs6024 H G AuxStruct196 L Y, aux_sym_5976 1 T.aux_sym_9411 ∧ (∀ v, aux_sym_5976 1 (T.aux_sym_10369 v)) ∧ ∀ (aux_sym_9652 : Type) [Fintype aux_sym_9652] (κ : ℕ) s (x : aux_sym_9652 → _),
        T.aux_sym_10171 fl κ s x = (B q).aux_sym_133 lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, h_step_7997, h_step_48764⟩ := eq_of_card_lem_34 (T := Q × Option H) (A := ((aux_sym_6424 ⊕ AuxStruct196) ⊕ H × L) ⊕ (aux_sym_6424 ⊕ AuxStruct196) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (aux_decl_472 lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => auxDef_10791 (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨auxDef_10705 lo hi (B q) (I q) toX nm v₀ (A q) j,
    aux_lem_33111 ((h_step_48764 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => aux_lem_33111 ((h_step_48764 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun aux_sym_9652 _ κ s x => aux_eq_lem_16390 lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := h_step_7997 v <;> simp only [e, Option.elim]
    · exact aux_le_lem_7456 lo hi (B q) (I q) toX nm h1 h2 _
    · refine aux_le_lem_480 (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [aux_sym_9419.aux_sym_353 _, aux_sym_9419.const _]
  · simp only [auxDef_10705, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
  · simp only [auxDef_10705, Option.elim, Sum.elim_inr]

lemma exists_of_scheme_card_lem_2 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.AuxNs149 D j (j + 1)) {T : AuxNs6024 H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : aux_sym_5976 1 T.aux_sym_9411) (aux_sym_6589 : ∀ v, aux_sym_5976 1 (T.aux_sym_10369 v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : AuxNs4271 fl) (hβ : 0 < β)
    {B : aux_sym_788 X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (aux_sym_9652 : Type) [Fintype aux_sym_9652] (κ : ℕ) s (x : aux_sym_9652 → _),
      T.aux_sym_10171 fl κ s x = B.aux_sym_133 ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : aux_sym_1123 (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : AuxNs385.AuxNs429.aux_sym_8605 (aux_sym_7815 l) H G β ld,
      AuxNs385.AuxNs429.cardSumProdDef_3 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * aux_sym_6360 (2 ^ l)⟩ fl π A ∧
        ∀ s v, aux_sym_1448 (K * 2 ^ l * aux_sym_6360 (2 ^ l)) (A s v) := by
  unfold aux_sym_1123 at hK
  obtain ⟨m, hm⟩ := hm
  have aux_sym_1930 : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have h_step_38958 : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) aux_sym_1930
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := aux_le_lem_449 hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) h_step_38958
  have hu := aux_le_lem_5583 (c := auxDef_10668 (card H) (card G) β ld) aux_sym_1930 hm
  have hlg : 2 ^ l ≤ 2 ^ l * aux_sym_6360 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold aux_sym_6360; positivity)
  let ε : Fin m × Fin n ≃ zmodDef l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (aux_sym_4874 (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (zmodDef l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using aux_le_lem_2710 (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have aux_sym_1480 : AuxNs2627 H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (auxDef_10668 (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ aux_sym_1930)
    · have := Nat.le_mul_of_pos_right (card H) aux_sym_1930
      have := Nat.div_le_self n 4
      simp [auxDef_10668]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * aux_sym_6360 (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd aux_sym_6589 aux_sym_1480 ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * aux_sym_6360 (2 ^ l)⟩)
    (by simpa [← hm] using aux_le_lem_6633 hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using aux_le_lem_62 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => aux_lem_18852 (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem le_of_submodule_lem_28 {k d β ld b K C C' n J : ℕ} {g : Fin d → zmodDef k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span aux_sym_4354 (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (zmodDef k)), DecidablePred
      fun x : zmodDef k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {aux_sym_4725 : DecidableEq (zmodDef k)} {aux_sym_5959 : Fintype (zmodDef k × Fin d)} {aux_sym_6145 : DecidableEq (zmodDef k × Fin d)}
    (h : ∀ π : Equiv.Perm (zmodDef k), AuxNs40 (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@sumProdDef_5 _ (zmodDef k × Fin d) Pi.instFintype aux_sym_4725 aux_sym_5959 aux_sym_6145 _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : aux_sym_1123 (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (aux_sym_5952 : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.AuxNs346 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : zmodDef k,
        ∃ A : AuxNs385.AuxNs429.aux_sym_8605 (aux_sym_7815 l) (zmodDef k) (Fin d) β ld,
          AuxNs385.AuxNs429.cardSumProdDef_3 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * aux_sym_6360 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, aux_sym_1448 (K * 2 ^ l * aux_sym_6360 (2 ^ l)) (A s v) ∧
          ∀ a, AuxNs6840 j (j + 1) (A s v a) ∧ aux_sym_2804 D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * aux_sym_6360 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (zmodDef k)) = h_step_40440 from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : zmodDef k => scheme_exists_lem_2 (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨aux_sym_10963, hI⟩ : ∃ aux_sym_10963 : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (aux_sym_10963 y).2 = (aux_sym_10963 y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (AuxStruct50 J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using aux_sym_5952)
  obtain ⟨φ, h_step_7997, h_step_48764⟩ := aux_sym_3100 (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => of_card_lem_83 (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) aux_sym_10963) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold aux_sym_1123 at hK
      have aux_sym_1930 : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) aux_sym_1930
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, h_step_7997, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (aux_sym_227 j φ).AuxNs149 D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (h_step_7997 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := h_step_48764 _ j (aux_lem_5453 j φ) q
  obtain ⟨R, r1, r2⟩ := exists_of_scheme_card_lem_2 (V := aux_sym_227 j φ) ok t1 t2 0 ⟨0, hd⟩ (of_submodule_lem_13 hg) hβ (hB q)
    (toX := fun y v => aux_sym_10963 fun l => y (v, l)) aux_sym_9222 (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨aux_sym_5976.lift' (V := aux_sym_227 j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨aux_sym_5976.aux_sym_2 (V := aux_sym_227 j φ) (r2 s v) ok fun p => a p.1 p.2,
      aux_sym_5976.aux_sym_9458 (V := aux_sym_227 j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end aux_sym_4249.AuxNs385.AuxNs821
