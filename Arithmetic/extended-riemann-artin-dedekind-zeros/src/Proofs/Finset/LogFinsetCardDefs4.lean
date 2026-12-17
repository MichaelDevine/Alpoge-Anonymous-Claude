module

public import Proofs.Topology.ZmodFilterLog5
public import Proofs.Matrix.MatrixNormFinsetDefs2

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
attribute [local instance] Val.aux_sym_209
structure aux_sym_10920 (l : ℕ) where
  aux_sym_2821 : Type
  aux_sym_6599 : aux_sym_2821 → Type
  [aux_sym_7635 : Fintype aux_sym_2821] [aux_sym_4725 : ∀ k, Fintype (aux_sym_6599 k)]
  base : ∀ k, (aux_sym_6599 k → aux_sym_7815 l) → aux_sym_7418
attribute [instance] aux_sym_10920.aux_sym_7635 aux_sym_10920.aux_sym_4725
def aux_sym_10920.aux_sym_6738 {l} (𝓜 : aux_sym_10920 l) (Λ : Type) (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  ∃ (k : 𝓜.aux_sym_2821) (arg : 𝓜.aux_sym_6599 k → Option Λ) (sh : 𝓜.aux_sym_6599 k → zmodDef l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def AuxNs4362 {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ aux_sym_6047 S μ
def aux_sym_305 {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace AuxNs429
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def AuxStruct4 (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ aux_sym_6047 S μ
lemma AuxStruct4.mono (h : AuxStruct4 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : AuxStruct4 M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, aux_lem_18852 c h2⟩
lemma AuxStruct4.map (h : AuxStruct4 M S ν) (g : N → α) : AuxStruct4 M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma AuxStruct4.comp (h : AuxStruct4 M S ν) (r : R → R') : AuxStruct4 M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, aux_lem_20789 c (Sum.map r id)⟩
lemma AuxStruct4.const (n : N) : AuxStruct4 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    aux_lem_33111 aux_lem_2250 fun _ => aux_eq_lem_2840 (funext nofun)⟩
lemma AuxStruct4.aux_decl_151 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, AuxStruct4 M S (ν i)) :
    AuxStruct4 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold AuxStruct4 at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine aux_lem_33111 (card_lem_107 fun i => aux_lem_20789 (h3 i) (Sum.map id (Sigma.mk i))) fun x => aux_eq_lem_4920 ?_
    simp [funext_iff, Sigma.forall]
lemma AuxStruct4.aux_sym_352 {ν' : (R → F) → α} (h : AuxStruct4 M S ν) (h' : AuxStruct4 M' S' ν') :
    AuxStruct4 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', aux_sym_10547, h_step_48525, h2', h_step_54981⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), aux_sym_10547 (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 h_step_48525
  · exact aux_lem_33111 (aux_lem_26413 (aux_lem_20789 h3 (Sum.map id Sum.inl)) (aux_lem_20789 h_step_54981 (Sum.map id Sum.inr)))
      fun x =>
      aux_eq_lem_4920 (by simp [funext_iff, Sum.forall])
lemma AuxStruct4.aux_sym_39 [Fintype ι] (h : AuxStruct4 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    AuxStruct4 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, aux_sym_8261, by simp, fun ω => (aux_sym_845 (hw _ _)).symm, ?_⟩
  have hg : aux_sym_6047 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    aux_lem_20789 hμ (Sum.map Sum.inl id)
  have aux_sym_6589 (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine aux_lem_33111 (aux_lem_18852 (aux_sym_6047.use hg <| card_lem_81 (G := ι) aux_sym_6589
    (p := fun x V => aux_sym_8261 (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (card_lem_107 fun j => card_lem_110 (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const 0)
      fun z => aux_sym_294 (aux_sym_8261 (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (card_sum_eq_lem_3 (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact aux_eq_lem_4920 ⟨fun e => (congrArg aux_sym_8261 e).trans (aux_sym_845 (hw _ _)), aux_sym_4108⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : aux_sym_190 (Fin z) z}
lemma aux_le_lem_9505 (h : c ≤ c') : Γ.aux_decl_53 c ≤ Γ.aux_decl_53 c' := aux_lem_27392 h
lemma aux_lem_2726 (n) : n * Γ.aux_decl_53 c ≤ Γ.aux_decl_53 (n + c) := aux_sym_10792 n
lemma aux_lem_7644 {a b} (h : a ≤ Γ.aux_decl_53 c) (h' : b ≤ Γ.aux_decl_53 c') : a + b ≤ Γ.aux_decl_53 (2 + (c + c')) := aux_lem_32305 h h'
lemma aux_le_lem_325 : z ^ c ≤ Γ.aux_decl_53 c := aux_sym_7684
def aux_sym_3631 (Γ : aux_sym_190 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := AuxStruct4 (z ^ (c + 2)) (Γ.aux_decl_53 c) ν
def AuxNs4571 (Γ : aux_sym_190 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := AuxStruct4 (Γ.aux_decl_53 c) (Γ.aux_decl_53 c) ν
lemma aux_sym_3631.mono (h : aux_sym_3631 Γ c ν) (hc : c ≤ c') : aux_sym_3631 Γ c' ν := AuxStruct4.mono h (aux_sym_2007 (by omega)) (aux_le_lem_9505 hc)
lemma AuxNs4571.mono (h : AuxNs4571 Γ c ν) (hc : c ≤ c') : AuxNs4571 Γ c' ν := AuxStruct4.mono h (aux_le_lem_9505 hc) (aux_le_lem_9505 hc)
lemma aux_sym_3631.aux_sym_1860 (h : aux_sym_3631 Γ c ν) : AuxNs4571 Γ (c + 2) ν := AuxStruct4.mono h aux_le_lem_325 (aux_le_lem_9505 (by omega))
lemma AuxNs4571.up (h : AuxNs4571 Γ c ν) : AuxNs4571 (Γ.up c) 0 ν :=
  AuxStruct4.mono h (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]) (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53])
lemma aux_sym_3631.map (h : aux_sym_3631 Γ c ν) (g : N → α) : aux_sym_3631 Γ c fun ω => g (ν ω) := AuxStruct4.map h g
lemma aux_sym_3631.congr (h : aux_sym_3631 Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : aux_sym_3631 Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma aux_sym_3631.comp (h : aux_sym_3631 Γ c ν) (r : R → R') : aux_sym_3631 Γ c fun ω => ν fun i => ω (r i) := AuxStruct4.comp h r
lemma aux_sym_3631.const (n : N) : aux_sym_3631 Γ c fun _ : R → F => n :=
  (AuxStruct4.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma aux_sym_3631.aux_decl_151 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, aux_sym_3631 Γ c (ν i)) :
    aux_sym_3631 Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (AuxStruct4.aux_decl_151 h).mono (by rw [← pow_mul]; exact aux_sym_2007 (by nlinarith)) ((aux_lem_2726 _).trans (aux_le_lem_9505 (by nlinarith)))
lemma aux_sym_3631.aux_sym_352 {ν' : (R → F) → α} (h : aux_sym_3631 Γ c ν) (h' : aux_sym_3631 Γ c' ν') :
    aux_sym_3631 Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (AuxStruct4.aux_sym_352 h h').mono (by rw [← pow_add]; exact aux_sym_2007 (by omega)) (aux_lem_7644 le_rfl le_rfl)
lemma aux_sym_3631.sum' [Fintype ι] (h : aux_sym_3631 Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : aux_sym_10453 z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    AuxStruct4 (2 * m) (Γ.aux_decl_53 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (AuxStruct4.aux_sym_39 h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (aux_lem_7644 le_rfl ((aux_lem_1546 (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 400) (aux_sym_7340 hι (pow_zero z).ge)) le_rfl)
    (h2.trans (aux_lem_1546 (aux_le_lem_1591 2) hm))).trans aux_le_lem_325)).trans (aux_le_lem_9505 (by omega))
lemma aux_sym_3631.aux_sym_4293 [Fintype ι] (h : aux_sym_3631 Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : aux_sym_10453 z c' ι) :
    aux_sym_3631 Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  aux_sym_3631.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((aux_lem_1546 (aux_le_lem_1591 2) le_rfl).trans (aux_sym_2007 (by omega))) le_rfl) fun _ => card_filter _ _
lemma aux_sym_3631.aux_decl_158 (r : R) : aux_sym_3631 Γ 412 fun ω => ω r := by
  refine aux_sym_3631.congr ((((aux_sym_3631.const (c := 0) ()).aux_sym_4293 (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [aux_sym_10453])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma aux_sym_3631.up {n : (R → F) → ℕ} (h : aux_sym_3631 Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    aux_sym_3631 (Γ.up c') 0 n := by
  have := hz.out
  refine aux_sym_3631.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [aux_sym_10453]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((aux_le_lem_9505 (by omega)).trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]))) fun ω => by simp [min_eq_left (hn ω)]
lemma AuxNs4571.aux_lem_591 {p : (R → F) → Prop} (h : AuxNs4571 Γ c ν) (hp : aux_sym_3631 Γ c' p) (g : N → α) (d : α) :
    AuxNs4571 Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [aux_sym_10453])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.aux_sym_352 h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((aux_lem_2726 2).trans (aux_le_lem_9505 (by omega)))
    ((aux_lem_7644 le_rfl le_rfl).trans (aux_le_lem_9505 (by omega)))

end AuxNs429
end
end aux_sym_4249.AuxNs385
