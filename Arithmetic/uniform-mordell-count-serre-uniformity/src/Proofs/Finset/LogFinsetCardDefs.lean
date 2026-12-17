module

public import Proofs.Topology.ZmodFilterLog
public import Proofs.Matrix.MatrixNormFinsetDefs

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
lemma AuxStruct4.mono (h : AuxStruct4 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : AuxStruct4 M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, aux_lem_18852 c h2⟩
lemma AuxStruct4.map (h : AuxStruct4 M S ν) (g : N → α) : AuxStruct4 M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma AuxStruct4.comp (h : AuxStruct4 M S ν) (r : R → R') : AuxStruct4 M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, aux_lem_20789 c (Sum.map r id)⟩
lemma AuxStruct4.const (n : N) : AuxStruct4 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    aux_lem_33111 aux_lem_2250 fun _ => by simp [funext_iff]⟩
lemma AuxStruct4.aux_decl_151 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, AuxStruct4 M S (ν i)) :
    AuxStruct4 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, aux_lem_33111 (card_lem_107 fun i => aux_lem_20789 (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma AuxStruct4.aux_sym_352 {ν' : (R → F) → α} (h : AuxStruct4 M S ν) (h' : AuxStruct4 M' S' ν') :
    AuxStruct4 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    aux_lem_33111 (aux_lem_26413 (aux_lem_20789 c (Sum.map id .inl)) (aux_lem_20789 c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma AuxStruct4.aux_sym_39 [Fintype ι] (h : AuxStruct4 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    AuxStruct4 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => aux_sym_7789 _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), aux_sym_8261, by simp,
    fun ω => (aux_sym_845 (hw _ _)).symm, ?_⟩
  have k := aux_sym_6047.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (aux_lem_20789 c (Sum.map Sum.inl id))
    (card_lem_81 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => aux_sym_8261 (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (card_lem_107 fun j => card_lem_110 (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
          · exact aux_sym_9419.aux_sym_353 _)
        fun u => aux_sym_294 (aux_sym_8261 (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (card_sum_eq_lem_3 (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _))
  refine aux_lem_33111 (aux_lem_18852 k ?_) fun x => aux_eq_lem_4920 ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ aux_sym_845 (hw _ _), aux_sym_4108⟩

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
lemma aux_sym_3631.congr (h : aux_sym_3631 Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : aux_sym_3631 Γ c ν' := by rwa [funext e]
lemma aux_sym_3631.comp (h : aux_sym_3631 Γ c ν) (r : R → R') : aux_sym_3631 Γ c fun ω => ν fun i => ω (r i) := AuxStruct4.comp h r
lemma aux_sym_3631.const (n : N) : aux_sym_3631 Γ c fun _ : R → F => n := (AuxStruct4.const n).mono (aux_sym_2007 (c := 0) zero_le) zero_le
lemma aux_sym_3631.aux_decl_151 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, aux_sym_3631 Γ c (ν i)) :
    aux_sym_3631 Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (AuxStruct4.aux_decl_151 h).mono (by rw [← pow_mul]; exact aux_sym_2007 (by nlinarith)) ((aux_lem_2726 _).trans (aux_le_lem_9505 (by nlinarith)))
lemma aux_sym_3631.aux_sym_352 {ν' : (R → F) → α} (h : aux_sym_3631 Γ c ν) (h' : aux_sym_3631 Γ c' ν') :
    aux_sym_3631 Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (AuxStruct4.aux_sym_352 h h').mono ((aux_lem_1546 le_rfl le_rfl).trans (aux_sym_2007 (by omega))) (aux_lem_7644 le_rfl le_rfl)
lemma aux_sym_3631.sum' [Fintype ι] (h : aux_sym_3631 Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : aux_sym_10453 z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    AuxStruct4 (2 * m) (Γ.aux_decl_53 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (AuxStruct4.aux_sym_39 h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((aux_lem_7644 le_rfl ((aux_lem_1546 (aux_lem_1546 (aux_lem_1546 (aux_le_lem_1591 400)
    (aux_sym_7340 hι (aux_sym_2007 (c := 0) le_rfl))) le_rfl) (k.trans (aux_lem_1546 (aux_le_lem_1591 2) hm))).trans aux_le_lem_325)).trans (aux_le_lem_9505 (by omega)))
lemma aux_sym_3631.aux_sym_4293 [Fintype ι] (h : aux_sym_3631 Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : aux_sym_10453 z c' ι) :
    aux_sym_3631 Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (aux_sym_2007 (c := 0) zero_le)).mono
    ((aux_lem_1546 (aux_le_lem_1591 2) le_rfl).trans (aux_sym_2007 (by omega))) le_rfl
lemma aux_sym_3631.aux_decl_158 (r : R) : aux_sym_3631 Γ 412 fun ω => ω r :=
  (((aux_sym_3631.const (c := 0) ()).aux_sym_4293 (fun _ : Unit => r) (fun _ _ t => t = 1) (aux_sym_10453.aux_sym_2745 _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma aux_sym_3631.up {n : (R → F) → ℕ} (h : aux_sym_3631 Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    aux_sym_3631 (Γ.up c') 0 n := by
  have := hz.out
  refine aux_sym_3631.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (aux_sym_10453.aux_sym_2745 _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((aux_le_lem_9505 hc).trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]))) (by simp [hn])
lemma AuxNs4571.aux_lem_591 {p : (R → F) → Prop} (h : AuxNs4571 Γ c ν) (hp : aux_sym_3631 Γ c' p) (g : N → α) (d : α) :
    AuxNs4571 Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (aux_sym_10453.aux_sym_2745 _) (m := 1)
    (aux_sym_2007 (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).aux_sym_352 h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((aux_lem_2726 2).trans (aux_le_lem_9505 (by omega : _ ≤ c + 2 * c' + 414)))
    ((aux_lem_7644 le_rfl le_rfl).trans (aux_le_lem_9505 (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [AuxNs4571] using this

end AuxNs429
end
end aux_sym_4249.AuxNs385
