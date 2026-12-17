import Mathlib

noncomputable section

namespace aux_sym_5167.aux_sym_7037

class AuxNs32 (α : Type) where
  sz : α → ℕ

export AuxNs32 (sz)

instance : AuxNs32 ℕ := ⟨id⟩
instance : AuxNs32 ℤ := ⟨Int.natAbs⟩
instance : AuxNs32 ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : AuxNs32 Unit := ⟨fun _ => 0⟩
instance {α β : Type} [AuxNs32 α] [AuxNs32 β] : AuxNs32 (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [AuxNs32 α] {J : α → Type} : AuxNs32 (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [AuxNs32 α] {p : α → Prop} : AuxNs32 (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [AuxNs32 α] [AuxNs32 β] [AuxNs32 γ]

@[fun_prop]
def AuxNs5212 (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def AuxNs1384 (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ AuxNs5212 fun a => Nat.card (J a)

def aux_sym_5460 {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem aux_lem_7592 (n : ℕ) : sz n = n := rfl
theorem aux_lem_3017 (n : ℤ) : sz n = n.natAbs := rfl
theorem aux_eq_lem_16492 (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem aux_eq_lem_3996 (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem aux_eq_lem_10666 {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem aux_le_lem_5427 (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem aux_iff_lem_1272 {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem computable_finset_mem_lem_4 {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace AuxNs5212

theorem aux_lem_216 {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : AuxNs5212 f :=
  ⟨_, computable_finset_mem_lem_4 h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem of_computable_lem_20 {B : ℕ → ℕ} (h : Computable B) : AuxNs5212 B := aux_lem_216 h fun _ => le_rfl

theorem aux_lem_20965 {f : α → β} {g : α → γ} (h : AuxNs5212 g) (le : ∀ a, sz (f a) ≤ sz (g a)) : AuxNs5212 f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem aux_sym_224 {f g : α → ℕ} (h : AuxNs5212 g) (le : ∀ a, f a ≤ g a) : AuxNs5212 f := h.aux_lem_20965 le

theorem aux_lem_20839 {f g : α → ℝ} (h : AuxNs5212 g) (le : ∀ a, |f a| ≤ g a) : AuxNs5212 f :=
  h.aux_lem_20965 fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : AuxNs5212 fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : AuxNs5212 fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : AuxNs5212 f) : AuxNs5212 fun a => sz (f a) := h

@[fun_prop] theorem aux_decl_90 {f : α → β × γ} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).1 := h.aux_lem_20965 fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).2 := h.aux_lem_20965 fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem aux_sym_352 {f : α → β} {g : α → γ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem aux_decl_341 {J : β → Type} {f : α → Σ b, J b} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).1 := h

theorem aux_lem_24839 {J : β → Type} {f : α → β} (h : AuxNs5212 f) (j : ∀ a, J (f a)) :
    AuxNs5212 fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem aux_sym_60 {f g : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => f a - g a := hf.aux_sym_224 fun _ => Nat.sub_le _ _

@[fun_prop] theorem aux_decl_448 {f g : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => f a / g a := hf.aux_sym_224 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => max (f a) (g a) :=
  (hf.add hg).aux_sym_224 fun _ => by omega

@[fun_prop] theorem aux_decl_18 {f : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => (f a).factorial :=
  (hf.pow hf).aux_sym_224 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem aux_decl_221 {f : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => (f a : ℝ) :=
  hf.aux_lem_20965 fun _ => aux_iff_lem_1272.2 (by simp)

@[fun_prop] theorem aux_lem_5904 {f : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => (f a : ℤ) := hf

@[fun_prop] theorem aux_lem_14143 {f : α → ℤ} (hf : AuxNs5212 f) : AuxNs5212 fun a => -f a :=
  hf.aux_lem_20965 fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem aux_lem_505 {f : α → ℤ} (hf : AuxNs5212 f) : AuxNs5212 fun a => (f a).natAbs := hf

@[fun_prop] theorem aux_sym_145 {f : α → ℝ} (hf : AuxNs5212 f) : AuxNs5212 fun a => ⌈f a⌉₊ :=
  hf.aux_lem_20965 fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem aux_lem_90 {f : α → ℝ} (hf : AuxNs5212 f) : AuxNs5212 fun a => |f a| := hf.aux_lem_20965 fun _ => by simp [aux_eq_lem_16492]

@[fun_prop] theorem aux_sym_191 {f : α → ℝ} (hf : AuxNs5212 f) : AuxNs5212 fun a => -f a := hf.aux_lem_20965 fun _ => by simp [aux_eq_lem_16492]

@[fun_prop] theorem aux_lem_30031 {f g : α → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a + g a :=
  (hf.size.add hg.size).aux_lem_20965 fun _ => aux_iff_lem_1272.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (aux_le_lem_5427 _) (aux_le_lem_5427 _)))

@[fun_prop] theorem aux_lem_13128 {f g : α → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.aux_lem_30031 hg.aux_sym_191

@[fun_prop] theorem aux_lem_9962 {f g : α → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a * g a :=
  (hf.size.mul hg.size).aux_lem_20965 fun _ => aux_iff_lem_1272.2 (by
    simpa [abs_mul] using mul_le_mul (aux_le_lem_5427 _) (aux_le_lem_5427 _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem aux_lem_32834 {f : α → ℝ} {g : α → ℕ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a ^ g a :=
  (hf.size.pow hg).aux_lem_20965 fun _ => aux_iff_lem_1272.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (aux_le_lem_5427 _) _)

@[fun_prop] theorem aux_lem_18262 {f g : α → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => Max.max (f a) (g a) :=
  (hf.aux_lem_90.aux_lem_30031 hg.aux_lem_90).aux_lem_20839 fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : AuxNs5212 f) : AuxNs5212 fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).aux_lem_32834 hf.size).aux_lem_20839 fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (aux_le_lem_5427 _))

@[fun_prop] theorem aux_lem_86 {f : α → ℝ} (hf : AuxNs5212 f) (c : ℝ) : AuxNs5212 fun a => f a / c := hf.aux_lem_9962 (const c⁻¹)

theorem log_lem_52 {f : α → ℕ} (hf : AuxNs5212 f) : AuxNs5212 fun a => Real.log (f a) :=
  hf.aux_decl_221.aux_lem_20839 fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem aux_decl_95 {f : α → ℝ} (hf : AuxNs5212 f) (hi : AuxNs5212 fun a => (f a)⁻¹) : AuxNs5212 fun a => Real.log (f a) :=
  (hf.aux_lem_90.aux_lem_30031 hi.aux_lem_90).aux_lem_20839 fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem aux_sym_250 {J : α → Type} {f : (Σ a, J a) → β} (h : AuxNs5212 f) :
    ∃ c : α → ℕ, AuxNs5212 c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : AuxNs5212 f) : ∃ B : ℕ → ℕ, AuxNs5212 B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, of_computable_lem_20 c, m, fun a => aux_iff_lem_1272.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : AuxNs5212 G) : ∃ H : ℕ → ℕ, AuxNs5212 H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, aux_sym_9827, aux_sym_9436⟩ := of_computable_lem_20 cF
  refine ⟨H, of_computable_lem_20 cH, aux_sym_9827, fun x n b hn h0 hs => le_trans ?_ (aux_sym_9436 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end AuxNs5212

namespace AuxNs1384
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : AuxNs5212 n) : AuxNs1384 fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : AuxNs1384 fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : AuxNs1384 J) {f : β → α} (hf : AuxNs5212 f) : AuxNs1384 fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem aux_lem_388 (h : AuxNs1384 J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : AuxNs1384 J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.aux_sym_224 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem aux_lem_231 (h : AuxNs1384 J) (p : ∀ a, J a → Prop) : AuxNs1384 fun a => {j // p a j} :=
  h.aux_lem_388 (fun _ j => j.1) fun _ => Subtype.val_injective

theorem aux_decl_100 (h : AuxNs1384 J) (h' : AuxNs1384 J') : AuxNs1384 fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem aux_sym_39 (h : AuxNs1384 J) (h' : AuxNs1384 J') : AuxNs1384 fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : AuxNs1384 J) : AuxNs1384 fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem aux_lem_54 (h : AuxNs1384 J) (h' : AuxNs1384 J') : AuxNs1384 fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem aux_lem_457 (h : AuxNs1384 J) : AuxNs1384 fun a => Finset (J a) :=
  (h.aux_lem_54 (const Prop)).aux_lem_388 (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem aux_decl_341 (h : AuxNs1384 J) {I : ∀ a, J a → Type} (h' : AuxNs1384 fun p : Σ a, J a => I p.1 p.2) : AuxNs1384 fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, aux_sym_6077, hc⟩ := h'.2.aux_sym_250
  refine ⟨fun _ => inferInstance, (h.2.mul aux_sym_6077).aux_sym_224 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end AuxNs1384

example (f : ℕ × ℝ → ℝ) (hf : AuxNs5212 f) : AuxNs5212 fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end aux_sym_5167.aux_sym_7037
