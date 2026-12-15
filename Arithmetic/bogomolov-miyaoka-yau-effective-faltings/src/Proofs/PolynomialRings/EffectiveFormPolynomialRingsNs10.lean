import Mathlib

noncomputable section

namespace Arithmetic2.EffectiveForm

class PolynomialRingsNs10 (α : Type) where
  sz : α → ℕ

export PolynomialRingsNs10 (sz)

instance : PolynomialRingsNs10 ℕ := ⟨id⟩
instance : PolynomialRingsNs10 ℤ := ⟨Int.natAbs⟩
instance : PolynomialRingsNs10 ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : PolynomialRingsNs10 Unit := ⟨fun _ => 0⟩
instance {α β : Type} [PolynomialRingsNs10 α] [PolynomialRingsNs10 β] : PolynomialRingsNs10 (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [PolynomialRingsNs10 α] {J : α → Type} : PolynomialRingsNs10 (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [PolynomialRingsNs10 α] {p : α → Prop} : PolynomialRingsNs10 (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [PolynomialRingsNs10 α] [PolynomialRingsNs10 β] [PolynomialRingsNs10 γ]

@[fun_prop]
def ArtinGaloisNs2378 (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def FewOptimal (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ ArtinGaloisNs2378 fun a => Nat.card (J a)

def linear_recurrence_exists_of_abs_lem {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem artin_galois_eq_lem_2354 (n : ℕ) : sz n = n := rfl
theorem artin_galois_eq_lem_892 (n : ℤ) : sz n = n.natAbs := rfl
theorem abs_eq_lem_1546 (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem polynomial_rings_eq_lem_1688 (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem abs_le_lem_1540 {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem abs_iff_lem_116 (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem computable_abs_sum_iff_lem {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem computable_sum_mem_lem_4 {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace ArtinGaloisNs2378

theorem measurable_le_lem {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : ArtinGaloisNs2378 f :=
  ⟨_, computable_sum_mem_lem_4 h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem polynomial_rings_le_of_computable_lem {B : ℕ → ℕ} (h : Computable B) : ArtinGaloisNs2378 B := measurable_le_lem h fun _ => le_rfl

theorem polynomial_rings_eq_lem_4632 {f : α → β} {g : α → γ} (h : ArtinGaloisNs2378 g) (le : ∀ a, sz (f a) ≤ sz (g a)) : ArtinGaloisNs2378 f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem core_arithmetic_le_lem_78 {f g : α → ℕ} (h : ArtinGaloisNs2378 g) (le : ∀ a, f a ≤ g a) : ArtinGaloisNs2378 f := h.polynomial_rings_eq_lem_4632 le

theorem polynomial_rings_eq_of_abs_lem_12 {f g : α → ℝ} (h : ArtinGaloisNs2378 g) (le : ∀ a, |f a| ≤ g a) : ArtinGaloisNs2378 f :=
  h.polynomial_rings_eq_lem_4632 fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : ArtinGaloisNs2378 fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : ArtinGaloisNs2378 fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => sz (f a) := h

@[fun_prop] theorem computable_eq_lem_10 {f : α → β × γ} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).1 := h.polynomial_rings_eq_lem_4632 fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).2 := h.polynomial_rings_eq_lem_4632 fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem mvpoly_poly_eq_lem_28 {f : α → β} {g : α → γ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem matrixDetDef {J : β → Type} {f : α → Σ b, J b} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).1 := h

theorem polynomial_rings_eq_lem_5544 {J : β → Type} {f : α → β} (h : ArtinGaloisNs2378 f) (j : ∀ a, J (f a)) :
    ArtinGaloisNs2378 fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem core_arithmetic_prop_lem_12 {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => f a - g a := hf.core_arithmetic_le_lem_78 fun _ => Nat.sub_le _ _

@[fun_prop] theorem core_arithmetic_eq_lem_300 {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => f a / g a := hf.core_arithmetic_le_lem_78 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => max (f a) (g a) :=
  (hf.add hg).core_arithmetic_le_lem_78 fun _ => by omega

@[fun_prop] theorem factorial_2 {f : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).factorial :=
  (hf.pow hf).core_arithmetic_le_lem_78 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem matrix_det_eq_lem_2 {f : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a : ℝ) :=
  hf.polynomial_rings_eq_lem_4632 fun _ => computable_abs_sum_iff_lem.2 (by simp)

@[fun_prop] theorem polynomial_rings_eq_lem_1256 {f : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a : ℤ) := hf

@[fun_prop] theorem polynomial_rings_eq_lem_3140 {f : α → ℤ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => -f a :=
  hf.polynomial_rings_eq_lem_4632 fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem computable_eq_lem_44 {f : α → ℤ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).natAbs := hf

@[fun_prop] theorem primePrimeDef_2 {f : α → ℝ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => ⌈f a⌉₊ :=
  hf.polynomial_rings_eq_lem_4632 fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem exp_abs_eq_lem {f : α → ℝ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => |f a| := hf.polynomial_rings_eq_lem_4632 fun _ => by simp [abs_eq_lem_1546]

@[fun_prop] theorem mvpoly_poly_eq_lem_14 {f : α → ℝ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => -f a := hf.polynomial_rings_eq_lem_4632 fun _ => by simp [abs_eq_lem_1546]

@[fun_prop] theorem polynomial_rings_eq_lem_6698 {f g : α → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a + g a :=
  (hf.size.add hg.size).polynomial_rings_eq_lem_4632 fun _ => computable_abs_sum_iff_lem.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (abs_iff_lem_116 _) (abs_iff_lem_116 _)))

@[fun_prop] theorem polynomial_rings_eq_lem_2912 {f g : α → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.polynomial_rings_eq_lem_6698 hg.mvpoly_poly_eq_lem_14

@[fun_prop] theorem polynomial_rings_eq_lem_2186 {f g : α → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a * g a :=
  (hf.size.mul hg.size).polynomial_rings_eq_lem_4632 fun _ => computable_abs_sum_iff_lem.2 (by
    simpa [abs_mul] using mul_le_mul (abs_iff_lem_116 _) (abs_iff_lem_116 _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem polynomial_rings_eq_lem_7318 {f : α → ℝ} {g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a ^ g a :=
  (hf.size.pow hg).polynomial_rings_eq_lem_4632 fun _ => computable_abs_sum_iff_lem.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_iff_lem_116 _) _)

@[fun_prop] theorem exp_eq_lem_86 {f g : α → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => Max.max (f a) (g a) :=
  (hf.exp_abs_eq_lem.polynomial_rings_eq_lem_6698 hg.exp_abs_eq_lem).polynomial_rings_eq_of_abs_lem_12 fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).polynomial_rings_eq_lem_7318 hf.size).polynomial_rings_eq_of_abs_lem_12 fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_iff_lem_116 _))

@[fun_prop] theorem log_eq_lem {f : α → ℝ} (hf : ArtinGaloisNs2378 f) (c : ℝ) : ArtinGaloisNs2378 fun a => f a / c := hf.polynomial_rings_eq_lem_2186 (const c⁻¹)

theorem log_eq_lem_178 {f : α → ℕ} (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => Real.log (f a) :=
  hf.matrix_det_eq_lem_2.polynomial_rings_eq_of_abs_lem_12 fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem log_eq_lem_2 {f : α → ℝ} (hf : ArtinGaloisNs2378 f) (hi : ArtinGaloisNs2378 fun a => (f a)⁻¹) : ArtinGaloisNs2378 fun a => Real.log (f a) :=
  (hf.exp_abs_eq_lem.polynomial_rings_eq_lem_6698 hi.exp_abs_eq_lem).polynomial_rings_eq_of_abs_lem_12 fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ncard_eq_lem {J : α → Type} {f : (Σ a, J a) → β} (h : ArtinGaloisNs2378 f) :
    ∃ c : α → ℕ, ArtinGaloisNs2378 c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : ArtinGaloisNs2378 f) : ∃ B : ℕ → ℕ, ArtinGaloisNs2378 B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, polynomial_rings_le_of_computable_lem c, m, fun a => computable_abs_sum_iff_lem.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : ArtinGaloisNs2378 G) : ∃ H : ℕ → ℕ, ArtinGaloisNs2378 H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, coreArithmeticDef_2596, coreArithmeticDef_2504⟩ := polynomial_rings_le_of_computable_lem cF
  refine ⟨H, polynomial_rings_le_of_computable_lem cH, coreArithmeticDef_2596, fun x n b hn h0 hs => le_trans ?_ (coreArithmeticDef_2504 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end ArtinGaloisNs2378

namespace FewOptimal
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : ArtinGaloisNs2378 n) : FewOptimal fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : FewOptimal fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : FewOptimal J) {f : β → α} (hf : ArtinGaloisNs2378 f) : FewOptimal fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem polynomial_rings_eq_of_inj_lem (h : FewOptimal J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : FewOptimal J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.core_arithmetic_le_lem_78 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem polynomial_rings_eq_lem_44 (h : FewOptimal J) (p : ∀ a, J a → Prop) : FewOptimal fun a => {j // p a j} :=
  h.polynomial_rings_eq_of_inj_lem (fun _ j => j.1) fun _ => Subtype.val_injective

theorem sum_prod_mem_of_mvpoly_poly_lem (h : FewOptimal J) (h' : FewOptimal J') : FewOptimal fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem core_arithmetic_prop_lem_8 (h : FewOptimal J) (h' : FewOptimal J') : FewOptimal fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : FewOptimal J) : FewOptimal fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem polynomial_rings_eq_lem_20 (h : FewOptimal J) (h' : FewOptimal J') : FewOptimal fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem matrix_linear_eq_of_submodule_lem_4 (h : FewOptimal J) : FewOptimal fun a => Finset (J a) :=
  (h.polynomial_rings_eq_lem_20 (const Prop)).polynomial_rings_eq_of_inj_lem (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem matrixDetDef (h : FewOptimal J) {I : ∀ a, J a → Type} (h' : FewOptimal fun p : Σ a, J a => I p.1 p.2) : FewOptimal fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := h'.2.ncard_eq_lem
  refine ⟨fun _ => inferInstance, (h.2.mul prod_eq_of_matrix_sum_lem).core_arithmetic_le_lem_78 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end FewOptimal

example (f : ℕ × ℝ → ℝ) (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end Arithmetic2.EffectiveForm
