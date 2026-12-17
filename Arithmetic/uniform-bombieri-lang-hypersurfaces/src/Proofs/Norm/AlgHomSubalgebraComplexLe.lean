import Proofs.Derivation.DerivationSubalgebraComplex

noncomputable section

open Set

namespace aux_sym_5167.AuxNs228

open aux_sym_7962 aux_sym_7962.Cone aux_sym_7962.aux_sym_279
open AuxNs5459 (aux_sym_1914 AuxNs4911)

theorem aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_le_of_complex_lem_86 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem aux_le_lem_837 {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : aux_sym_1914 v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem aux_le_lem_3980 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, aux_sym_1914 v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => aux_le_lem_837 v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem aux_lem_585 (φ : aux_sym_7939 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [aux_sym_7939.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem aux_lem_531 (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [aux_sym_7939.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  simp only [aux_sym_7939.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem aux_lem_253 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← aux_lem_585 φ hs hs', mul_inv_cancel₀ h₀, aux_lem_319]; exact one_ne_zero)

theorem aux_lt_lem_788 {ι : Type} [Fintype ι] (φ : aux_sym_7939 R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < aux_sym_1914 (φ.aux_sym_317 w) :=
  (pow_pos (norm_pos_iff.2 (aux_lem_253 φ hs hs' h₀)) 2).trans_le (norm_le_of_complex_lem_86 (φ.aux_sym_317 w) i)

theorem aux_lem_29656 (A : AuxNs5089 k K n) (P : AuxNs28 K) (a : Fin A.N → Fin n → ℕ) {U : aux_sym_2191 (aux_sym_7939 R) n}
    (c M s r : ℕ) (real : DerivationStruct U A.auxDef_261 A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * auxDef_8304 A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * auxDef_8304 A a b₀)⁻¹ ∈ R)
    (h_step_36316 : A.σ b₀ ^ c * auxDef_8304 A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), AuxNs4911 k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * auxDef_8304 A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.aux_decl_379 (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.aux_sym_5639 _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (aux_sym_7939.val q), ⟨fun O σ hσ => ((real.aux_sym_11016 q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.aux_sym_645.2.nonempty
    exact aux_lem_253 x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := aux_lt_lem_788 φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ aux_sym_1914 (φ.aux_sym_317 (P.w 1)) := by simpa [aux_sym_7939.aux_sym_317, one, aux_lem_319] using norm_le_of_complex_lem_86 (φ.aux_sym_317 (P.w 1)) l₀
  have h_step_48235 := aux_lt_lem_788 φ (w := fun b => A.σ b ^ c * auxDef_8304 A a b) b₀ (hω b₀) inv h_step_36316
  have N₄ := aux_sym_6697 (φ.aux_sym_317 (P.w 4))
  have h_step_41419 := aux_sym_6697 (φ.aux_sym_317 A.auxDef_261)
  have sum : aux_sym_1914 (φ.aux_sym_317 (A.w ∘ A.o)) = 1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261) := by
    simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, Fin.sum_univ_succ, Function.comp, A.one, aux_lem_319, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := aux_le_lem_3980 (φ.aux_sym_317 (P.w 0))
  obtain ⟨i, hi⟩ := aux_le_lem_3980 (φ.aux_sym_317 (A.w ∘ A.o))
  rw [sum] at hi
  have aux_sym_425 := aux_le_lem_837 (φ.aux_sym_317 fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * auxDef_8304 A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * auxDef_8304 A a b) ^ M * (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r) fun y => by
      rw [aux_sym_7939.aux_sym_317, aux_lem_585 φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), aux_lem_531 φ (hω _), aux_lem_531 φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (norm_le_of_complex_lem_86 (φ.aux_sym_317 fun b => A.σ b ^ c * auxDef_8304 A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((norm_le_of_complex_lem_86 (φ.aux_sym_317 (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) aux_sym_425 (aux_sym_6697 _) (by positivity))
  rw [aux_lem_585 φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), aux_lem_585 φ (R.pow_mem (hw 0 _).1 _) hq,
    aux_lem_531 φ (hw 0 _).1, aux_lem_531 φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * auxDef_8304 A a b) ^ M *
      (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4))) ^ r * aux_sym_1914 (φ.aux_sym_317 (P.w 1)) ^ s /
        (aux_sym_1914 (φ.aux_sym_317 (P.w 0)) ^ s * (1 + aux_sym_1914 (φ.aux_sym_317 A.auxDef_261)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, aux_decl_386, AuxNs28.aux_decl_202, AuxNs28.aux_sym_7269, aux_sym_2191.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end aux_sym_5167.AuxNs228
