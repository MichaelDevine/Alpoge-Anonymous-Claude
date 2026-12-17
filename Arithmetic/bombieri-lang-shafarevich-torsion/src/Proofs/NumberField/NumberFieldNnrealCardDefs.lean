import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477)

namespace AuxNs6246

structure AuxNs3481 (A : AuxStruct6) (n : ℕ) where
  V : Type
  R : Type
  fld_298 : Fintype V
  fld_386 : DecidableEq V
  aux_sym_618 : Fintype R
  fld_2466 : DecidableEq R
  Z : V → auxDef_263
  z : V → ℝ
  w : R → V → A.AuxStruct4
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] AuxNs3481.fld_298 AuxNs3481.fld_386 AuxNs3481.aux_sym_618 AuxNs3481.fld_2466

variable {A : AuxStruct6} {n : ℕ}

def auxDef_892 (K : aux_sym_190 A n) (s : AuxNs3481 A n) (p : aux_sym_4202 × (s.V → auxDef_263)) : Prop :=
  AuxNs6477 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.aux_sym_8586 (Sum.elim s.Z p.2) (aux_sym_3491 s.w s.w) (aux_sym_3343 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    aux_sym_1573 K.S (aux_sym_3343 s.a s.a) 0 = √2 * aux_sym_1573 K.S s.a 0

open Classical in
def aux_sym_357 (K : aux_sym_190 A n) (s : AuxNs3481 A n) : aux_sym_4202 × (s.V → auxDef_263) :=
  if h : ∃ p, auxDef_892 K s p then h.choose else (1, s.Z)

theorem aux_lem_26416 {K : aux_sym_190 A n} {s : AuxNs3481 A n} (h : ∃ p, auxDef_892 K s p) :
    auxDef_892 K s (aux_sym_357 K s) := by
  unfold aux_sym_357
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : aux_sym_190 A n) (s : AuxNs3481 A n) : AuxNs3481 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fld_298 := inferInstance
  fld_386 := inferInstance
  aux_sym_618 := inferInstance
  fld_2466 := inferInstance
  Z := Sum.elim s.Z (aux_sym_357 K s).2
  z := Sum.elim s.z s.z
  w := aux_sym_3491 s.w s.w
  a := aux_sym_3343 s.a s.a
  y := s.y ⊞₂ (aux_sym_357 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def aux_sym_8607 (K : aux_sym_190 A n) (s₀ : AuxNs3481 A n) : ℕ → AuxNs3481 A n
  | 0 => s₀
  | l + 1 => next K (aux_sym_8607 K s₀ l)

structure CardStruct3 (K : aux_sym_190 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : AuxNs3481 A n) : Prop where
  aux_sym_662 : AuxNs6477 s.Z s.z 0
  size : ∀ α, K.aux_sym_10236 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.aux_sym_8586 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.aux_sym_5656 60 + 1)
  aux_sym_4293 : s.c + 1 = 2 ^ (l + 1)
  gram : aux_sym_1573 K.S s.a 0 = √2 ^ l * g

theorem aux_sym_1341 {K : aux_sym_190 A n} (hK : K.AuxNs2514) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem aux_lem_30885 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : AuxNs3481 A n} (hl : l < K.j₀) (I : CardStruct3 K N g l s) :
    CardStruct3 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := aux_sym_1341 hK hl
    have h₂ := hK.aux_le_lem_7539 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.aux_sym_4293]
  obtain ⟨g', Z', h_step_36678, hrep, h_step_8739⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.aux_sym_662 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := aux_lem_26416 ⟨(g', Z'), h_step_36678, hrep, h_step_8739⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.aux_sym_5656 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.aux_sym_4293]
  · change aux_sym_1573 K.S (aux_sym_3343 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem aux_le_lem_3196 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {N : ℕ} {g : ℝ} {s₀ : AuxNs3481 A n}
    (h₀ : CardStruct3 K N g 0 s₀) : ∀ l ≤ K.j₀, CardStruct3 K N g l (aux_sym_8607 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => aux_lem_30885 hK hD hl (aux_le_lem_3196 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem aux_le_lem_4329 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hM : AuxNs2823) (hB : AuxNs2765) (hR : distNnrealDef)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : AuxNs3481 A n} (hl : l ≤ K.j₀)
    (I : CardStruct3 K N g l s) :
    K.AuxNs1457 (K.Q ^ 43) s.y ∧ aux_sym_2804 s.y.aux_sym_2728 ≤ √2 ^ l * g + 2 ^ l * (2 * K.aux_sym_5656 60) := by
  have h₄ := aux_sym_1341 hK hl
  have h_step_9818 := hK.aux_le_lem_7539 (i := 42) (j := 43) (by norm_num)
  have h_step_45870 := hK.aux_le_lem_7539 (i := 42) (j := 59) (by norm_num)
  have h_step_13184 := hK.aux_le_lem_7539 (i := 57) (j := 60) (by norm_num)
  have h_step_45713 := I.aux_sym_4293
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have aux_sym_9871 := ((hB K hK).1 s.Z s.z 10 I.aux_sym_662 I.size hcard (by norm_num)).1
  have h_step_14260 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c aux_sym_9871 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have aux_sym_3326 := hK.aux_le_lem_8983 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left aux_sym_3326 h2
  have h_step_1806 := I.err
  rw [I.gram] at h_step_14260
  linarith [(abs_sub_le_iff.1 h_step_14260).1]

end AuxNs6246

open AuxNs6246 in
theorem aux_lem_10707 : AuxNs6822 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_step_36678 hsize hcard hrep
  let s₀ : AuxNs3481 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.aux_sym_5656 60, 1⟩
  have h₀ : CardStruct3 K (K.Q ^ 15 * 2 ^ K.r) (aux_sym_1573 K.S a 0) 0 s₀ :=
    ⟨h_step_36678, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (aux_sym_8607 K s₀ l).y, fun l => (aux_sym_357 K (aux_sym_8607 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact aux_le_lem_4329 hK hM hB hR le_rfl hl (aux_le_lem_3196 hK hD h₀ l hl)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
