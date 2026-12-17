import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.Measure.MeasurableMeasureNnreal

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs6246

structure AuxNs3481 (A : AuxStruct6) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  fld_298 : Fintype V
  fld_386 : DecidableEq V
  aux_sym_618 : Fintype R
  fld_2466 : DecidableEq R
  Z : V → auxDef_263
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.AuxStruct4
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset aux_sym_247

attribute [local instance] AuxNs3481.fld_298 AuxNs3481.fld_386 AuxNs3481.aux_sym_618 AuxNs3481.fld_2466

variable {A : AuxStruct6} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def auxDef_892 (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247) (s : AuxNs3481 A n 𝒮)
    (p : aux_sym_4202 × (s.V → auxDef_263) × Finset aux_sym_247) : Prop :=
  AuxNs5301 I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set aux_sym_247)) ∧
    (∀ P, AuxNs6901 P fun α => auxDef_4083 s.w α ∘ Sum.inr) ∧
    AuxNs6477 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.aux_sym_8586 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (auxDef_4083 s.w) (aux_sym_3343 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    aux_sym_1573 K.S (aux_sym_3343 s.a s.a) 0 = √2 * aux_sym_1573 K.S s.a 0

open Classical in
def aux_sym_357 (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247) (s : AuxNs3481 A n 𝒮) :
    aux_sym_4202 × (s.V → auxDef_263) × Finset aux_sym_247 :=
  if h : ∃ p, auxDef_892 K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem aux_lem_26416 {K : aux_sym_190 A n} {Z₀ : 𝒮 → auxDef_263} {z₀ : 𝒮 → ℝ} {I₀ : Finset aux_sym_247}
    {s : AuxNs3481 A n 𝒮} (h : ∃ p, auxDef_892 K Z₀ z₀ I₀ s p) :
    auxDef_892 K Z₀ z₀ I₀ s (aux_sym_357 K Z₀ z₀ I₀ s) := by
  unfold aux_sym_357
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem aux_lem_26345 (I₀ : Finset aux_sym_247) : AuxNs5301 I₀ 1 := by
  unfold AuxNs5301
  exact aux_sym_1256.aux_iff_lem_827.mpr (one_mem _)

theorem of_finset_lem_121 (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247)
    (s : AuxNs3481 A n 𝒮) : AuxNs5301 I₀ (aux_sym_357 K Z₀ z₀ I₀ s).1 := by
  unfold aux_sym_357
  split
  · next h => exact h.choose_spec.1
  · exact aux_lem_26345 I₀

def next (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247) (s : AuxNs3481 A n 𝒮) :
    AuxNs3481 A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fld_298 := inferInstance
  fld_386 := inferInstance
  aux_sym_618 := inferInstance
  fld_2466 := inferInstance
  Z := Sum.elim s.Z (aux_sym_357 K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := auxDef_4083 s.w
  a := aux_sym_3343 s.a s.a
  y := s.y ⊞₂ (aux_sym_357 K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (aux_sym_357 K Z₀ z₀ I₀ s).2.2

def aux_sym_8607 (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247) (s₀ : AuxNs3481 A n 𝒮) :
    ℕ → AuxNs3481 A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (aux_sym_8607 K Z₀ z₀ I₀ s₀ l)

structure CardStruct3 (K : aux_sym_190 A n) (Z₀ : 𝒮 → auxDef_263) (z₀ : 𝒮 → ℝ) (I₀ : Finset aux_sym_247) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : AuxNs3481 A n 𝒮) : Prop where
  aux_sym_662 : AuxNs6477 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.aux_sym_10236 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  aux_sym_9193 : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set aux_sym_247)
  frame : ∀ P, AuxNs6901 P fun α => s.w α ∘ Sum.inr
  rep : K.aux_sym_8586 (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.aux_sym_5656 60 + 1)
  aux_sym_4293 : s.c + 1 = 2 ^ (l + 1)
  gram : aux_sym_1573 K.S s.a 0 = √2 ^ l * g

theorem aux_sym_1341 {K : aux_sym_190 A n} (hK : K.AuxNs2514) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem aux_lem_30885 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {Z₀ : 𝒮 → auxDef_263} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset aux_sym_247} (h_step_50784 : ∀ s, DependsOn (Z₀ s) (I₀ : Set aux_sym_247)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : AuxNs3481 A n 𝒮} (hl : l < K.j₀) (I : CardStruct3 K Z₀ z₀ I₀ N g l s) :
    CardStruct3 K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := aux_sym_1341 hK hl
    have h₂ := hK.aux_le_lem_7539 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.aux_sym_4293]
  obtain ⟨g', Z', I', hk, hdisj, h_step_32633, hframe, h_step_36678, hrep, h_step_8739⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.aux_sym_662 I.aux_sym_9193 h_step_50784 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    aux_lem_26416 ⟨(g', Z', I'), hk, hdisj, h_step_32633, hframe, h_step_36678, hrep, h_step_8739⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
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
    rw [g₁, I.gram, pow_succ]
    ring

theorem aux_le_lem_3196 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {Z₀ : 𝒮 → auxDef_263} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset aux_sym_247} (h_step_50784 : ∀ s, DependsOn (Z₀ s) (I₀ : Set aux_sym_247)) {N : ℕ} {g : ℝ}
    {s₀ : AuxNs3481 A n 𝒮} (h₀ : CardStruct3 K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, CardStruct3 K Z₀ z₀ I₀ N g l (aux_sym_8607 K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => aux_lem_30885 hK hD h_step_50784 hl (aux_le_lem_3196 hK hD h_step_50784 h₀ l (Nat.le_of_succ_le hl))

theorem aux_le_lem_4329 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hM : AuxNs2823) (hB : AuxNs2765) (hR : distNnrealDef)
    {Z₀ : 𝒮 → auxDef_263} {z₀ : 𝒮 → ℝ} {I₀ : Finset aux_sym_247} (hz₀ : ∀ s, K.aux_sym_10236 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : AuxNs3481 A n 𝒮} (hl : l ≤ K.j₀) (I : CardStruct3 K Z₀ z₀ I₀ N g l s) :
    K.AuxNs1457 (K.Q ^ 43) s.y ∧ aux_sym_2804 s.y.aux_sym_2728 ≤ √2 ^ l * g + 2 ^ l * (2 * K.aux_sym_5656 60) := by
  have h₄ := aux_sym_1341 hK hl
  have h_step_9818 := hK.aux_le_lem_7539 (i := 42) (j := 43) (by norm_num)
  have h_step_45870 := hK.aux_le_lem_7539 (i := 42) (j := 59) (by norm_num)
  have h_step_13184 := hK.aux_le_lem_7539 (i := 57) (j := 60) (by norm_num)
  have h_step_45713 := I.aux_sym_4293
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h_step_7101 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have aux_sym_3753 : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.aux_sym_10236 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have aux_sym_9871 := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.aux_sym_662 hsize hcard
    (by norm_num)).1
  have h_step_14260 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c aux_sym_9871 I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have aux_sym_3326 := hK.aux_le_lem_8983 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left aux_sym_3326 h2
  have h_step_1806 := I.err
  rw [I.gram] at h_step_14260
  linarith [(abs_sub_le_iff.1 h_step_14260).1]

section Split
variable {K : aux_sym_190 A n} {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ]

def split (K : aux_sym_190 A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem card_le_lem_304 (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem aux_ne_lem_175 (P : A.aux_sym_7730) :
    AuxNs6901 P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.aux_sym_6674 σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.aux_sym_6674 σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [aux_sym_190.aux_sym_6674, aux_sym_190.row]
    split_ifs <;> simp_all [K.fld_1778]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem aux_lem_16616 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → auxDef_263) :
    aux_sym_10349 (auxDef_1178 1 Z) (aux_sym_387 (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, auxDef_1178 1 Z x ω ≠ aux_sym_387 (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [auxDef_1178, aux_sym_387, aux_sym_1256.aux_iff_lem_827.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [aux_sym_10349, Nat.cast_zero, zero_mul]
  exact (aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 h).le

theorem aux_lem_3033 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    aux_sym_7624 (fun v => v ∘ e.symm) (K.aux_sym_6674 σ) (fun α => K.aux_sym_6674 σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [aux_sym_198]
  rw [← Equiv.sum_comp e]
  simp

end Split

end AuxNs6246

open AuxNs6246 in
theorem aux_lem_10707 : AuxNs6822 := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y h_step_36678 hcard hdisj h_step_39058 h_step_32633 hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → auxDef_263 := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.aux_decl_311 z s.1
  let s₀ : AuxNs3481 A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.aux_decl_311 z x.1, fun α => K.aux_sym_6674 σ α ∘ e, a, y, K.aux_sym_5656 60, 1, I⟩
  have h_step_49927 : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have h_step_35465 : Sum.elim z₀ s₀.z = K.aux_decl_311 z ∘ e := by
    funext x
    cases x <;> rfl
  have h_step_7816 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have h_step_50784 : ∀ s, DependsOn (Z₀ s) (I₀ : Set aux_sym_247) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact h_step_39058 α c hc
  have h_step_8158 : AuxNs6477 (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [h_step_49927, h_step_35465]
    exact aux_sym_5167.E.aux_sym_384.aux_sym_488 Z (K.aux_decl_311 z) 0 h_step_36678 e.toEmbedding
  have h_step_2294 : K.aux_sym_8586 (Sum.elim Z₀ s₀.Z) s₀.w a y (K.aux_sym_5656 60) 100 1 := by
    rw [h_step_49927]
    have h := (hRK K hK Z (K.aux_sym_6674 σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.aux_sym_6674 σ α ∘ e) 1 a y (K.aux_sym_5656 60) 100 0 1 h_step_36678.1 (aux_lem_16616 e Z) (aux_lem_3033 e)
      (by simpa using hrep)
    simpa using h
  have h₀ : CardStruct3 K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (aux_sym_1573 K.S a 0) 0 s₀ :=
    { aux_sym_662 := h_step_8158
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (card_le_lem_304 (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans h_step_7816
      aux_sym_9193 := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact h_step_32633 α
      frame := aux_ne_lem_175
      rep := h_step_2294
      err := by simp [s₀]
      aux_sym_4293 := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (aux_sym_8607 K Z₀ z₀ I₀ s₀ l).y, fun l => (aux_sym_357 K Z₀ z₀ I₀ (aux_sym_8607 K Z₀ z₀ I₀ s₀ l)).1,
    fun l => of_finset_lem_121 K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact aux_le_lem_4329 hK hM hB hR (fun _ => le_max_left _ _)
    ((card_le_lem_304 (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans h_step_7816) le_rfl hl
    (aux_le_lem_3196 hK hD h_step_50784 h₀ l hl)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
