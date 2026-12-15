module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs44Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs

variable {X Y R A B A' B' : Type}

def tensorLiouvilleDef_8 [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def sumDef_16 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ h_ne_hyp_432, ∑ i₂₃, ∑ h_step_hyp_5196, ∑ h_step_hyp_31908, (T 0 (x 0) h_ne_hyp_432 h_step_hyp_5196 : ℤ) * (T 1 (x 1) h_ne_hyp_432 h_step_hyp_31908 : ℤ) *
    (T 2 (x 2) i₂₃ h_step_hyp_31908 : ℤ) * (T 3 (x 3) i₂₃ h_step_hyp_5196 : ℤ)

theorem tensor_liouville_eq_lem_180 {N : ℕ} (t : TensorLiouvilleNs158 N) (x : Fin 4 → Fin (2 ^ N)) :
    t.value_2 x = sumDef_16 t.table x / 2 ^ t.h := by
  simp [TensorLiouvilleNs158.value_2, sumDef_16]

theorem card_abs_le_lem_112 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |sumDef_16 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold sumDef_16
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem sum_eq_of_inj_lem_18 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem tensor_liouville_eq_of_inj_lem_2 [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    sumDef_16 (fun v x i => Function.extend e (T v x i) 0) = sumDef_16 T := by
  funext x
  simp only [sumDef_16]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem tensor_liouville_eq_of_inj_lem [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    sumDef_16 (fun v x => Function.extend e (T v x) 0) = sumDef_16 T := by
  funext x
  simp only [sumDef_16]
  rw [sum_eq_of_inj_lem_18 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def TensorLiouvilleNs170 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = sumDef_16 T

theorem tensor_liouville_prop_of_card_lem_2 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    TensorLiouvilleNs170 N (sumDef_16 T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((tensor_liouville_eq_of_inj_lem _ eA.injective).trans
    (tensor_liouville_eq_of_inj_lem_2 T eB.injective)).symm⟩

theorem TensorLiouvilleNs170.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : TensorLiouvilleNs170 N f) (hN : N ≤ N') :
    TensorLiouvilleNs170 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact tensor_liouville_prop_of_card_lem_2 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem TensorLiouvilleNs170.core_arithmetic_prop_lem_12 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : TensorLiouvilleNs170 N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : TensorLiouvilleNs170 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [sumDef_16, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def TensorLiouvilleNs28 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, TensorLiouvilleNs170 N (f i)) ∧
    ∀ x, |θ * tensorLiouvilleDef_8 x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem TensorLiouvilleNs28.tensor_liouville_le_lem_252 (h : TensorLiouvilleNs28 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ TensorLiouvilleNs160 n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, matrix_eq_zero_lem_168, hf, IsConvexMeasureExistsPred82⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → TensorLiouvilleNs158 n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, matrix_eq_zero_lem_168, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := IsConvexMeasureExistsPred82 x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [tensor_liouville_eq_lem_180, t, hT, tensorLiouvilleDef_8, tensorLiouvilleDef_154] using this

private theorem prod_eq_of_sum_lem_14 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = tensorLiouvilleDef_8 x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [tensorLiouvilleDef_8, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem TensorLiouvilleNs28.IsWittSubspaceLtPred2 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : TensorLiouvilleNs28 X N J θ acc) (e : Y ≃ X × R) :
    TensorLiouvilleNs28 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, matrix_eq_zero_lem_168, hf, IsConvexMeasureExistsPred82⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => tensorLiouvilleDef_8 (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).core_arithmetic_prop_lem_12 (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (tensorLiouvilleDef_8 y : ℝ) = tensorLiouvilleDef_8 (p2 y) * tensorLiouvilleDef_8 (p1 y) := by
    simp only [tensorLiouvilleDef_8, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = tensorLiouvilleDef_8 (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← prod_eq_of_sum_lem_14 (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(tensorLiouvilleDef_8 (p2 y) : ℝ)| ≤ 1 := by unfold tensorLiouvilleDef_8; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (IsConvexMeasureExistsPred82 (p1 y)))

end PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs
