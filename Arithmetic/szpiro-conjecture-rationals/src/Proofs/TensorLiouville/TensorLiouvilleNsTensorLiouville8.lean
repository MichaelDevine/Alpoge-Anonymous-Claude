module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs44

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

theorem card_abs_le_lem_112 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) :
    |sumDef_16 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have one : ∀ a b c d : SignType, |(a : ℤ) * b * c * d| ≤ 1 := by decide
  have step : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) (c : ℤ), (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ Fintype.card ι * c :=
    fun f c h => (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ c fun i _ => h i)
  refine (step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => one ..).trans_eq ?_
  push_cast
  ring

private theorem sum_eq_of_inj_lem_18 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e) (f : A' → ℤ)
    (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ _ h fun _ => rfl).symm

private theorem tensor_liouville_eq_of_inj_lem_2 [Fintype A] [Fintype B] [Fintype B'] (T : Fin 4 → X → A → B → SignType)
    {e : B → B'} (he : Function.Injective e) :
    sumDef_16 (fun v x i => Function.extend e (T v x i) 0) = sumDef_16 T := by
  have h0 : ∀ (g : B → SignType) (k : B'), k ∉ Set.range e → Function.extend e g 0 k = 0 :=
    fun g k hk => Function.extend_apply' _ _ _ hk
  funext x
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun k hk => by simp [h0 _ k hk]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun k hk => by simp [h0 _ k hk]]
  simp only [he.extend_apply]

private theorem tensor_liouville_eq_of_inj_lem [Fintype A] [Fintype A'] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    {e : A → A'} (he : Function.Injective e) :
    sumDef_16 (fun v x => Function.extend e (T v x) 0) = sumDef_16 T := by
  have h0 : ∀ (g : A → B → SignType) (i : A'), i ∉ Set.range e → Function.extend e g 0 i = 0 :=
    fun g i hi => Function.extend_apply' _ _ _ hi
  funext x
  unfold sumDef_16
  rw [sum_eq_of_inj_lem_18 he _ fun i hi => by simp [h0 _ i hi]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_of_inj_lem_18 he _ fun i hi => by simp [h0 _ i hi]]
  simp only [he.extend_apply]

def TensorLiouvilleNs170 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = sumDef_16 T

theorem tensor_liouville_prop_of_card_lem_2 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ} (hN : p + q ≤ N)
    (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) : TensorLiouvilleNs170 N (sumDef_16 T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((tensor_liouville_eq_of_inj_lem _ e.injective).trans (tensor_liouville_eq_of_inj_lem_2 T e'.injective)).symm⟩

theorem TensorLiouvilleNs170.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : TensorLiouvilleNs170 N f) (hN : N ≤ N') : TensorLiouvilleNs170 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact tensor_liouville_prop_of_card_lem_2 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem TensorLiouvilleNs170.core_arithmetic_prop_lem_12 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : TensorLiouvilleNs170 N f) (a : Fin 4 → Y → SignType) (g : Y → X) :
    TensorLiouvilleNs170 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [sumDef_16, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def TensorLiouvilleNs28 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, TensorLiouvilleNs170 N (f i)) ∧
    ∀ x, |θ * tensorLiouvilleDef_8 x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem TensorLiouvilleNs28.tensor_liouville_le_lem_252 (h : TensorLiouvilleNs28 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ TensorLiouvilleNs160 n J' θ acc := by
  obtain ⟨ι, _, f, e, Z, matrix_eq_zero_lem_168, hf, h⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → TensorLiouvilleNs158 n := fun i => ⟨p i, hp i, e i, T i⟩
  refine ⟨_, matrix_eq_zero_lem_168, fun j => t ((Fintype.equivFin ι).symm j), Z, fun x => ?_⟩
  rw [(Fintype.equivFin ι).symm.sum_comp fun i => (t i).value_2 x]
  simpa only [tensor_liouville_eq_lem_180, t, ← hT, tensorLiouvilleDef_154, tensorLiouvilleDef_8] using h x

private theorem prod_eq_of_sum_lem_14 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ)) = tensorLiouvilleDef_8 x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · by_cases h0 : x 0 = x 2 <;> by_cases h1 : x 1 = x 3 <;> simp [tensorLiouvilleDef_8, Fin.prod_univ_four, h0, h1, eq_comm]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp_all [Fin.prod_univ_four]

theorem TensorLiouvilleNs28.IsWittSubspaceLtPred2 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R] (h : TensorLiouvilleNs28 X N J θ acc)
    (e : Y ≃ X × R) : TensorLiouvilleNs28 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, d, Z, matrix_eq_zero_lem_168, hf, h⟩ := h
  refine ⟨ι × R × R, inferInstance, _, fun i => d i.1,
    fun y => tensorLiouvilleDef_8 (fun v => (e (y v)).2) * Z fun v => (e (y v)).1, ?_,
    fun i => (hf i.1).core_arithmetic_prop_lem_12 (fun v y => if (e y).2 = ![i.2.1, i.2.2, i.2.1, i.2.2] v then 1 else 0) fun y => (e y).1,
    fun y => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, ← sq]
    push_cast
    gcongr
  · have hc : tensorLiouvilleDef_8 y = tensorLiouvilleDef_8 (fun v => (e (y v)).2) * tensorLiouvilleDef_8 fun v => (e (y v)).1 := by
      simp only [tensorLiouvilleDef_8, ← e.injective.eq_iff (a := y _), Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (by tauto) rfl rfl
    have hs := prod_eq_of_sum_lem_14 fun v => (e (y v)).2
    have hle : |(tensorLiouvilleDef_8 (fun v => (e (y v)).2) : ℝ)| ≤ 1 := by
      unfold tensorLiouvilleDef_8
      split_ifs <;> simp
    have := mul_le_mul hle (h fun v => (e (y v)).1) (abs_nonneg _) zero_le_one
    rw [one_mul, ← abs_mul] at this
    convert this using 2
    rw [Fintype.sum_prod_type, hc, mul_sub, mul_sub, mul_sum]
    simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs]
    ring

end PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs
