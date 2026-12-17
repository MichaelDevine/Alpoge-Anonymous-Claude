module

public import Proofs.Topology.FrequentlyFilterFinset2
public import Proofs.Topology.FilterFinsetCard9

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs71

variable {X Y R A B A' B' : Type}

def aux_sym_243 [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def aux_decl_276 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ h_step_53578, ∑ i₂₃, ∑ h_step_4570, ∑ h_step_28136, (T 0 (x 0) h_step_53578 h_step_4570 : ℤ) * (T 1 (x 1) h_step_53578 h_step_28136 : ℤ) *
    (T 2 (x 2) i₂₃ h_step_28136 : ℤ) * (T 3 (x 3) i₂₃ h_step_4570 : ℤ)

theorem aux_sym_2154 {N : ℕ} (t : AuxNs5240 N) (x : Fin 4 → Fin (2 ^ N)) :
    t.aux_sym_42 x = aux_decl_276 t.table x / 2 ^ t.h := by
  simp [AuxNs5240.aux_sym_42, aux_decl_276]

theorem card_le_lem_357 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |aux_decl_276 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold aux_decl_276
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem sum_lem_165 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem aux_eq_lem_8658 [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    aux_decl_276 (fun v x i => Function.extend e (T v x i) 0) = aux_decl_276 T := by
  funext x
  simp only [aux_decl_276]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_lem_165 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_lem_165 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem aux_eq_lem_6632 [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    aux_decl_276 (fun v x => Function.extend e (T v x) 0) = aux_decl_276 T := by
  funext x
  simp only [aux_decl_276]
  rw [sum_lem_165 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_lem_165 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def AuxNs5473 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = aux_decl_276 T

theorem of_card_lem_57 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    AuxNs5473 N (aux_decl_276 T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((aux_eq_lem_6632 _ eA.injective).trans
    (aux_eq_lem_8658 T eB.injective)).symm⟩

theorem AuxNs5473.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : AuxNs5473 N f) (hN : N ≤ N') :
    AuxNs5473 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact of_card_lem_57 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem AuxNs5473.aux_sym_60 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : AuxNs5473 N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : AuxNs5473 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [aux_decl_276, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def AuxNs700 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, AuxNs5473 N (f i)) ∧
    ∀ x, |θ * aux_sym_243 x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem AuxNs700.aux_le_lem_9607 (h : AuxNs700 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ AuxNs5306 n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, aux_sym_5952, hf, aux_sym_5944⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → AuxNs5240 n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, aux_sym_5952, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := aux_sym_5944 x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [aux_sym_2154, t, hT, aux_sym_243, auxDef_10754] using this

private theorem sum_prod_eq_lem_12 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = aux_sym_243 x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [aux_sym_243, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem AuxNs700.aux_sym_287 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : AuxNs700 X N J θ acc) (e : Y ≃ X × R) :
    AuxNs700 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, aux_sym_5952, hf, aux_sym_5944⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => aux_sym_243 (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).aux_sym_60 (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (aux_sym_243 y : ℝ) = aux_sym_243 (p2 y) * aux_sym_243 (p1 y) := by
    simp only [aux_sym_243, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = aux_sym_243 (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← sum_prod_eq_lem_12 (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(aux_sym_243 (p2 y) : ℝ)| ≤ 1 := by unfold aux_sym_243; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (aux_sym_5944 (p1 y)))

end aux_sym_4249.AuxNs389.AuxNs71
