module

public import Proofs.Measure.MeasureDetPrimeNe2
public import Proofs.Measure.MeasureZmodPrimeLe52
import Proofs.ZMod.ZmodPrimeNnrealLe11

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem sum_mem_of_nnreal_lem_2 (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 η x ≤ l) :
    ZmodDistNnrealStruct (aux_sym_2084 𝒥) (∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η)
      (∑ x ∈ Λ, aux_sym_1256.lo η x * aux_sym_1256.aux_sym_197 η) l :=
  AuxNs4032.aux_sym_9699 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem prime_finset_le_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (aux_sym_8036 : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ),
      𝒥.zmodDistNnrealDef_4 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 η x ≤ l) →
      2 * k + 8 ≤ p →
      aux_sym_2011 (aux_sym_2084 𝒥) (∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) α γ a k
        (η * (n * ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open AuxNs4032 in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := nnreal_finset_le_lem_8 aux_sym_8036 ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη aux_sym_600 hl hk E N β χ s hE hN hβ h_step_9443
  have h_step_21305 : ∀ x m, aux_sym_5807 (fun j => aux_sym_10485 η Λ a (α, x, j)) (m + 1) ≤
      aux_sym_5807 (fun j => aux_sym_10485 η Λ a (γ, x, j)) m := fun x m => by
    simp only [eq_of_nnreal_lem_215]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (aux_sym_10485 η Λ a) =
      𝒥.comb (aux_sym_215 E α γ (zmodDef_112 (N v))) (aux_sym_10485 η Λ a) := by
    obtain ⟨χ', h'⟩ := zmod_eq_lem_255 (N v)
    simpa using eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 isUnit_one h' h_step_21305
  obtain ⟨χ', h'⟩ := aux_lem_477 h_step_9443
  set T := Finset.univ.map ⟨fun v => zmodDef_112 (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have aux_sym_7659 := aux_lem_29263 𝒥 hE aux_sym_8036 hK hη aux_sym_600 hl
    (fun x m => by simp only [aux_sym_10411, eq_of_nnreal_lem_215, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at aux_sym_7659
  have := aux_le_lem_2929 (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (card_le_lem_135 hη aux_sym_600 hl) ((sum_le_of_zmod_finset_lem_12 T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      card_sum_le_of_nnreal_lem_2 𝒥 (aux_lem_14401 hE aux_sym_8036 t) hη aux_sym_600 hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have aux_sym_7077 : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right aux_sym_7077 (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (aux_sym_1256.lo η x)) (aux_le_lem_9053 hη aux_sym_600)))
  simp only [aux_lem_6156, key]
  refine le_of_le_of_eq ?_ (congrArg₂ aux_sym_10020.aux_sym_6129 (finset_eq_of_zmod_lem_5 hN
    (fun t => 𝒥.comb (aux_sym_215 E α γ t) (aux_sym_10485 η Λ a)) s) (eq_of_zmod_lem_375 hE aux_sym_8036 𝒥 hβ h' h_step_21305)).symm
  rw [eq_of_nnreal_lem_128 𝒥 hE, hm]
  linarith
end aux_sym_4249.AuxNs1028
