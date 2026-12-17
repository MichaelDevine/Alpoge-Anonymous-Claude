module

public import Proofs.Euclidean.EuclideanFilterDist4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace AuxNs2925

def logCardSumDef_5 (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (τ : AuxNs4497 (2 * m * h) k)
    (μ : AuxNs2966 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : AuxStruct18 (aux_sym_6503 m)) (σ : ℝ), distDef F.d →
    (∀ α, F.val (aux_sym_2072 (L 0) (target α)) ≤ σ) →
    F.val (aux_sym_2072 (aux_sym_55 L τ) fun e => auxDef_7965 (aux_decl_670 e)) +
        h * k * q * Real.log (Fintype.card Q) * auxDef_6804 F.d ≤
      ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev AuxNs3697 (g k : ℕ) := {p : AuxNs4497 g k × (AuxNs2966 g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def aux_decl_288 {g k : ℕ} (p : AuxNs3697 g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_eq_lem_26 (g : ℕ) : Fintype.card (AuxNs2966 g) = g ^ 2 := by
  simp

theorem aux_le_lem_8085 {g k : ℕ} (p : AuxNs3697 g k) : aux_decl_288 p ≤ k * g ^ 2 := by
  refine (sum_le_card_nsmul _ _ k fun s _ => Nat.le_of_lt_succ (p.1.2 s).2).trans ?_
  rw [card_univ, card_eq_lem_26, smul_eq_mul, mul_comm]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def auxDef_2991 (q : ℕ) (B : (aux_sym_340 (2 * m * h) → Fin k → Q) → ℚ) :
    (aux_sym_6503 m → (aux_sym_340 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  aux_sym_6806 (push (fun e => auxDef_7965 (aux_decl_670 e)) B) (aux_decl_431 m (Fin (h * k * q) → Q))

noncomputable def auxDef_6261 (ε : ℝ) (q : ℕ) (p : AuxNs3697 (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - aux_decl_288 p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem aux_le_lem_3597 (hε : 0 ≤ ε) (p : AuxNs3697 (2 * m * h) k) : 0 ≤ auxDef_6261 ε q p := by
  have : (aux_decl_288 p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by exact_mod_cast aux_le_lem_8085 p
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

theorem log_card_le_lem_16 [Nonempty Q] (F : AuxStruct18 (aux_sym_6503 m)) (B : (aux_sym_340 (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (aux_sym_2072 (auxDef_2991 q B) id) ≤
      F.val (aux_sym_2072 B fun e => auxDef_7965 (aux_decl_670 e)) +
        h * k * q * Real.log (Fintype.card Q) * auxDef_6804 F.d := by
  refine (F.aux_sym_351 _ _ id).trans (le_of_eq ?_)
  rw [F.push', log_card_eq_lem_17, Function.id_comp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring

theorem log_sum_le_lem_77 {g : ℕ} (μ : AuxNs2966 g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ => ?_).trans (by simp)
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s))
    (by exact_mod_cast Nat.choose_le_two_pow k (μ s))

theorem log_card_le_lem_34 [Nonempty Q] (hb : logCardSumDef_5 ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ)
    (p : AuxNs3697 (2 * m * h) k) (F : AuxStruct18 (aux_sym_6503 m)) (σ : ℝ) (hF : distDef F.d)
    (hσ : ∀ α, F.val (aux_sym_2072 (L 0) (target α)) ≤ σ) :
    F.val (aux_sym_2072 (auxDef_2991 q (aux_sym_55 L p.1.1)) id) ≤
      aux_decl_288 p / (2 * m * h : ℕ) * σ + auxDef_6261 ε q p * Real.log (Fintype.card Q) := by
  have hb' := hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ
  have hd := log_card_le_lem_16 (q := q) F (aux_sym_55 L p.1.1)
  have hc := log_sum_le_lem_77 (k := k) (fun s => (p.1.2 s : ℕ)) fun s =>
    Nat.le_of_lt_succ (p.1.2 s).2
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [auxDef_6261, aux_decl_288, Nat.cast_sum]
  linear_combination hd + hb' + h4

theorem log_card_le_lem_41 [Nonempty Q] (hb : logCardSumDef_5 ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ)
    {D : (aux_sym_7379 → Q) → ℚ} (hD : ∀ (F : AuxStruct18 (aux_sym_6503 m)) y, F.val (aux_sym_2072 (L 0) y) ≤ F.val (aux_sym_2072 D y))
    (p : AuxNs3697 (2 * m * h) k)
    (F : AuxStruct18 (aux_sym_6503 m)) :
    F.val (aux_sym_2072 (auxDef_2991 q (aux_sym_55 L p.1.1)) id) ≤
      aux_decl_288 p / (2 * m * h : ℕ) * F.val (aux_sym_2072 (aux_decl_89 m D) id) +
      auxDef_6261 ε q p * F.val (aux_sym_2072 (aux_sym_156 (finsetDef_94 m) distDef_15 (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs0, aux_sym_4289, hsg⟩ := F.aux_lem_4866 (aux_lt_lem_1257 hm)
  have hU := Real.log_natCast_nonneg (Fintype.card Q)
  have key : ∀ s' > s, F.val (aux_sym_2072 (auxDef_2991 q (aux_sym_55 L p.1.1)) id) ≤ aux_decl_288 p / (2 * m * h : ℕ) *
      F.val (aux_sym_2072 (aux_decl_89 m D) id) + auxDef_6261 ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs0.trans_lt hs'
    have hi : 0 ≤ s'⁻¹ := inv_nonneg.2 h0.le
    have hoff := aux_lem_28774 F h0 fun e he =>
      (aux_sym_4289 e he).trans (mul_le_mul_of_nonneg_right hs'.le (aux_lt_lem_1257 hm e he).le)
    have := log_card_le_lem_34 hb hm hh hu L p (F.aux_sym_226 s'⁻¹ hi)
      (s'⁻¹ * F.val (aux_sym_2072 (aux_decl_89 m D) id)) hoff
      fun α => by
        rw [AuxStruct18.aux_eq_lem_1466]
        exact mul_le_mul_of_nonneg_left ((hD F _).trans (aux_le_lem_5089 F D α)) hi
    rw [AuxStruct18.aux_eq_lem_1466, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
      mul_inv_cancel_left₀ h0.ne'] at this
    linarith
  refine (ge_of_tendsto (x := 𝓝[>] s)
    ((Continuous.tendsto (f := fun s' : ℝ => _ + _ * s') (by fun_prop) s).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s' hs' => key s' hs')).trans ?_
  have := mul_le_mul_of_nonneg_left (hsg _ hU) (aux_le_lem_3597 (q := q) hε p)
  linarith

end AuxNs2925

end aux_sym_4249
