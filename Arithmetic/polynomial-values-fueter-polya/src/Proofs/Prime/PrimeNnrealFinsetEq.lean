module

public import Proofs.Polynomial.PolyMatrixDetLe2
public import Proofs.Submodule.SubmoduleLinearMapFinsetMem
public import Proofs.Prime.PrimeFinsetEq
public import Proofs.General.AuxLemmas363
public import Proofs.Measure.MeasurePolyMatrixDefs3

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem aux_eq_lem_8807 {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = auxDef_8940 K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have aux_sym_2075 : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [auxDef_8940, ← aux_eq_lem_9926 K p _ hn k, ← aux_sym_2075, ← aux_eq_lem_6910, Ring.choose_natCast, Int.cast_natCast]

variable (T : aux_sym_6093 M) (G : AuxStruct56 M) {aux_sym_9554 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem le_of_finset_lem_140 (h₁ : ∀ i, G.aux_sym_117 i ≤ aux_sym_9554 i) (h₂ : ∀ i, aux_sym_9554 i ≤ G.aux_sym_117 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (aux_sym_1561 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.aux_decl_218 (H + 1))
    (h_step_15150 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ aux_sym_9554 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ aux_sym_9380 G aux_sym_9554 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := sum_iff_lem_23.1 (aux_iff_lem_1499.1 hy)
  obtain ⟨hf, aux_sym_8282⟩ := aux_lem_28943.1 hf
  have aux_sym_8494 : (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ aux_sym_241 (aux_sym_9380 G aux_sym_9554 N) := by
    refine sum_mem_of_finset_lem_27 G h₁ h₂ fun H hH i => ?_
    have h_step_10338 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (aux_lem_11169 ((T.x₀.anti (by exact_mod_cast hi)).trans (aux_sym_1561 H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (aux_lem_11169 ((T.x'.anti ?_).trans (h_step_15150 H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (aux_eq_lem_8807 p hn (by linarith) (by linarith)))
  have := add_mem (aux_lem_11169 (le_sup_left (b := aux_sym_9380 G aux_sym_9554 N)) (aux_sym_8282 (p ^ q * n))) (aux_lem_11169 le_sup_right aux_sym_8494)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem aux_le_lem_7417 (f : M.toAuxStruct26.subalgebraDef_25) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.linearMapDef_4 f ≤ P' ⊔ B) :
    AuxStruct315.rel (P.linearMapDef_4 f : M.Sub Unit) P' ≤ aux_sym_6360 P - aux_sym_6360 Y + aux_sym_6360 B := by
  refine (AuxStruct315.aux_le_lem_7259 (L := M.Sub Unit) _ (Y.linearMapDef_4 f) _).trans (add_le_add ?_ ?_)
  · rw [AuxStruct315.rel, inf_eq_right.2 (AuxStruct26.Sub.aux_le_lem_3456 f hY)]
    exact aux_le_lem_4961 f hY
  · refine (AuxStruct315.aux_le_lem_5168 h _).trans ?_
    rw [AuxStruct315.aux_eq_lem_12754, sup_right_comm, sup_idem, aux_eq_lem_4150, aux_eq_lem_4150]
    linarith [aux_le_lem_6733 P' B]

theorem aux_lem_14072 (R : ℕ) (z : M.F) (m : ℤ) :
    (aux_decl_664 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem aux_le_lem_741 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (aux_decl_664 R z).step m ≤ z.step m := by
  rw [aux_lem_14072, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem aux_le_lem_1828 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (aux_decl_664 R z).step m := by
  rw [aux_lem_14072, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure AuxNs2746 (M : aux_sym_3844.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : AuxStruct56 M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.aux_decl_218 i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.aux_sym_117 i = L'.step (-(i * h))

namespace AuxNs2746
variable (S : AuxNs2746 M)

theorem aux_lem_20624 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((aux_decl_664 R (Λ • S.L₀)).step m) ((aux_decl_664 R ((Λ • S.L').aux_sym_366 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, aux_lem_14072, aux_lem_14072]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), aux_sym_6440.aux_sym_3903,
      aux_sym_6440.aux_sym_10291 hΛ, aux_sym_6440.aux_sym_10291 hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def aux_sym_5829 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : aux_sym_6093 M :=
  ⟨aux_decl_664 R (Λ • S.L₀), aux_decl_664 R ((Λ • S.L').aux_sym_366 1), aux_decl_664 R (Λ • S.L₁), R, aux_lem_6400 _ _,
    aux_lem_6400 _ _, aux_lem_6400 _ _, S.aux_lem_20624 hΛ R⟩

def aux_sym_9554 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem aux_sym_7796 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h_step_44149 : 0 < W) (h_step_25255 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (aux_sym_6589 : v ≠ 0) :
    AuxStruct315.rel ((S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (aux_sym_2804 (S.aux_sym_5829 hΛ R).x₁ ^ 2 - aux_sym_2804 ((S.aux_sym_5829 hΛ R).aux_decl_135.aux_sym_228.aux_sym_347 v) ^ 2) / 2 / W ^ 2 + aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 θ) N) := by
  have h_step_15844 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have h_step_37354 : 0 ≤ θ := (mul_nonneg_iff_of_pos_left h_step_15844).1 (hW ▸ W.cast_nonneg)
  have h_step_51672 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h_step_25255) h_step_15844
  have h_step_32221 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast h_step_44149.trans_le h_step_25255
  have h_step_9055 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h_step_25255
  obtain ⟨hβ₁, h_step_44594⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.aux_sym_5829 hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.aux_lem_20820 aux_sym_6589 (s₀ := s₀) h_step_44149 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := le_of_finset_lem_140 p T S.G (aux_sym_9554 := S.aux_sym_9554 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (aux_le_lem_1828 (Λ • S.L₁) (by omega))
      rw [aux_sym_6440.aux_sym_10291 hΛ]
      refine S.L₁.anti ((div_le_iff₀' h_step_15844).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (aux_le_lem_741 (Λ • S.L₁) (by omega)).trans ?_
      rw [aux_sym_6440.aux_sym_10291 hΛ]
      refine S.L₁.anti ((le_div_iff₀' h_step_15844).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (AuxStruct315.aux_le_lem_5168 (AuxStruct26.Sub.aux_le_lem_3456 _ low) _).trans ((AuxStruct315.aux_le_lem_9646 _ high).trans
      ((aux_le_lem_7417 _ (aux_le_lem_6411 _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (aux_le_lem_741 (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [aux_sym_6440.aux_sym_10291 hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (aux_le_lem_741 _ (by nlinarith)).trans (le_of_eq ?_)
    rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hΛ, aux_sym_9554, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end AuxNs2746
end aux_sym_4249.aux_sym_1256.AuxNs1007
