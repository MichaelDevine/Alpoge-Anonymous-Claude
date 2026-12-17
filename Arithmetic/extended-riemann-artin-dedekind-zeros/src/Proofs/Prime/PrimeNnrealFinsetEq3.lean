module
public import Proofs.Polynomial.PolyMatrixDetLe12
public import Proofs.Submodule.SubmoduleFinsetISupMem
public import Proofs.Prime.PrimeFinsetEq2
public import Proofs.General.AuxLemmas1432
public import Proofs.Measure.MeasurePolyMatrixDefs8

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
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have aux_sym_2075 : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, aux_eq_lem_6910 K p, aux_sym_2075, aux_eq_lem_9926 K p _ hn]
  simp only [auxDef_8940]
  ring_nf

variable (T : aux_sym_6093 M) (G : AuxStruct56 M) {aux_sym_9554 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem le_of_finset_lem_140 (h₁ : ∀ i, G.aux_sym_117 i ≤ aux_sym_9554 i) (h₂ : ∀ i, aux_sym_9554 i ≤ G.aux_sym_117 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (aux_sym_1561 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.aux_decl_218 (H + 1))
    (h_step_15150 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ aux_sym_9554 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ aux_sym_9380 G aux_sym_9554 N := by
  rw [AuxStruct26.Sub.aux_iff_lem_1027]
  intro x hx
  rw [aux_iff_lem_1499] at hx ⊢
  obtain ⟨f, hf, hs⟩ := sum_iff_lem_23.1 hx
  rw [aux_lem_28943] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := sum_mem_of_finset_lem_27 G h₁ h₂ (f := f) (c := auxDef_8940 K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (aux_lem_11169 ((T.x₀.anti ?_).trans (aux_sym_1561 H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (aux_eq_lem_8807 p hn h h'))
      refine .inr (.inl (aux_lem_11169 ((T.x'.anti ?_).trans (h_step_15150 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.aux_sym_262 _).1 _)]
  exact add_mem (aux_lem_11169 le_sup_left (hf.2 _)) (aux_lem_11169 le_sup_right key)
end Integer

theorem aux_le_lem_7417 (f : M.toAuxStruct26.subalgebraDef_25) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.linearMapDef_4 f ≤ P' ⊔ B) :
    AuxStruct315.rel (P.linearMapDef_4 f : M.Sub Unit) P' ≤ aux_sym_6360 P - aux_sym_6360 Y + aux_sym_6360 B := by
  have h_step_28053 : Y.linearMapDef_4 f ≤ P.linearMapDef_4 f := (AuxStruct26.Sub.aux_lem_23800 f).monotone_l hY
  have h₁ : AuxStruct315.rel (P.linearMapDef_4 f : M.Sub Unit) (Y.linearMapDef_4 f) = aux_sym_6360 (P.linearMapDef_4 f) - aux_sym_6360 (Y.linearMapDef_4 f) := by
    rw [AuxStruct315.rel, inf_eq_right.2 h_step_28053]; rfl
  have h₂ : AuxStruct315.rel (Y.linearMapDef_4 f : M.Sub Unit) P' ≤ aux_sym_6360 B := by
    refine (AuxStruct315.aux_le_lem_5168 h P').trans ?_
    rw [AuxStruct315.aux_eq_lem_12754, sup_right_comm, sup_idem, aux_eq_lem_4150, aux_eq_lem_4150]
    linarith [aux_le_lem_6733 P' B]
  linarith [AuxStruct315.aux_le_lem_7259 (P.linearMapDef_4 f : M.Sub Unit) (Y.linearMapDef_4 f) P', aux_le_lem_4961 f hY]

theorem aux_lem_14072 (R : ℕ) (z : M.F) (m : ℤ) :
    (aux_decl_664 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  norm_cast

theorem aux_le_lem_741 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (aux_decl_664 R z).step m ≤ z.step m := by
  rw [aux_lem_14072]
  split_ifs <;> simp_all; omega

theorem aux_le_lem_1828 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (aux_decl_664 R z).step m := by
  rw [aux_lem_14072]
  split_ifs <;> simp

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
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [aux_lem_14072, aux_lem_14072]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [aux_sym_6440.aux_sym_10291 hΛ, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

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
  set T := S.aux_sym_5829 hΛ R
  have h_step_46987 : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast h_step_44149) h_step_46987.le
  have h_step_10994 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h_step_25255) h_step_46987
  have h_step_9055 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h_step_25255
  have h₁ : ∀ i, S.G.aux_sym_117 i ≤ S.aux_sym_9554 θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.aux_sym_9554 θ i ≤ S.G.aux_sym_117 (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have aux_sym_1561 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.aux_decl_218 (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (aux_le_lem_741 (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [aux_sym_6440.aux_sym_10291 hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have h_step_15150 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.aux_sym_9554 θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (aux_le_lem_741 (R := R) ((Λ • S.L').aux_sym_366 1) (by linarith)).trans_eq ?_
    rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hΛ, AuxNs2746.aux_sym_9554]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have h_step_53365 : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have h_step_33499 : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.aux_lem_20820 aux_sym_6589 (s₀ := s₀) h_step_44149 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [aux_sym_6093.aux_sym_139, hl] at hc
  have h_step_617 : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((aux_sym_6440.aux_sym_10291 hΛ S.L₁ _).symm.le.trans (aux_le_lem_1828 _ (by omega)))
    rw [div_le_iff₀ h_step_46987]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have h_step_40482 : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (aux_le_lem_741 (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [aux_sym_6440.aux_sym_10291 hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ h_step_46987, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := le_of_finset_lem_140 p T S.G h₁ h₂ hn hR aux_sym_1561 h_step_15150 (d := u + 1) (by omega) (F - a)
  have key := aux_le_lem_7417 _ (aux_le_lem_6411 _ _) (hY.trans (sup_le_sup_right h_step_40482 _))
  have mono := AuxStruct315.aux_le_lem_5168 ((AuxStruct26.Sub.aux_lem_23800 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n))).monotone_l h_step_617)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end AuxNs2746
end aux_sym_4249.aux_sym_1256.AuxNs1007
