module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyExists
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace29
import Proofs.NumberField.NumberFieldFinrankIdealLe7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem eq_of_number_field_lem_4 {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [aux_eq_lem_12976]
  · rw [zpow_negSucc, aux_lem_7544, aux_eq_lem_12976]
    simp [Int.natAbs_negSucc]

private theorem log_le_lem_235 {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos aux_sym_7560, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem place_log_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, aux_sym_5187, h_step_9279⟩ := log_le_lem_235 hx
  have aux_sym_6589 : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(aux_sym_6589 v).symm ▸ he1, (aux_sym_6589 v).symm ▸ aux_sym_5187⟩⟩
  rw [eq_of_number_field_lem_4]
  refine le_trans ?_ h_step_9279
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast aux_sym_2843 (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem AuxNs1083.exp_le_lem_168 (V : AuxNs1083 hT s d Ω) (o : Ω) :
    V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170 ≤ Real.exp (2 * V.aux_sym_7170 * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).aux_le_lem_10575
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := log_le_of_finset_lem_5 _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have h_step_19628 : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.aux_sym_7170 : ℝ) ≤ Real.exp (V.aux_sym_7170 * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.aux_sym_7170 : (0 : ℝ) ≤ V.aux_sym_7170)]
  calc (V.aux_sym_7170 : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170
      ≤ Real.exp (V.aux_sym_7170 * (V.X o).size) * Real.exp (V.X o).size ^ V.aux_sym_7170 :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le h_step_19628 _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.aux_sym_7170 * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem log_le_of_exp_lem_9 {Q a : ℝ} (h_step_17208 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases h_step_17208.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem exp_le_lem_321 : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem AuxNs1083.exp_le_lem_104 (V : AuxNs1083 hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (AuxNs5542 V pivot A c δ o) := by
  obtain ⟨C₀, h_step_15698, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.aux_sym_10485 ≤ C₀ := ⟨max V.aux_sym_10485 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', h_step_51377, h_step_35907⟩ := s.exp_le_lem_39 (2 * V.aux_sym_7170)
  obtain ⟨c₁, h_step_18112, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.auxDef_1669 * s.β.d).factorial + (s.σ.auxDef_1669 * s.β.d : ℕ) * (2 * V.aux_sym_7170 + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax h_step_37040 => ?_⟩
  have aux_sym_5952 : 1 ≤ V.J o := V.aux_sym_95 o
  have h_step_19081 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).aux_le_lem_10575
  have aux_sym_6910 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.aux_sym_9855 o i)]
    have h1 := V.aux_sym_2587 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.aux_sym_10485 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, aux_sym_1386, h_step_46304, h_step_44543, h_step_8665, h_step_25250⟩ :=
    hT.fld_2774.1 4 (V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_step_37040
  have h_step_290 := h_step_25250 C₀ h_step_15698
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast aux_sym_1386
  norm_num at h_step_46304 h_step_44543 h_step_8665
  choose t aux_sym_9449 h_step_21677 htv using fun i => place_log_ne_zero_of_number_field_lem_2 (F := (V.X o).F) (V.aux_sym_9855 o i)
  have h_step_17208 : (0 : ℝ) ≤ V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170 := by positivity
  have h_step_6634 := log_le_of_exp_lem_9 h_step_17208 (by positivity) (V.exp_le_lem_168 o)
  obtain ⟨U, h_step_23455, h_step_6681, h_step_14706⟩ := (V.C o).log_le_of_norm_lem (V.admissible o) hT (V.reduced o)
  choose h_step_5662 h_step_53883 using h_step_14706
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.auxDef_1669 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.auxDef_1669 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_step_6681.trans ?_
    calc Real.log (s.σ.auxDef_1669 * s.β.d).factorial + (s.σ.auxDef_1669 * s.β.d : ℕ) *
          (Real.log (V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170) + d * (V.X o).size)
        ≤ Real.log (s.σ.auxDef_1669 * s.β.d).factorial * (V.X o).size + (s.σ.auxDef_1669 * s.β.d : ℕ) *
          ((2 * V.aux_sym_7170 + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_step_54560 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_step_23455)]
    exact hUc
  have h_step_54918 : ∀ v : InfinitePlace (V.X o).F, ∃ T : aux_sym_6423 s, (V.C o).PlaceStruct (V.f o) T
      (T.aux_sym_226 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_step_508 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).exists_of_place_norm_lem hT (V.reduced o) aux_sym_9449 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.aux_sym_9855 o _) ?_
    · rw [inv_pow, map_inv₀, h_step_508, inv_mul_le_iff₀ (pow_pos aux_sym_2439 _), mul_one]
      exact (aux_sym_6910 i).trans h_step_290
    · rw [map_mul, h_step_508, v.map_natCast]
      have hd := h_step_35907 _ _ h_step_17208 hs (V.exp_le_lem_168 o)
      have hp := V.aux_sym_9855 o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact exp_le_lem_321.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.aux_decl_978 (V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose of_complex_lem_734 h_step_23489 using h_step_54918
  refine ⟨{
      q := q
      U := U
      t := t
      fld_2796 := h_step_5662
      place_fld_2 := of_complex_lem_734
      q_pos := aux_sym_1386
      fld_698 := h_step_23455
      aux_sym_8935 := aux_sym_9449
      aux_sym_1894 := ?_
      aux_sym_4943 := ?_
      fld_2064 := fun i => ?_
      log_fld_58 := ?_
      aux_sym_5092 := fun v a => ?_
      fld_1287 := fun l => h_step_53883 l _ _ _ _
      fld_1580 := h_step_23489 }⟩
  · have h_step_21241 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ := h_step_44543
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul exp_le_lem_321 (aux_sym_6910 _)
            (V.aux_sym_9855 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos aux_sym_2439 8) h_step_21241
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.aux_sym_2587 o i
    have h3 : V.aux_sym_10485 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_step_21677 i
    nlinarith
  · linarith
  · have aux_sym_6589 := (htv ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos aux_sym_2439 _)]
    linarith [hmax a]

end aux_sym_5167.aux_sym_3096
