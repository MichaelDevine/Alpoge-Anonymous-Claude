module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionCardLe828
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart12
import all Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart12

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

private theorem ArtinGaloisNs388.artin_galois_prop_of_log_exp_lem_4 (V : ArtinGaloisNs388 hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (h_le_hyp_4284 : 0 ≤ C₀) (hC₀ : V.MatrixLinearNs2798 ≤ C₀) (h_poly_hyp_90 : 0 ≤ c')
    (h_sum_hyp_218 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.IsLogPrimeEqPred * x) → s.core_arithmetic_prop_of_card_lem_40 Q ≤ Real.exp (c' * x))
    (h_ne_zero_hyp_634 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) * (2 * V.IsLogPrimeEqPred + d) ≤ c₁)
    (o : Ω) (pivot : Fin (coreArithmeticDef_1262 s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩)
    (h_eq_hyp_6426 : Real.exp (δ * V.J o) ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (ArtinGaloisNs2524 V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
  have matrix_eq_zero_lem_168 : 1 ≤ V.J o := V.matrix_linear_le_lem_14 o
  have h_le_hyp_5314 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).polynomial_rings_le_lem_1932
  have val_fld_4140 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.tendsto_eventually_lem_46 o i)]
    have h1 := V.log_le_lem_366 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.MatrixLinearNs2798 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, polynomial_rings_eq_lem_774, h_step_hyp_52320, h_step_hyp_50322, h_step_hyp_9852, h_step_hyp_28570⟩ :=
    hT.val_fld_6266.1 4 (V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_eq_hyp_6426
  have h_mem_hyp_18 := h_step_hyp_28570 C₀ h_le_hyp_4284
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_774
  norm_num at h_step_hyp_52320 h_step_hyp_50322 h_step_hyp_9852
  choose t matrix_linear_exists_lem_1318 h_step_hyp_24476 htv using fun i => inf_place_le_of_log_abs_lem (F := (V.X o).F) (V.tendsto_eventually_lem_46 o i)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred := by positivity
  have h_log_hyp_64 := log_exp_abs_le_lem_18 h_ne_zero_hyp_604 (by positivity) (V.discr_exp_le_lem o)
  obtain ⟨U, h_le_hyp_6554, h_log_hyp_66, h_step_hyp_16694⟩ := (V.C o).artin_galois_prop_of_log_lem_4 (V.admissible o) hT (V.reduced o)
  choose h_step_hyp_6482 h_step_hyp_60902 using h_step_hyp_16694
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_log_hyp_66.trans ?_
    calc Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) *
          (Real.log (V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred) + d * (V.X o).size)
        ≤ Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial * (V.X o).size + (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) *
          ((2 * V.IsLogPrimeEqPred + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_exp_le_hyp_152 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_le_hyp_6554)]
    exact hUc
  have h_step_hyp_62038 : ∀ v : InfinitePlace (V.X o).F, ∃ T : ArtinGaloisNs1850 s, (V.C o).InfPlaceStruct (V.f o) T
      (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_le_hyp_120 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).artin_galois_prop_of_inf_place_lem_14 hT (V.reduced o) matrix_linear_exists_lem_1318 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.tendsto_eventually_lem_46 o _) ?_
    · rw [inv_pow, map_inv₀, h_le_hyp_120, inv_mul_le_iff₀ (pow_pos polynomial_rings_eq_lem_1442 _), mul_one]
      exact (val_fld_4140 i).trans h_mem_hyp_18
    · rw [map_mul, h_le_hyp_120, v.map_natCast]
      have hd := h_sum_hyp_218 _ _ h_ne_zero_hyp_604 hs (V.discr_exp_le_lem o)
      have hp := V.tendsto_eventually_lem_46 o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact log_exp_le_lem_182.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.core_arithmetic_prop_of_card_lem_40 (V.IsLogPrimeEqPred * ((discr (V.X o).F).natAbs : ℝ) ^ V.IsLogPrimeEqPred)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose core_arithmetic_eq_lem_20162 h_step_hyp_26562 using h_step_hyp_62038
  refine ⟨{
      q := q
      U := U
      t := t
      prime_spectrum_fld_2 := h_step_hyp_6482
      inf_place_fld_4 := core_arithmetic_eq_lem_20162
      q_pos := polynomial_rings_eq_lem_774
      val_fld_1548 := h_le_hyp_6554
      convex_measure_ne_zero_lem_172 := matrix_linear_exists_lem_1318
      log_eventually_lem_2 := ?_
      log_le_lem_702 := ?_
      prop_fld_1630 := fun i => ?_
      log_le_fld_80 := ?_
      matrix_linear_le_lem_1096 := fun v a => ?_
      prop_fld_998 := fun l => h_step_hyp_60902 l _ _ _ _
      prop_fld_1232 := h_step_hyp_26562 }⟩
  · have h_dvd_hyp_98 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ := h_step_hyp_50322
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul log_exp_le_lem_182 (val_fld_4140 _)
            (V.tendsto_eventually_lem_46 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos polynomial_rings_eq_lem_1442 8) h_dvd_hyp_98
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.log_le_lem_366 o i
    have h3 : V.MatrixLinearNs2798 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_step_hyp_24476 i
    nlinarith
  · linarith
  · have core_arithmetic_eq_lem_15176 := (htv ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos polynomial_rings_eq_lem_1442 _)]
    linarith [hmax a]

theorem ArtinGaloisNs388.CoreArithmeticNs3446.exp_exists_lem_10 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Ω} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ jump^[5] G b ∧ c ≤ jump^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (ArtinGaloisNs2524 V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.coreArithmeticDef_362 * s.β.d
  have hs0 : s.CoreArithmeticNs3446 (G^[0] b) := hs
  have hs1 : s.CoreArithmeticNs3446 (G^[1] b) := hs.mono (hG.core_arithmetic_le_lem_262 1 b)
  have hn : n ≤ G^[4] b := hG.tensor_liouville_le_lem_8 (hG.up (hs0.model.core_arithmetic_le_lem_2126 hG) (by norm_num)) (hG.core_arithmetic_le_lem_78 3 hs.branch.degree)
  have hL : 2 * V.IsLogPrimeEqPred ≤ G^[1] b := by
    rw [two_mul]
    exact hG.log_le_lem_14 (hG.core_arithmetic_le_lem_78 0 hV.IsLogPrimeEqPred) (hG.core_arithmetic_le_lem_78 0 hV.IsLogPrimeEqPred)
  have h_step_hyp_14808 : 3 * b ≤ G^[5] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := 2) (by norm_num)) (hG.core_arithmetic_le_lem_78 4 le_rfl)
  have h_step_hyp_29426 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.log_le_lem_14 (hG.up (hG.core_arithmetic_le_lem_62 hn) (by norm_num)) (hG.tensor_liouville_le_lem_8 (hG.up hn (by norm_num)) h_step_hyp_14808)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.IsLogPrimeEqPred + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.IsLogPrimeEqPred : ℝ) ≤ b := by exact_mod_cast hV.IsLogPrimeEqPred
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.IsLogPrimeEqPred : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have h_dvd_hyp_98 : 8 * b * m ≤ G^[5] b :=
      hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := 1) (by norm_num)) (hG.core_arithmetic_le_lem_78 3 le_rfl)) (hG.core_arithmetic_le_lem_78 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 h_dvd_hyp_98)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.log_le_lem_14 (hG.log_le_lem_14 (hG.log_le_lem_14 (hG.core_arithmetic_le_lem_78 41 le_rfl) (hG.up h_step_hyp_29426 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.combinatorics_graph_le_lem_30 (i := 41) (by norm_num))
  have h_step_hyp_46212 : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ jump^[5] G b := fun hi hx =>
    hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    h_step_hyp_46212 (by norm_num) (hG.core_arithmetic_eventually_lem hA), h_step_hyp_46212 (by norm_num) hc, fun o pivot hmax h_eq_hyp_6426 => ?_⟩
  have h := V.artin_galois_prop_of_log_exp_lem_4 (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.MatrixLinearNs2798
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.exp_le_lem_134 hG (c := 2 * V.IsLogPrimeEqPred) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax h_eq_hyp_6426
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end Arithmetic2.CurveReduction
