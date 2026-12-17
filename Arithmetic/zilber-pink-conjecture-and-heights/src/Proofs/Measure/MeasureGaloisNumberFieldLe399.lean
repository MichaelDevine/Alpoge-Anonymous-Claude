module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureNnreal16
import Proofs.Measure.MeasureGaloisNumberFieldLe368
import Proofs.Measure.MeasureGaloisNumberFieldLe356
import Proofs.Measure.MeasureGaloisNumberFieldLe395
import Proofs.Measure.MeasureGaloisNumberFieldLe390
import Proofs.Measure.MeasureZmodPrimeEq81
import Proofs.Measure.MeasureZmodDistLe73
import Proofs.Measure.MeasureZmodNnreal34
import Proofs.Measure.MeasureFilterDistLe33
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureTendstoNhdsLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem AuxNs1686.AuxNs3528.drop {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L}
    {V' : σ' → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.AuxNs5212 ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (E' : σ' → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      w.AuxNs1163 P n (aux_sym_358 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.AuxNs3528 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.AuxNs3528 ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, aux_sym_4939, h_step_298, h_step_2080, aux_sym_6639, h_step_29521, h_step_41074, h_step_52205⟩ := aux_le_lem_6331 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.aux_sym_9065 ≤ S := le_trans (le_self_pow₀ (by linarith [w.fld_2853.hundred]) (by norm_num)) hreg.2.2
  have aux_sym_4071 : w.aux_sym_9065 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, aux_sym_706, hfe, hfy⟩ := h
  have h_step_25688 : Loc (fun o α => V α o) := Loc.aux_decl_151 ha.1
  have h_step_10644 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have aux_sym_6804 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_56085 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, h_step_50292⟩ := w.dist_log_le_lem_14 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_step_298 aux_sym_4071 h_step_2080
    (by linarith) (R := S ^ 3) (B := B) aux_sym_6639 (by linarith) h_step_25688 hy aux_sym_6804 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_step_52205
  choose! E E' h_step_266 using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := aux_sym_9833.Field.AuxNs305.log_le_lem_754 w hS hc aux_sym_4939 hreg.1.2.2.1 hN2; linarith)
  have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have h_step_46763 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.of_zmod_dist_lem_12 hreg ha hu' h_step_46763 E (fun P hP => ?_) aux_sym_706 (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := h_step_266 P hP
    exact ⟨(of_zmod_lem_275 hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine AuxNs26.AuxNs6603.mono ω h_step_50292 hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    obtain ⟨hH, hi⟩ := h_step_266 P hP
    obtain ⟨hst, aux_sym_7917, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, AuxNs5949 n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have h_step_35348 : w.AuxNs1163 P n (aux_sym_358 S) (E P) V := ⟨(of_zmod_lem_275 hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have h_step_2350 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (aux_sym_7917 α i μ)
    have hτ1 : aux_sym_358 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : aux_sym_358 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have aux_sym_2239 : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
        w.aux_sym_345.aux_decl_413 P n m F = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.aux_sym_345.eq_of_zmod_nnreal_lem_7 h7 n m F
    set IntermediateFieldNumberFieldNs10 : aux_sym_1797 → σ → 𝓞 L := fun o α => V α o with h_step_1482
    set xa := Cone.aux_decl_413 (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.aux_decl_413 (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : aux_decl_921 IntermediateFieldNumberFieldNs10 xj = aux_decl_921 IntermediateFieldNumberFieldNs10 xa := of_zmod_nnreal_lem_92 (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (aux_decl_921 IntermediateFieldNumberFieldNs10 xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) :=
      aux_sym_9833.Field.AuxNs305.dist_log_le_of_zmod_lem_11 (w.sys P h7) w hst h_step_2350 ha.1 h_step_31128 hτ1 h_step_35348
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [aux_sym_2239] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have h_step_18868 : 0 ≤ aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have aux_sym_1930 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := aux_le_lem_2922 hS (by positivity) (by linarith) aux_sym_1930 hnl
    have hE := sqrt_le_lem_2 hS h_step_10644 hk
    rw [aux_sym_2239]
    calc dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 xa)
        ≤ dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xa)) +
            dist ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xa)) ((w.core P).aux_decl_62 xa) := dist_triangle _ _ _
      _ = dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xj)) + dist xa (aux_decl_921 IntermediateFieldNumberFieldNs10 xa) := by
          rw [h2, (w.core P).aux_lem_6748.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem AuxNs1686.AuxNs3528.zmod_dist_le_of_nnreal_lem_11 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ha : w.AuxNs5212 ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.AuxNs3528 ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (aux_decl_921 (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V →
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, aux_sym_4939, h_step_298, h_step_2080, aux_sym_6639, h_step_29521, h_step_41074, h_step_52205⟩ := aux_le_lem_6331 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.aux_sym_9065 ≤ S := le_trans (le_self_pow₀ (by linarith [w.fld_2853.hundred]) (by norm_num)) hreg.2.2
  have aux_sym_4071 : w.aux_sym_9065 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, aux_sym_706, hfe, hfy⟩ := h
  have h_step_25688 : Loc (fun o α => V α o) := Loc.aux_decl_151 ha.1
  have h_step_10644 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have aux_sym_6804 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_56085 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, h_step_50292⟩ := w.dist_log_le_lem_14 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_step_298 aux_sym_4071 h_step_2080
    (by linarith) (R := S ^ 3) (B := B) aux_sym_6639 (by linarith) h_step_25688 hy aux_sym_6804 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) h_step_52205
  set IntermediateFieldNumberFieldNs10 : aux_sym_1797 → σ → 𝓞 L := fun o α => V α o with h_step_1482
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 x)) ≤
      dist (w.aux_sym_27 P y) ((w.core P).aux_decl_62 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with h_step_49587
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := aux_sym_9833.Field.AuxNs305.log_le_lem_754 w hS hc aux_sym_4939 hreg.1.2.2.1 hN2; linarith)
  · have hK := aux_lem_5172 (X := w.W.M.F) IntermediateFieldNumberFieldNs10
    calc dist u (aux_decl_921 IntermediateFieldNumberFieldNs10 u) ≤ dist u (aux_decl_921 IntermediateFieldNumberFieldNs10 y) :=
          AuxNs355.dist_le_lem_261 (hK.1.aux_sym_571 hK.2) u (dist_le_lem_121 hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (sqrt_le_lem_69 hS h_step_10644)
  · intro P
    have := aux_sym_706 P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := sum_le_lem_34 ω (f := f) (c := S⁻¹ ^ 2) hC h_step_50292
    have h_step_21078 : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have aux_sym_9449 : 0 < S⁻¹ := inv_pos.2 hS0
      have aux_sym_799 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left aux_sym_799 aux_sym_9449.le
      have aux_sym_8279 : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
      have aux_sym_9678 : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
      have h_step_15049 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have hSp : P ∈ w.aux_sym_5458 := hreg.2.1 hP
    obtain ⟨hst, aux_sym_7917, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have aux_sym_2239 : w.aux_sym_345.aux_decl_413 P n (a P) E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P h7) n (a P) fun o α => E α o) :=
      w.aux_sym_345.eq_of_zmod_nnreal_lem_7 h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have h_step_2350 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (aux_sym_7917 α i μ)
      have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
      have hτ1 : aux_sym_358 S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : aux_sym_358 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.aux_decl_413 (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (aux_decl_921 IntermediateFieldNumberFieldNs10 xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) :=
        aux_sym_9833.Field.AuxNs305.dist_log_le_of_zmod_lem_11 (w.sys P h7) w hst h_step_2350 ha.1 h_step_31128 hτ1 hE
      have h1 := hq xa
      rw [aux_sym_2239] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have h_step_18868 : 0 ≤ aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have aux_sym_1930 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * aux_sym_406 (2 * aux_sym_358 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := aux_le_lem_2922 hS (by positivity) (by linarith) aux_sym_1930 hnl
      have aux_sym_2947 := sqrt_le_lem_2 hS h_step_10644 hk
      rw [aux_sym_2239]
      calc dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 xa)
          ≤ dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xa)) +
              dist ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xa)) ((w.core P).aux_decl_62 xa) := dist_triangle _ _ _
        _ = dist (w.aux_sym_27 P u) ((w.core P).aux_decl_62 (aux_decl_921 IntermediateFieldNumberFieldNs10 xa)) + dist xa (aux_decl_921 IntermediateFieldNumberFieldNs10 xa) := by
            rw [(w.core P).aux_lem_6748.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : aux_sym_2804 (w.aux_sym_27 P u) ≤ S ^ 3 + 1 := by
        unfold AuxNs1686.aux_sym_27
        rw [dif_pos hSp, (w.toAuxStruct6.aux_eq_lem_3563 _ u).2]
        exact le_trans (hu.range.aux_sym_9458 w.W.mass).1 (by linarith)
      have hm := w.le_of_zmod_nnreal_lem_38 ha hP hE.1
      have hd : dist (w.aux_sym_27 P u) (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ aux_sym_2804 (w.aux_sym_27 P u) + aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ aux_sym_2804 x + aux_sym_2804 z := fun x z => by
          unfold aux_sym_2804
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := aux_sym_706 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem AuxNs1686.AuxNs346.drop {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : AuxNs2219 ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.AuxNs2627 ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.AuxNs346 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.AuxNs346 ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have h_step_16873 : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have h_step_18244 : AuxNs2219 ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, h_step_16873, hnl⟩
  have h_step_290 : w.AuxNs2627 ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := aux_lem_9289 ((α : σ') → aux_sym_8728 w.D (q' α)) hX.1
  set h_step_15101 : (γ : σ ⊕ σ') → aux_sym_1797 → aux_sym_8728 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => aux_sym_1797 → aux_sym_8728 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with h_step_22776
  have hU : AuxNs2909 fun o γ => h_step_15101 γ o := by
    have := aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => aux_sym_8728 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have aux_sym_5952 := h h_step_15101 hU
  set V : σ → aux_sym_1797 → 𝓞 L := fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o) with hV
  set V' : σ' → aux_sym_1797 → 𝓞 L := fun α o => aux_sym_1850 (w.aux_decl_33 β) (Y o α) with hV'
  have h_step_29830 : (fun γ o => aux_sym_1850 (w.aux_decl_33 β) (h_step_15101 γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have h_step_14616 : (fun γ => w.algHomDef_175 β (h_step_15101 γ)) = Sum.elim V V' := h_step_29830
  rw [h_step_29830] at aux_sym_5952
  have htJ : w.AuxNs5212 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := aux_sym_9833.Field.AuxNs305.aux_lem_33213 w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [h_step_14616] at this
  have htA : w.AuxNs5212 ω S n a V := aux_sym_9833.Field.AuxNs305.aux_lem_33213 w (β := β) (by linarith) hreg.2.1 h_step_18244 h_step_290 hX
  refine AuxNs1686.AuxNs3528.drop hreg htJ htA ?_ hB he aux_sym_5952
  intro P hP
  have hSp : P ∈ w.aux_sym_5458 := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_34073 : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := h_step_34073 γ
    have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, h_step_5837, h_step_10273, h_step_14429, E, Q, dec, -, h_step_31253, h_step_4984, h_step_42871, h_step_43668⟩ :=
    aux_sym_9833.Field.AuxNs305.zmod_le_lem_13 w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := h_step_5837
  letI := h_step_10273
  letI := h_step_14429
  have h_step_4186 : AuxNs2909 fun o α => E α o := aux_lem_19558 h_step_4984
  have h_step_27911 : Indep (fun o α => Y o α) (aux_sym_352 (fun o α => X α o) (fun o α => E α o)) :=
    h_step_42871.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨aux_sym_2771, h_step_42128, h_step_3815, h_step_31468, E', Q', aux_sym_10547, -, h_step_45849, h_step_53504, h_step_18865, h_step_32855⟩ :=
    aux_sym_9833.Field.AuxNs305.zmod_le_lem_13 w (β := β) (X := fun α o => Y o α) hY (hX.1.aux_sym_352 h_step_4186.1) h_step_27911 hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := h_step_42128
  letI := h_step_3815
  letI := h_step_31468
  have h_step_1714 : AuxNs2909 fun o α => E' α o := aux_lem_19558 h_step_53504
  have h_step_47788 : auxDef_10189 (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have h_step_40091 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (h_step_18865.mono h_step_47788 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨of_zmod_lem_183 h_step_4186 h_step_1714 h_step_40091, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (AuxNs325.aux_le_lem_3747 (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((h_step_43668 α).trans (aux_le_lem_8768 hS (h_step_34073 (Sum.inl α))))
      show E α o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X α o))
      rw [heq, h_step_31253]
    · refine le_trans (AuxNs325.aux_le_lem_3747 (B := fun o => Y o α ≠ aux_sym_10547 α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((h_step_32855 α).trans (aux_le_lem_8768 hS (h_step_34073 (Sum.inr α))))
      show E' α o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (Y o α))
      rw [heq, h_step_45849]
  · refine h_step_18865.mono h_step_47788 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show aux_sym_1850 (w.aux_decl_33 β) (X α o) = aux_sym_1850 (w.aux_decl_33 β) (X α o')
    rw [congrFun h.1 α]

end aux_sym_9833.Field.AuxNs305
