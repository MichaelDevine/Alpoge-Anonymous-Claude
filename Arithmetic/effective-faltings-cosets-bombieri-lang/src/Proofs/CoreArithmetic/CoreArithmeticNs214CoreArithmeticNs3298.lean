module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

structure CoreArithmeticNs3298 (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace CoreArithmeticNs3298
variable {c q C : ℕ} (h : CoreArithmeticNs3298 c q C)
include h

lemma artin_galois_le_of_nat_deg_lem : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma core_arithmetic_le_lem_1234 : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma core_arithmetic_le_lem_5568 : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.artin_galois_le_of_nat_deg_lem
  omega
lemma log_le_lem_14 : c + 8 ≤ C := by
  have := h.reset
  have := h.core_arithmetic_le_lem_5568
  omega
lemma core_arithmetic_le_lem_84 (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.log_le_lem_14)

lemma sum_le_lem_454 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.log_le_lem_14]

lemma matrix_linear_prop_of_poly_inj_lem (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.core_arithmetic_le_lem_1234

lemma core_arithmetic_le_lem_72 {z : ℕ} [Fact (2 ≤ z)] (Γ : CoreArithmeticNs104 (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := core_arithmetic_le_lem_1202 h.core_arithmetic_le_lem_5568
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.artin_galois_le_of_nat_deg_lem

lemma combinatorics_graph_le_lem_2542 {z : ℕ} [Fact (2 ≤ z)] (Γ : CoreArithmeticNs104 (Fin z) z) : Γ.matrix_linear_le_lem_4 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (core_arithmetic_le_lem_6024 hq).trans ((Nat.le_add_right _ _).trans (h.core_arithmetic_le_lem_72 Γ))

end CoreArithmeticNs3298

structure CoreArithmeticNs3138 (𝒜 : CoreArithmeticNs3622) (C e I nR K coreArithmeticDef_1150 s B : ℕ) (x : ℝ) : Prop where
  prop_fld_2074 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  core_arithmetic_eq_lem_12122 : C ^ I * coreArithmeticDef_1150 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  IsCombinatoricsGraphLePred68 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace CoreArithmeticNs3138
variable {𝒜 : CoreArithmeticNs3622} {c q C e I nR K coreArithmeticDef_1150 s B : ℕ} {x : ℝ} (hc : CoreArithmeticNs3298 c q C)
  (sd : CoreArithmeticNs3138 𝒜 C e (I + 1) nR K coreArithmeticDef_1150 s B x)
include hc sd

omit sd in
lemma core_arithmetic_le_lem_6106 (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.matrix_linear_prop_of_poly_inj_lem B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma core_arithmetic_le_lem_400 : C ^ I * (c * coreArithmeticDef_1150) ≤ C ^ (I + 1) * coreArithmeticDef_1150 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.log_le_lem_14

lemma core_arithmetic_le_lem_6250 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.sum_le_lem_454 K)

lemma move (s' : ℕ) : CoreArithmeticNs1360 𝒜 c nR K coreArithmeticDef_1150 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.core_arithmetic_le_lem_84 I)
    have := sd.core_arithmetic_le_lem_6250 hc
    omega
  core_arithmetic_eq_lem_12122 := ((Nat.le_mul_of_pos_left _ (hc.core_arithmetic_le_lem_84 I)).trans (core_arithmetic_le_lem_400 hc)).trans_lt
    (sd.core_arithmetic_eq_lem_12122.trans_le (core_arithmetic_eq_lem_192 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((core_arithmetic_le_lem_6106 hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.matrix_linear_prop_of_poly_inj_lem B) (hc.combinatorics_graph_le_lem_2542 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.log_le_lem_14, by omega]
      _ ≤ 𝒜.nb := sd.size
  IsCombinatoricsGraphLePred68 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.IsCombinatoricsGraphLePred68
    exact ((Nat.le_add_right _ _).trans hc.log_le_lem_14).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma matrix_linear_eq_lem_192 : CoreArithmeticNs3138 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * coreArithmeticDef_1150) s B (x / 2) where
  prop_fld_2074 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.prop_fld_2074
  load := core_arithmetic_le_lem_6250 (𝒜 := 𝒜) hc sd
  core_arithmetic_eq_lem_12122 := (core_arithmetic_le_lem_400 hc).trans_lt sd.core_arithmetic_eq_lem_12122
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.IsCombinatoricsGraphLePred68
    linarith [sd.nodes]
  index := (core_arithmetic_le_lem_6106 hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.core_arithmetic_le_lem_72 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  IsCombinatoricsGraphLePred68 := by
    have IsCombinatoricsGraphLePred68 := sd.IsCombinatoricsGraphLePred68
    push_cast at IsCombinatoricsGraphLePred68 ⊢
    rw [pow_succ] at IsCombinatoricsGraphLePred68
    linarith

end CoreArithmeticNs3138

private lemma core_arithmetic_le_lem_498 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma CoreArithmeticNs1660.convex_measure_prop_lem {c q C e f I : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : CoreArithmeticNs3298 c q C) {𝒜 : CoreArithmeticNs3622} {nR N K coreArithmeticDef_1150 s s' B : ℕ} {x : ℝ} (ok : 𝒜.ConvexMeasureSitesNs2) (hy : 𝒜.MatrixLinearNs104 hyp)
    (sd : CoreArithmeticNs3138 𝒜 C e (I + 1) nR K coreArithmeticDef_1150 s B x) (H : MatrixLinearNs1270 𝒜 0 D nR N K coreArithmeticDef_1150 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    MatrixLinearNs1270 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * coreArithmeticDef_1150) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.core_arithmetic_le_lem_6138
  have prop_fld_2074 : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.prop_fld_2074
  have sum_le_lem_506 : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have IsSumEqZeroPred6 := h 𝒜 nR N K coreArithmeticDef_1150 (s + s') ((c + 8) * B) x _ ok hy prop_fld_2074 (sd.move hc s') sum_le_lem_506 H
  exact (IsSumEqZeroPred6.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (core_arithmetic_le_lem_498 hl)

lemma CoreArithmeticNs1660.combinatorics_graph_le_lem_1572 {c q C e f : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : CoreArithmeticNs3298 c q C) (I : ℕ) : ∀ (𝒜 : CoreArithmeticNs3622) (nR N K coreArithmeticDef_1150 s B k' : ℕ) (x : ℝ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.MatrixLinearNs104 hyp →
    k' = 𝒜.k + e * I → CoreArithmeticNs3138 𝒜 C e I nR K coreArithmeticDef_1150 s B x → MatrixLinearNs1270 𝒜 0 D nR N K coreArithmeticDef_1150 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : CoreArithmeticNs104 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      MatrixLinearNs1270 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * coreArithmeticDef_1150) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K coreArithmeticDef_1150 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K coreArithmeticDef_1150 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.matrix_linear_eq_lem_192 hc)
      (h.convex_measure_prop_lem hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (CoreArithmeticNs3138.core_arithmetic_le_lem_6106 hc _) ?_ le_rfl (CoreArithmeticNs3138.core_arithmetic_le_lem_400 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.core_arithmetic_le_lem_72 _)
    · simpa only [mul_one] using CoreArithmeticNs3138.core_arithmetic_le_lem_6106 (nR := N) (I := I) (B := B) hc 1

lemma CoreArithmeticNs1660.prod_mem_of_submodule_lem_12 {c e f : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, ConvexMeasureNs1308 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, CoreArithmeticNs3298 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K coreArithmeticDef_1150 s B ok hy prop_fld_2074 load core_arithmetic_eq_lem_12122 index size IsCombinatoricsGraphLePred68 H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.combinatorics_graph_le_lem_1572 hl hw hc I 𝒜 nR N K coreArithmeticDef_1150 s B _ B ok hy rfl
    ⟨prop_fld_2074, load, core_arithmetic_eq_lem_12122, le_rfl, index, size, Nat.cast_le.2 IsCombinatoricsGraphLePred68⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.log_le_lem_14

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
