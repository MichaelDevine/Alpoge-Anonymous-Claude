module

public import Proofs.CoreArithmetic.CoreArithmeticNs214MonoPart2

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

lemma artin_galois_le_of_nat_deg_lem : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma core_arithmetic_le_lem_1234 : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma core_arithmetic_le_lem_5568 : q ≤ C := by
  have := h.artin_galois_le_of_nat_deg_lem; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma log_le_lem_14 : c + 8 ≤ C := by
  have := h.core_arithmetic_le_lem_5568; have := h.reset; omega
lemma core_arithmetic_le_lem_84 (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.log_le_lem_14; omega)

lemma sum_le_lem_454 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.log_le_lem_14; nlinarith

lemma matrix_linear_prop_of_poly_inj_lem (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.core_arithmetic_le_lem_1234

lemma core_arithmetic_le_lem_72 {z : ℕ} [Fact (2 ≤ z)] (Γ : CoreArithmeticNs104 (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (core_arithmetic_le_lem_1202 (z := z) h.core_arithmetic_le_lem_5568) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.artin_galois_le_of_nat_deg_lem
  rw [mul_assoc] at h3; omega

lemma combinatorics_graph_le_lem_2542 {z : ℕ} [Fact (2 ≤ z)] (Γ : CoreArithmeticNs104 (Fin z) z) : Γ.matrix_linear_le_lem_4 c ≤ C * (Γ.S + z ^ C) :=
  (CombinatoricsGraphNs1028.combinatorics_graph_le_lem_2542 (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.core_arithmetic_le_lem_72 Γ))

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
lemma core_arithmetic_le_lem_6106 (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.matrix_linear_prop_of_poly_inj_lem B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma core_arithmetic_le_lem_400 : C ^ I * (c * coreArithmeticDef_1150) ≤ C ^ (I + 1) * coreArithmeticDef_1150 := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.log_le_lem_14; omega))

lemma core_arithmetic_le_lem_6250 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.sum_le_lem_454 K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : CoreArithmeticNs1360 𝒜 c nR K coreArithmeticDef_1150 (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.core_arithmetic_le_lem_84 I)).trans (core_arithmetic_le_lem_6250 hc sd))
  core_arithmetic_eq_lem_12122 := ((Nat.le_mul_of_pos_left _ (hc.core_arithmetic_le_lem_84 I)).trans (core_arithmetic_le_lem_400 hc)).trans_lt
    (sd.core_arithmetic_eq_lem_12122.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((core_arithmetic_le_lem_6106 hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.matrix_linear_prop_of_poly_inj_lem B) (hc.combinatorics_graph_le_lem_2542 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.log_le_lem_14; gcongr <;> omega
      _ ≤ _ := sd.size
  IsCombinatoricsGraphLePred68 := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.log_le_lem_14.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.IsCombinatoricsGraphLePred68

lemma matrix_linear_eq_lem_192 : CoreArithmeticNs3138 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * coreArithmeticDef_1150) s B (x / 2) where
  prop_fld_2074 := by have := sd.prop_fld_2074; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (core_arithmetic_le_lem_6250 hc sd).trans le_rfl
  core_arithmetic_eq_lem_12122 := (core_arithmetic_le_lem_400 hc).trans_lt sd.core_arithmetic_eq_lem_12122
  nodes := by have := (Nat.cast_nonneg _).trans sd.IsCombinatoricsGraphLePred68; linarith [sd.nodes]
  index := (core_arithmetic_le_lem_6106 hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.core_arithmetic_le_lem_72 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  IsCombinatoricsGraphLePred68 := by
    have := sd.IsCombinatoricsGraphLePred68; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end CoreArithmeticNs3138

private lemma core_arithmetic_le_lem_498 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma CoreArithmeticNs1660.convex_measure_prop_lem {c q C e f I : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : CoreArithmeticNs3298 c q C) {𝒜 : CoreArithmeticNs3622} {nR N K coreArithmeticDef_1150 s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.ConvexMeasureSitesNs2) (hy : 𝒜.MatrixLinearNs104 hyp) (sd : CoreArithmeticNs3138 𝒜 C e (I + 1) nR K coreArithmeticDef_1150 s B x)
    (H : MatrixLinearNs1270 𝒜 0 D nR N K coreArithmeticDef_1150 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    MatrixLinearNs1270 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * coreArithmeticDef_1150) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.core_arithmetic_le_lem_6138
  have mv := CoreArithmeticNs3138.move hc sd s'
  refine ((h 𝒜 nR N K coreArithmeticDef_1150 (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (core_arithmetic_le_lem_498 hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.prop_fld_2074
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma CoreArithmeticNs1660.combinatorics_graph_le_lem_1572 {c q C e f : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : CoreArithmeticNs3298 c q C) (I : ℕ) :
    ∀ (𝒜 : CoreArithmeticNs3622) (nR N K coreArithmeticDef_1150 s B k' : ℕ) (x : ℝ), 𝒜.ConvexMeasureSitesNs2 → 𝒜.MatrixLinearNs104 hyp →
    k' = 𝒜.k + e * I → CoreArithmeticNs3138 𝒜 C e I nR K coreArithmeticDef_1150 s B x →
    MatrixLinearNs1270 𝒜 0 D nR N K coreArithmeticDef_1150 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : CoreArithmeticNs104 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      MatrixLinearNs1270 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * coreArithmeticDef_1150) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K coreArithmeticDef_1150 s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K coreArithmeticDef_1150 s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.matrix_linear_eq_lem_192 hc)
      (CoreArithmeticNs1660.convex_measure_prop_lem h hl hw hc ok hy sd H)
    have hN := CoreArithmeticNs3138.core_arithmetic_le_lem_6106 (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.core_arithmetic_le_lem_72 _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (CoreArithmeticNs3138.core_arithmetic_le_lem_6106 hc _) hN le_rfl (CoreArithmeticNs3138.core_arithmetic_le_lem_400 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma CoreArithmeticNs1660.prod_mem_of_submodule_lem_12 {c e f : ℕ} {l w : ℝ} (h : CoreArithmeticNs1660 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, ConvexMeasureNs1308 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, CoreArithmeticNs3298 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K coreArithmeticDef_1150 s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := CoreArithmeticNs1660.combinatorics_graph_le_lem_1572 h hl hw hc I 𝒜 nR N K coreArithmeticDef_1150 s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.log_le_lem_14

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
