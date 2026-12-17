import Proofs.Matrix.MatrixDetTrace46
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace109
import Proofs.Matrix.MatrixFinrankSubmodule8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem trace_eq_lem_33 (h3 : aux_sym_6390) (aux_sym_8244 : auxDef_798) (aux_sym_5270 : aux_sym_2859.AuxNs187) {σ} {τ₁ τ₁' : aux_sym_3628 g} {v} (m₁ : AuxNs1714 σ τ₁ τ₁' v) {t : AuxNs196 g ℤ}
    (p : AuxNs2409 ⊤ t τ₁) (hs : aux_sym_2941 t) : ∃ t', aux_sym_2941 t' ∧ AuxNs2409 ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, aux_sym_6589⟩ := (aux_sym_8244 g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, aux_sym_6327⟩ := aux_sym_307 aux_sym_8244 m₁ (p.2 _ p.1 rfl)
  have aux_sym_7635 : ∀ N, 0 < N → aux_sym_27 N (v' N) * aux_sym_27 N (v N) = 1 := fun N hN => by
    rw [← map_mul, aux_sym_4059.1 (aux_sym_6589 N hN), map_one]
  have aux_sym_4725 := fun N hN => mul_eq_one_comm.1 (aux_sym_7635 N hN)
  have aux_sym_6317 := fun N hN => aux_sym_4059.1 (aux_sym_6327 N hN)
  simp only [map_mul] at aux_sym_6317
  have aux_sym_10046 : AuxNs339 v' (aux_sym_212 ⊤) (aux_sym_212 ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, aux_sym_4059.2 (by
    simp only [map_mul, mul_assoc, aux_sym_4725 N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (aux_lem_4573 (aux_sym_6589 _ (Nat.succ_pos _))
      (aux_sym_6327 _ (Nat.succ_pos _)) (aux_sym_4059.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : AuxNs196 g ℤ, aux_sym_27 n.succ Aᵀ = (aux_sym_27 n.succ A)ᵀ := fun _ => rfl
    have aux_sym_3336 := congrArg (aux_sym_27 n.succ) hs
    have aux_sym_4350 := aux_sym_4725 _ n.succ_pos
    have aux_sym_725 := aux_sym_6317 _ n.succ_pos
    have aux_sym_5151 := congrArg transpose aux_sym_4350
    have h_step_51152 := congrArg transpose aux_sym_725
    rw [← sub_zero (_ + _)]
    refine aux_sym_4059.2 ?_ i j
    simp only [aux_sym_4059, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk aux_sym_3336 aux_sym_5151 h_step_51152 ⊢
    generalize aux_sym_27 _ (v _) = a, aux_sym_27 _ (v' _) = a', aux_sym_27 _ t = s, aux_sym_27 _ t' = s', aux_sym_27 _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← h_step_51152, ← mul_assoc, mul_assoc _ s', ← aux_sym_725, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, aux_sym_3336, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← aux_sym_4350]
    nth_rw 1 [aux_sym_4350, ← aux_sym_5151]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := aux_sym_226 A
    refine ((aux_sym_8038 τ₁').smul_mem_iff hc).1 (e1 ▸ (aux_sym_5270 (aux_sym_6975 g)).2 (aux_sym_8038 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := aux_sym_3679 h3 aux_sym_5270 ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := aux_sym_10046 _ hp A' trivial
    obtain ⟨A₀, n1, aux_sym_6544, aux_sym_1186⟩ := H N B hB (by
      have aux_sym_7858 := congrArg (aux_sym_27 (e * N)) (aux_sym_5009 (A := A' * t') (B := t' * A') (by
        rw [aux_sym_2869, aux_sym_2869, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have aux_sym_7167 := aux_sym_7635 _ hp
      have aux_sym_4350 := aux_sym_4725 _ hp
      have aux_sym_725 := aux_sym_6317 _ hp
      simp only [aux_sym_4059, map_mul] at e2 aux_sym_7858 ⊢
      generalize aux_sym_27 (e * N) (v _) = a, aux_sym_27 (e * N) (v' _) = a', aux_sym_27 (e * N) t = s, aux_sym_27 (e * N) t' = s',
        aux_sym_27 (e * N) B = b, aux_sym_27 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, aux_sym_7167, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← aux_sym_725, ← mul_assoc, aux_sym_7167, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * aux_sym_4350 * b' - b' * aux_sym_4350 * s' - aux_sym_7858) * a)
    obtain ⟨ψ, aux_sym_1323, aux_sym_1492⟩ := aux_sym_307 aux_sym_8244 m₁ (p.2 _ n1 (by rw [← aux_sym_2869, aux_sym_6544, aux_sym_2869]))
    refine ⟨ψ, aux_sym_1323, aux_sym_4059.2 ?_⟩
    have f1 := aux_lem_15829 e2
    have f2 := aux_lem_15829 (aux_sym_1492 _ hp)
    have aux_sym_2616 := aux_lem_15829 (aux_sym_6589 _ hp)
    simp only [aux_sym_4059, map_mul, map_one] at f1 f2 aux_sym_2616 aux_sym_1186
    rw [← one_mul (aux_sym_27 N A'), ← mul_eq_one_comm.1 aux_sym_2616, mul_assoc, f1, aux_sym_1186, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 aux_sym_2616, mul_one]
  · rw [map_mul, map_mul, ← mul_one (aux_sym_27 _ t'), ← aux_sym_4725 _ (Nat.succ_pos _), ← mul_assoc (aux_sym_27 _ t'),
      ← aux_sym_6317 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, aux_sym_7635 _ (Nat.succ_pos _), one_mul]

theorem aux_iff_lem_121 {t : AuxNs196 g ℤ} : aux_sym_2941 (matrixDef_73 t) ↔ aux_sym_2941 t := by
  rw [aux_sym_2941, aux_sym_2941, ← aux_eq_lem_7760, ← aux_sym_9508, aux_eq_lem_6066, show (matrixDef_73 t)ᵀ = matrixDef_73 tᵀ from rfl, ← aux_eq_lem_13430, ← aux_eq_lem_13430, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixDef_73, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem trace_eq_lem_26 (A : AuxNs196 g ℤ) : (matrixDef_73 A * matrixDef_73 A).trace = (A * A).trace := by
  rw [← aux_eq_lem_13430, ← aux_eq_lem_6066, trace_eq_lem_32, trace_eq_lem_29, Rat.cast_intCast]

def aux_sym_215 (t : AuxNs196 g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem aux_lem_13629 {t : AuxNs196 g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : aux_sym_2859.aux_sym_270 (aux_sym_212 (aux_sym_215 (aux_sym_345 t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem card_le_of_trace_lem (h1 : AuxNs382) {W : AuxNs196 g ℝ} {τ : aux_sym_3628 g} (s : aux_sym_2941 W) (f : auxDef_7727 W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : aux_sym_6975 g}
    (aux_sym_5336 : ((D • single j i 1 - W) * aux_sym_822 τ).trace = 0) (aux_sym_3657 : ∀ a c, |W a c| ≤ b) :
    |aux_sym_822 τ i j| ≤ Fintype.card (aux_sym_6975 g) + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (b * b)) := by
  have aux_sym_5555 := aux_lem_12023 h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at aux_sym_5336
  rw [← aux_sym_5336, abs_mul, abs_of_pos (one_pos.trans_le hD)] at aux_sym_5555
  have aux_sym_9236 : |(W * W).trace| ≤ Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      AuxNs893.aux_sym_7646.aux_le_lem_10267 aux_sym_3657 aux_sym_3657 a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (aux_sym_822 τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (aux_sym_822 τ i j)]

theorem log_le_lem_193 {R d N : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (h : d ≤ aux_sym_3620.E 9 R) (h' : (N : ℝ) ≤ aux_sym_3620.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ aux_sym_3620.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (aux_sym_3620.aux_decl_526 (k := 16) hR (by have := aux_sym_3620.aux_le_lem_6896 16 R; have := aux_sym_3620.up (k := 16) h; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem aux_lem_15474 {M R : ℕ} (G : aux_sym_3620.aux_sym_8606 g M R) : ∀ t : AuxNs196 g ℤ, ∀ τ ∈ aux_sym_5808 g, aux_sym_2941 t → AuxNs2409 ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : aux_sym_5458 g) (t' : AuxNs196 g ℤ),
      AuxNs143 (1 / N.aux_sym_27 g) (aux_sym_47 γ.1 τ) ∧ aux_sym_2941 t' ∧ AuxNs2409 ⊤ t' (aux_sym_47 γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ aux_sym_3620.E 8 R := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, hcR, B, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  obtain ⟨c', h_step_39726, c1, aux_sym_9858⟩ := aux_lem_20946 g c c0 R hR hκ hcR
  obtain ⟨C, h_step_6302, aux_sym_4813⟩ := matrix_trace_le_of_card_lem (κ := aux_sym_6975 g) c1 (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_1244 hR hκ)) h_step_39726
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  rw [← aux_sym_4538]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := aux_lem_10769 f.hL2 (γ := γ) (h_step_24355 := ⊤) (fun _ => Iff.rfl) h p
    have s' : aux_sym_2941 (matrixDef_73 (γ.1 * t * γ⁻¹.1)) := by rw [aux_eq_lem_13430, aux_eq_lem_13430]; exact aux_lem_25237 γ (aux_iff_lem_121.2 hs)
    refine ⟨γ, _, r, aux_iff_lem_121.1 s', p', fun i j => (aux_sym_4813 _ _ _ (-1) (R + 1) (aux_sym_9858 _ r).1 (by positivity) ?_ ?_ i j).trans
      (aux_sym_3620.aux_le_lem_9081 (k := 7) hR (aux_sym_3620.aux_le_lem_10282 h_step_6302) (by positivity) (by have := aux_sym_3620.aux_le_lem_6896 7 R; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))⟩
    · have := p'.2 _ trivial rfl
      rw [aux_eq_lem_6066] at this
      rw [aux_sym_2941] at s'
      rw [aux_sym_9137, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * aux_sym_822 (aux_sym_47 γ.1 τ) - J (Fin g) ℝ * this
    · rw [trace_eq_lem_26, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, aux_lem_84, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, aux_lem_84, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem finrank_le_of_trace_lem {M R : ℕ} (G : aux_sym_3620.aux_sym_8606 g M R) {t : AuxNs196 g ℤ} {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g)
    (hs : aux_sym_2941 t) (p : AuxNs2409 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, AuxStruct101 M k τ ∧ Module.finrank ℚ k ≤ aux_sym_3620.E 9 R := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  have hM := G.aux_sym_5190.1
  have d1 := aux_sym_10276.fld_1702 f.aux_sym_9303 f.aux_sym_6730 (aux_sym_10276.hD1 f.aux_sym_9303)
  have aux_sym_4651 := aux_lem_1362 f.aux_sym_3885 (aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885)
  have mv := aux_lem_15474 f G
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_3620.E 8 R) (fun (d : aux_sym_6975 g × aux_sym_6975 g → ℤ) (q : aux_sym_3628 g) =>
    q ∈ aux_sym_5808 g ∧ AuxNs2409 ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (f.aux_sym_2854 g).2.2.2.1 {aux_sym_345 (of fun i j => d (i, j))}
      exact aux_eq_lem_5623 f.aux_sym_9303 b.1 a.1 (aux_lem_21089 (fun A hA => b.2.2 A trivial ((aux_sym_7014 A).1 hA _ rfl))
        ((aux_sym_619 _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, h_step_31205, aux_sym_8421⟩ := aux_lem_29138 f.hL2 d1 (aux_sym_10276.aux_sym_2568 aux_sym_10276.aux_sym_9197) g M c _ B hM R hR G.le.1 G.le.2
  have z := aux_lem_5273 hM
  have aux_sym_2279 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, aux_sym_7635, aux_sym_4725⟩ := aux_sym_8421 τ _ S (IntermediateField.adjoin.finiteDimensional aux_sym_2279)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.aux_sym_7594 σ τ h
      obtain ⟨t', a1, a2, a3⟩ := trace_eq_lem_33 f.aux_sym_7299 f.aux_sym_9185 (aux_sym_10276.hK0 aux_sym_10276.hR1) m p hs
      obtain ⟨γ, t'', r, -, aux_sym_8407, aux_sym_6691⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, aux_sym_7370 (fun q => t'' q.1 q.2) _ (fun q => aux_sym_6691 _ _) ⟨r.1, aux_sym_8407⟩⟩
  rw [IntermediateField.adjoin.finrank aux_sym_2279, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at aux_sym_4725
  replace aux_sym_4725 := (aux_sym_4725.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (aux_sym_3620.aux_sym_302 (k := 8) hR (by
    have := le_refl (aux_sym_3620.E 8 R); have := aux_sym_3620.aux_sym_8093 8 G.le.1; have := aux_sym_3620.up (k := 8) h_step_31205; have := aux_sym_3620.up (k := 8) (aux_sym_3620.aux_sym_3651 hR hκ); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  exact ⟨k, aux_sym_7635, aux_sym_4725⟩

theorem finrank_le_of_trace_lem_2 {M R : ℕ} (G : aux_sym_3620.aux_sym_8606 g M R) (H : aux_sym_3620.AuxNs4246 g M R) {t : AuxNs196 g ℤ} {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g)
    (hs : aux_sym_2941 t) (p : AuxNs2409 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, AuxStruct101 M k τ ∧ Module.finrank ℚ k ≤ aux_sym_3620.E 9 R ∧ AuxNs211 M k τ (aux_sym_3620.E 17 R) := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, hcR, B, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  have hM := G.aux_sym_5190.1
  have d1 := aux_sym_10276.fld_1702 f.aux_sym_9303 f.aux_sym_6730 (aux_sym_10276.hD1 f.aux_sym_9303)
  have aux_sym_4651 := aux_lem_1362 f.aux_sym_3885 (aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885)
  have mv := aux_lem_15474 f G
  rw [← aux_sym_4538] at mv
  obtain ⟨k, aux_sym_7635, aux_sym_4725⟩ := finrank_le_of_trace_lem f G h hs p hY
  refine ⟨k, aux_sym_7635, aux_sym_4725, ?_⟩
  obtain ⟨γ, t', r, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := mv t τ h hs p hY
  obtain ⟨κ, h_step_55954, h_step_31284⟩ := aux_sym_4651 g c c0 R hR hκ hcR
  obtain ⟨a, h_step_25527, cn⟩ := aux_le_lem_2318 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 d1 aux_lem_14256 aux_sym_4651 c0 hR hκ hcR
  have m0 : aux_sym_345 t' ∈ aux_sym_215 (aux_sym_345 t') := Submodule.mem_span_singleton_self _
  have sq : aux_sym_2941 (aux_sym_345 t') := by
    have := congrArg aux_sym_345 aux_sym_3389
    rwa [aux_eq_lem_7101, aux_sym_2869, aux_sym_2869, aux_sym_9508, show aux_sym_345 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : aux_sym_5787 (aux_sym_215 (aux_sym_345 t')) (aux_sym_47 γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [aux_sym_8407.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, aux_sym_9368⟩ := (h_step_31284 _ _ n0).2 _ (Nat.cast_nonneg _) (aux_lem_13629 aux_sym_6691)
  obtain ⟨𝔶, D, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := cn _ _ D _ le_rfl r aux_sym_2778 aux_sym_9215
  have q := ((f.aux_sym_7299 g).2.2 𝔶).2.1
  have aux_sym_1303 : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => aux_sym_619 A ((q A).1 (h_step_28263 _ (aux_lem_26271 aux_sym_7014.2.1 (aux_lem_33201 hA)) fun B hB => by
    rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, aux_sym_619 B ((q B).1 (h_step_28263 _ (aux_lem_26271 n0.2.1 (aux_lem_33201 hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := aux_sym_2634 _ ((f.aux_sym_9303 g).1 _ r.1).2.1 fun A hA => aux_sym_8407.2 A trivial (y2 _ m0 A hA).symm
  have aux_sym_10718 := aux_sym_10276.aux_sym_4670 f.hL2 f.aux_sym_9280 g
  have aux_sym_5959 := ((aux_sym_10718 γ τ).2 M c _ k B hM aux_sym_7635).1
  replace aux_sym_9368 := aux_sym_9368.trans (aux_sym_3620.aux_decl_526 (k := 13) hR (by have := aux_sym_3620.up (k := 13) (le_refl (aux_sym_3620.E 8 R)); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  replace h_step_20990 := h_step_20990.trans (aux_sym_3620.aux_decl_526 (k := 14) hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  replace h_step_14060 := h_step_14060.trans (aux_sym_3620.aux_decl_526 (k := 15) hR (by have := aux_sym_3620.up (k := 15) h_step_25527; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  obtain ⟨aux_sym_5940, s, s0, hs⟩ | ⟨𝔫, -, n1, aux_sym_6544, aux_sym_1186, -⟩ := H _ k N aux_sym_5959 ⟨𝔷, ⟨⟨r.1, aux_sym_7014.2.1, ad⟩, fun A hA B hB => by
    rw [aux_sym_1303 A hA B hB, sub_self]; exact zero_mem _⟩, aux_sym_6603⟩
  · refine aux_sym_3653 f.hL2 γ h ▸ ((aux_sym_10718 γ⁻¹ _).2 M c _ k B hM aux_sym_5959).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (log_le_lem_193 hR aux_sym_4725 h_step_14060))⟩⟩
  · have := aux_sym_1186.trans (((f.aux_sym_2854 g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (aux_sym_6544 hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (aux_sym_1303 x (this hx) y (this hy))

theorem aux_sym_4442 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : aux_sym_3628 g}
    (a3 : aux_sym_7570 𝔩 τ) (r' : AuxNs143 c τ) {D : ℕ} (e : AuxNs313 (aux_sym_212 𝔩) D) (e' : (D : ℝ) ≤ aux_sym_3620.E 17 R)
    (p' : ∀ A ∈ 𝔩, aux_sym_822 τ * toR A = toR A * aux_sym_822 τ) (i j) : |aux_sym_822 τ i j| ≤ aux_sym_3620.E 21 R := by
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885 g c R hR hκ c0 hcR 𝔩 _ D r' ((f.aux_sym_7102 g _).2.1 _ a3).1 e
  obtain ⟨aux_sym_10939, u4⟩ := aux_sym_8753 (single j i 1)
  have aux_sym_5336 := trace_eq_zero_lem_17 (Z := toR _) (fun A hA => by rw [← aux_eq_lem_4133, trace_eq_lem_32, u4 A hA, Rat.cast_zero]) a3.2.2
  have aux_sym_3657 : ∀ a b, |toR (aux_sym_345 (aux_sym_387 u (single j i 1))) a b| ≤ aux_sym_3620.E 12 R * D ^ 2 := fun a b => by
    rw [aux_eq_lem_6066, matrixDef_73, Matrix.map_apply]; rw [show aux_sym_387 u (single j i 1) a b = _ from aux_eq_lem_10370 u (a, b) (j, i)]; exact u1 _ _
  rw [aux_eq_lem_7875, aux_eq_lem_5416, Rat.cast_natCast, show toR (aux_sym_345 (single j i 1)) = single j i 1 by
    ext; simp only [toR, aux_sym_345, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at aux_sym_5336
  refine (card_le_of_trace_lem f.aux_sym_9303 (aux_lem_26271 a3.2.1 (aux_lem_33201 aux_sym_10939)) ⟨r'.1, p' _ aux_sym_10939⟩
    (Nat.one_le_cast.2 e.1) aux_sym_5336 aux_sym_3657).trans (aux_sym_3620.aux_decl_526 (k := 20) hR ?_)
  replace e' := aux_sym_3620.aux_le_lem_10282 (k := 20) e'
  have h_step_31205 := aux_sym_3620.up (k := 20) (le_refl (aux_sym_3620.E 12 R))
  have io := aux_sym_3620.up (k := 20) (aux_sym_3620.aux_sym_1244 hR hκ)
  clear * - e' h_step_31205 io
  generalize aux_sym_3620.E 12 R = x, aux_sym_3620.E 20 R = y, Fintype.card (aux_sym_6975 g) = z at *
  repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373

theorem aux_sym_363 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : aux_sym_3628 g}
    (h : aux_sym_7570 𝔥 τ) (r : AuxNs143 c τ) (aux_sym_10448 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔥) R) : ∃ τ₁, aux_sym_7570 𝔥 τ₁ ∧ ∀ γ : aux_sym_5458 g,
      AuxNs143 c (aux_sym_47 γ.1 τ₁) → ∀ i j, |aux_sym_822 (aux_sym_47 γ.1 τ₁) i j| ≤ aux_sym_3620.E 21 R := by
  have aux_sym_7881 := aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885 g c R hR hκ c0 hcR
  obtain ⟨κ, h_step_39726, aux_sym_4651⟩ := aux_lem_1362 f.aux_sym_3885 (aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885) g c c0 R hR hκ hcR
  obtain ⟨b, h_step_6302, Z⟩ := aux_lem_14256 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  have h_step_31205 := le_refl (aux_sym_3620.E 12 R)
  have n := ((f.aux_sym_7102 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (aux_sym_4651 𝔥 τ n).2 _ (Nat.cast_nonneg _) aux_sym_10448
  replace d' := d'.trans (aux_sym_3620.aux_decl_526 (k := 13) hR (by have := aux_sym_3620.aux_le_lem_6896 13 R; clear * - this h_step_39726; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  obtain ⟨v, v1, v2⟩ := aux_sym_7881 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := aux_decl_162 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_3885 f.aux_sym_4302 f.aux_sym_6505 f.aux_sym_7802 f.aux_sym_9456 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((aux_sym_387 v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ aux_sym_3620.E 15 R := fun i j => by
    rw [aux_sym_387, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (aux_sym_3620.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact aux_sym_3620.aux_decl_526 (k := 14) hR (by clear * - d' h_step_31205 hR hκ; have := aux_sym_3620.up (k := 14) h_step_31205; have := aux_sym_3620.up (k := 14) (aux_sym_3620.aux_sym_3651 hR hκ); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  generalize aux_sym_387 v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (f.aux_sym_2854 g).2.2.2.1 (aux_sym_212 (aux_sym_215 (aux_sym_345 t)))
  have m0 : aux_sym_345 t ∈ aux_sym_215 (aux_sym_345 t) := Submodule.mem_span_singleton_self _
  have a1 : aux_sym_822 τ₁ ∈ aux_sym_4713 𝔥 := sub_add_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ add_mem w.2 h.2.2
  have a2 : aux_sym_7570 (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (aux_eq_lem_7561 f.aux_sym_2854 _ _).ge ⟨a1, (aux_sym_619 _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔷) ((aux_sym_3620.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (aux_sym_3620.E 15 R))).2.2 (aux_sym_215 (aux_sym_345 t)).toSubmodule ⊥ (aux_lem_13629 ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (aux_sym_7014 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (aux_sym_3620.E 15 R + 2 : ℝ) ^ b ≤ aux_sym_3620.E 16 R :=
    aux_sym_3620.aux_decl_526 (k := 15) hR (by clear * - h_step_6302; have := le_refl (aux_sym_3620.E 15 R); have := aux_sym_3620.up (k := 15) h_step_6302; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  have aux_sym_7098 := ((Z _ (Nat.cast_nonneg (aux_sym_3620.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (aux_sym_3620.aux_le_lem_6896 16 R)) aux_sym_10448)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (aux_sym_4651 _ τ₁ ((f.aux_sym_7102 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) aux_sym_7098
  replace e' := e'.trans (aux_sym_3620.aux_decl_526 (k := 16) hR (by clear * - h_step_39726 h_step_6302; have := le_refl (aux_sym_3620.E 16 R); have := aux_sym_3620.up (k := 16) h_step_39726; have := aux_sym_3620.up (k := 16) h_step_6302; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨aux_sym_8407, -, aux_sym_6691⟩ := f.aux_sym_9280 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, aux_sym_4629⟩ := aux_sym_8407 (𝔥 ⊓ 𝔷)
  have a3 := ((aux_sym_6691 _ _ aux_sym_4629).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : aux_sym_345 (0 : AuxNs196 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (aux_lem_10769 f.hL2 aux_sym_4629 (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((aux_sym_7014 A).1 hA.2 _ m0)⟩).2
  exact aux_sym_4442 f c0 hR hκ hcR a3 r' ((aux_sym_6691 _ _ aux_sym_4629).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end aux_sym_9078.aux_sym_7320.T
