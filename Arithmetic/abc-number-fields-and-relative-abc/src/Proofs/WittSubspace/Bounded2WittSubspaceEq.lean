import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_le_lem_2314)

namespace WittSubspaceNs478

theorem witt_subspace_eq_lem_1138 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : ArtinGaloisJoinNs α} (hx : x.CoreArithmeticNs186 q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem witt_subspace_eq_of_prime_lem_34 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (coeff_ne_zero_of_val_lem : q ≠ p) :
    IsUnit ((q : ℕ) : WittSubspaceNs46 p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p q).1 h
  exact coeff_ne_zero_of_val_lem ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end WittSubspaceNs478

open WittSubspaceNs478 in
theorem witt_subspace_eq_lem_620 : IsCoreArithmeticEqPred100 := by
  intro val_fld_6580 val_fld_4702 val_fld_4408 h_step_hyp_37960 val_fld_408 val_fld_2090 val_fld_5162 congruence
    liouville reduction val_fld_3388 A T K s m Q' hK hT h_step_hyp_19804 hQ hQ' M hM combinatorics_graph_ne_zero_lem_98
  have hN : K.CoreArithmeticNs1444 := hK.num
  obtain ⟨h_coeff_eq_hyp_48, hlen, hcard, -, coreArithmeticDef_680, h_eq_hyp_3328, h_step_hyp_19680, h_step_hyp_17230⟩ := val_fld_6580 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.core_arithmetic_mem_lem_184
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_le_hyp_11174 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have h_step_hyp_5328 : logNorm M ≤ K.Q * K.J :=
    combinatorics_graph_ne_zero_lem_98.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_11174) hN.core_arithmetic_le_lem_4924.le)
  obtain ⟨a, haM, h_step_hyp_2592⟩ := h_step_hyp_37960 K T.dep T.τ hK h_coeff_eq_hyp_48 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_step_hyp_5328
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := val_fld_4702 T a Q' M coreArithmeticDef_680 y e hK hQ' h_eq_hyp_3328 hcard hy
  obtain ⟨V⟩ := val_fld_408 a hK h_coeff_eq_hyp_48
  have polynomial_rings_eq_lem_5442 : ∀ r ∈ T.rules, r.z ∈ coreArithmeticDef_680 ∧ a.IsLogExistsPred52 r.ω := fun r hr =>
    ⟨h_step_hyp_19680 r hr, h_step_hyp_2592 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := val_fld_3388 T a V s m Q' M m₀ coreArithmeticDef_680 y e c hN hT h_step_hyp_19804 hQ hM haM hy polynomial_rings_eq_lem_5442 hc
    (val_fld_2090 a hN h_coeff_eq_hyp_48 V) (val_fld_5162 a hN h_coeff_eq_hyp_48 V) (congruence a hN h_coeff_eq_hyp_48 V) (liouville a hN h_coeff_eq_hyp_48 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := Arithmetic2.E.CoreArithmeticNs3364.core_arithmetic_prop_lem_3032.IsCombinatoricsGraphIffPred16 T s m hT
  let g : E.CoreArithmeticNs2322.ArtinGaloisNs1958 T → G.CoreArithmeticModNs T.dep (T.ι → K.C → ℤ) :=
    G.CoreArithmeticModNs.map fun v : E.CoreArithmeticNs2322.ArtinGaloisNs1088 T => c v.1
  have h_step_hyp_7150 : ∀ x ∈ (E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).map (fun x => x.map g), x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q := fun i => a.ConvexMeasureSitesNs2 (g i)) (fun i hi => (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_finrank_log_le_lem_8 : (((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).map fun x => x.map g).map absDef_456).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (absDef_456 ∘ fun x : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T) => x.map g) = absDef_456 :=
      funext fun x => abs_le_lem_2314 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400, h_step_hyp_1450, E', h_exp_le_hyp_114, h_step_hyp_26672⟩ :=
    reduction a hN h_coeff_eq_hyp_48 V ((E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s).map fun x => x.map g) M h_step_hyp_7150 log_height_finrank_log_le_lem_8 hM h_step_hyp_5328 m₀ hc.ne.1
      hc.ne.2
  have h_eq_hyp_3954 : IsUnit (((a.q : ℕ) : ℕ) : WittSubspaceNs46 P.1) :=
    witt_subspace_eq_of_prime_lem_34 a.q.2 fun h => h_eq_hyp_1520 (Subtype.ext h.symm)
  obtain ⟨w, h_step_hyp_40286, zmodDef_48⟩ :=
    val_fld_4408 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : WittSubspaceNs46 P.1) ^ a.CombinatoricsGraphNs978 l) h_step_hyp_48220 h_exp_le_hyp_114 fun l =>
      h_step_hyp_1450.mul (h_eq_hyp_3954.pow _)
  have hσ := hN.core_arithmetic_le_lem_5902
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.tensor_liouville_le_lem_2 P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, MatrixLinearNs1586 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => h_eq_hyp_1520 (Subtype.ext h), h_eq_hyp_5400,
    ?_, h_exp_le_hyp_114, h_step_hyp_40286, ?_, ?_, ?_⟩
  · rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6066]
    exact K.S.cont P h_step_hyp_48220
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_le_hyp_11174
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.witt_subspace_le_of_submodule_lem_4 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.convex_measure_le_lem_2478
    linarith [hσ.1, hN.core_arithmetic_le_lem_6550]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.combinatorics_graph_le_lem_2554.le (by linarith [hσ.2, hN.tendsto_eventually_lem_46]) 3
      _ ≤ _ := (hN.coreArithmeticDef_804 P h_step_hyp_48220).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ coreArithmeticDef_680, ∀ l, P.2 m₀ * ((a.q : ℕ) : WittSubspaceNs46 P.1) ^ a.CombinatoricsGraphNs978 l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v core_arithmetic_eq_lem_15176 l
      rw [hc.val v core_arithmetic_eq_lem_15176 l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_eq_hyp_6570 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_le_hyp_12986 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.core_arithmetic_le_lem_4584 4) (by positivity), h_eq_hyp_6570]
      have matrix_linear_eq_lem_662 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [matrix_linear_eq_lem_662]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_12986 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := h_step_hyp_26672 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [abs_le_lem_2314] at h1
    have h2 : (x.map g).eval (fun i => abs_sum_eq_lem_10 K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.CoreArithmeticModNs.map fun v : E.CoreArithmeticNs2322.ArtinGaloisNs1088 T => y' v.1)).eval
          (matrixDef_172 (K.S.ξ P.1) E' w K.sig) := by
      rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12]
      exact witt_subspace_eq_lem_1138 (h_step_hyp_17230 x hx) fun i hi => (zmodDef_48 (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
