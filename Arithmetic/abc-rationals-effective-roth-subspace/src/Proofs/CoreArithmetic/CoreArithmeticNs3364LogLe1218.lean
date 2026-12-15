import Proofs.CoreArithmetic.CoreArithmeticNs3364MvpolyPolyMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart14
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart17
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart23

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem log_le_lem_1218 (x : ℤ) : Arithmetic2.artinGaloisDef x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic2.artinGaloisDef]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic2.artinGaloisDef, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem core_arithmetic_le_of_abs_sum_lem {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← core_arithmetic_le_of_abs_sum_lem F l]
    simp

private theorem core_arithmetic_le_lem_3986 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n} {m : ℕ}
    (h : K.CombinatoricsGraphNs1010) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.mvpolyPolyFinrankDef 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.coreArithmeticDef_1074 * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.coreArithmeticDef_1074 * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.prop_fld_278
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.core_arithmetic_le_lem_5518.1
  have val_fld_4140 := h.core_arithmetic_le_lem_2964
  have matrix_eq_zero_lem_168 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.core_arithmetic_le_lem_3370 (by norm_num : 2 < 60)).trans h.combinatorics_graph_le_lem_480
  have h_eq_hyp_6570 : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have h_lt_hyp_1466 := h.core_arithmetic_le_lem_4924
  have h_le_hyp_6006 : 57 / 100 * (K.coreArithmeticDef_152 * K.J) ≤ K.coreArithmeticDef_1074 * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ h_lt_hyp_1466.le
  rw [h_eq_hyp_6570] at matrix_eq_zero_lem_168
  rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796, h_eq_hyp_6570, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.coreArithmeticDef_152 / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.coreArithmeticDef_152 * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem sum_le_lem_1330 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_eq_hyp_2736 E ε : ℝ}
    (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J) (core_arithmetic_eq_lem_23628 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_eq_hyp_2736 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ matrix_eq_zero_lem_168
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at core_arithmetic_eq_lem_23628
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem CoreArithmeticLawsNs2.CoreArithmeticNs64.core_arithmetic_eq_lem_7940 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : Arithmetic2.WittSubspaceNs848)
    {K : CombinatoricsGraphNs514 d T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ} (V : a.CoreArithmeticNs64) (s :
        MatrixLinearNs1650.CoreArithmeticNs3364)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.CombinatoricsGraphNs192)
    (hyp : CoreArithmeticNs1428.CoreArithmeticNs400 T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) (h_step_hyp_2592 : ∀ r ∈ T.rules, a.IsLogExistsPred40 r.ω) :
    ∃ L : CoreArithmeticNs1428.CoreArithmeticNs910 T s m (fun v l => Arithmetic2.artinGaloisDef (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs1428.CoreArithmeticNs1098 T), ConvexMeasureNs2062.val (x.eval L.value) =
        ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : CoreArithmeticNs1428.CoreArithmeticStruct68 T =>
          mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v.1)).eval V.matrixDef_172) := by
  have hU := h.core_arithmetic_eq_lem_8706
  obtain ⟨hs, -, h_mem_hyp_1694⟩ := core_arithmetic_le_lem_586 (K := K) hyp hQ
  obtain ⟨-, hadm, hz, h_step_hyp_47216⟩ := core_arithmetic_eq_zero_lem_228 T a Q' y e hU hQ' core_arithmetic_eq_lem_15176
  obtain ⟨h_sum_hyp_8, h_le_hyp_3338⟩ := core_arithmetic_le_lem_3986 hU hQ
  have hc : 0 < K.coreArithmeticDef_1074 * K.J := mul_pos hU.core_arithmetic_le_lem_4260 hU.core_arithmetic_le_lem_4924
  have hε : 0 ≤ K.mvpolyPolyFinrankDef 2 * K.J := mul_nonneg (hU.core_arithmetic_le_lem_6698 2).le hU.core_arithmetic_le_lem_4924.le
  set core_arithmetic_eq_lem_4396 : CoreArithmeticNs1428.CoreArithmeticNs1098 T → G.CoreArithmeticModNs T.dep (T.ι → ℤ) :=
    G.CoreArithmeticModNs.map fun v : CoreArithmeticNs1428.CoreArithmeticStruct68 T => mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e)
  have matrix_linear_exists_lem_288 : ∀ o, a.MatrixLinearNs106 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have h_step_hyp_38392 : ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs1428.CoreArithmeticNs1098 T), A.ConvexMeasureNs104 (x.eval
      fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b)) := by
    intro x
    induction x with
    | atom b => exact MatrixLinearNs110.convex_measure_mem_lem_258 _ ((V.prop_fld_796 _ _).2 _)
    | sup x x' ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_6516 ih ih'
    | inf x x' ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_690 ih ih'
  have h_step_hyp_7150 : ∀ {b}, CoreArithmeticNs1428.CoreArithmeticNs1098.MatrixLinearNs106 T m b → a.IsCoreArithmeticEqPred2242 (core_arithmetic_eq_lem_4396 b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have h_step_hyp_5814 : ∀ {x : ArtinGaloisJoinNs (CoreArithmeticNs1428.CoreArithmeticNs1098 T)}, x.CoreArithmeticNs186 (CoreArithmeticNs1428.CoreArithmeticNs1098.MatrixLinearNs106 T m)
      → (x.map core_arithmetic_eq_lem_4396).CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242 :=
    fun hx => ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q' := a.IsCoreArithmeticEqPred2242) (g := fun b => ArtinGaloisJoinNs.atom (core_arithmetic_eq_lem_4396 b)) (fun _ hb => h_step_hyp_7150 hb) hx
  have witt_subspace_eq_zero_lem_174 : ∀ s t β, core_arithmetic_eq_lem_4396 ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.CoreArithmeticModNs.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.CoreArithmeticModNs T.dep (T.ι → ℤ))) hz
  have matrix_linear_eq_lem_5150 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.coreArithmeticDef_1074 := fun r hr f hf =>
    mul_nonneg ((h_mem_hyp_1694 r hr).2 f hf).2.1 hU.core_arithmetic_le_lem_4260.le
  have h_dvd_hyp_104 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b)
    slope := fun o S => a.logPrimeDef_4 (pt o) S / (K.coreArithmeticDef_1074 * K.J)
    val_fld_2466 := fun S S' => CoreArithmeticNs2618.logPrimeDef_6 A a.q S S' / (K.coreArithmeticDef_1074 * K.J)
    val_fld_788 := fun r f S S' =>
      CoreArithmeticNs2860.logSumDef_28 A (y r.z f.ϖ).natAbs (f.g * s.N * K.coreArithmeticDef_1074) S S' /
          (K.coreArithmeticDef_1074 * K.J)
    prop_fld_632 :=
        fun x x' => div_nonneg (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.val_fld_5808 A d a.q a.Λ _ _ (h_step_hyp_38392 x)
          (h_step_hyp_38392 x')).1 hc.le
    prop_fld_1852 := fun r hr f hf S S' => by
      have h1 := (CoreArithmeticNs2860.core_arithmetic_eq_lem_17328.1 A (y r.z f.ϖ).natAbs _ S S' (matrix_linear_eq_lem_5150 r hr f hf)).2
      rw [div_le_iff₀ hc, log_le_lem_1218]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.core_arithmetic_le_lem_4924.ne']
    prop_fld_1004 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (CoreArithmeticNs2860.core_arithmetic_eq_lem_17328.2.1 A _ _ S S' S'' (matrix_linear_eq_lem_5150 r hr f hf))
          hc.le
    prop_fld_1840 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.logSumDef_28 A d a.q _ _ (h_step_hyp_38392 x)
          (h_step_hyp_38392 x')).2.1 _ _ S
        (matrix_linear_eq_lem_5150 r hr f hf) (h_dvd_hyp_104 r hr f hf)).1 hc.le
    prop_fld_924 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.logSumDef_28 A d a.q _ _ (h_step_hyp_38392 x)
          (h_step_hyp_38392 x')).2.1 _ _ S
        (matrix_linear_eq_lem_5150 r hr f hf) (h_dvd_hyp_104 r hr f hf)).2 hc.le
    artin_galois_le_lem_590 := fun o x hx hw => by
      have h1 := V.core_arithmetic_le_lem_246 hU hs (pt o) (x.map core_arithmetic_eq_lem_4396) (matrix_linear_exists_lem_288 o) (h_step_hyp_5814 hx)
        (by rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]; omega)
      rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    prop_fld_1362 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.val_fld_5808 A d a.q (a.move (pt o) • a.Λ) _ _ (h_step_hyp_38392 x) (h_step_hyp_38392
            x')).2 hc.le
      have h4 : 4 / (K.coreArithmeticDef_1074 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 h_le_hyp_3338
      simp only [add_div] at h1
      simp only [CoreArithmeticLawsNs2.logPrimeDef_4]
      linarith
    prop_fld_1258 := fun o b hb hf => by
      have h_mem_hyp_3830 : (core_arithmetic_eq_lem_4396 b).y = pt o ∨ ((core_arithmetic_eq_lem_4396 b).y = 0 ∧ (core_arithmetic_eq_lem_4396 b).s ≤ (core_arithmetic_eq_lem_4396 b).t) ∨
          (pt o = 0 ∧ IsExpAbsExistsPred14 K a.q a.val_fld_5054 (core_arithmetic_eq_lem_4396 b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, h_step_hyp_47216 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ CoreArithmeticNs1428.CoreArithmeticNs1098.ArtinGaloisNs22 T b) with h1 | ⟨h0, hst⟩
          · left
            change mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.core_arithmetic_le_lem_5146 hU hs (pt o) (core_arithmetic_eq_lem_4396 b) (matrix_linear_exists_lem_288 o) (h_step_hyp_7150 hb) h_mem_hyp_3830
      rw [le_div_iff₀ hc]
      linarith
    prop_fld_1380 := fun r hr f hf => by
      obtain ⟨h_lin_indep_not_hyp, hg0, h_step_hyp_18892⟩ := (h_mem_hyp_1694 r hr).2 f hf
      have hpos := ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).1 f hf).1
      have h1 := V.log_le_lem_1318 h hs (mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.absDef T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) h_lin_indep_not_hyp
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 h_step_hyp_18892
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : core_arithmetic_eq_lem_4396 (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : CoreArithmeticNs1428.CoreArithmeticStruct68 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.absDef T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e T.o,
          fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.absDef T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.CoreArithmeticModNs T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ h_eq_hyp_4572 => by
      obtain ⟨hω, -⟩ := h_mem_hyp_1694 r hr
      have hw' : absDef_456 (x.map core_arithmetic_eq_lem_4396) + absDef_456 (x'.map core_arithmetic_eq_lem_4396) ≤ K.Q := by
        rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]
        omega
      have h_step_hyp_56646 : ∀ l, r.ω l ≠ T.τ l → mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e r.z l = 0 :=
          fun l hl => by
        rcases core_arithmetic_eq_lem_15176.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [mvpolyPolyMvpolyDef_170, h0, zero_mul]
      have hL := V.core_arithmetic_prop_of_prime_lem_52 hU hs (mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e r.z) r.ω (r.γ * s.N)
          (x.map core_arithmetic_eq_lem_4396)
        (x'.map core_arithmetic_eq_lem_4396) (hadm r.z) (h_step_hyp_2592 r hr) hω h_step_hyp_56646 (h_step_hyp_5814 hx) (h_step_hyp_5814 hx') hw'
        (fun β => by rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← witt_subspace_eq_zero_lem_174]; exact hβ β)
        (by rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← witt_subspace_eq_zero_lem_174]; exact h_eq_hyp_4572)
      rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have h_eq_hyp_6708 := (core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_eq_hyp_6708 i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_eq_hyp_6708 j i j.2 i.2 h1))
      have core_arithmetic_eq_lem_23628 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.logSumDef_28 A d a.q _ _ (h_step_hyp_38392 x) (h_step_hyp_38392 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.coreArithmeticDef_1074)
        (fun i => matrix_linear_eq_lem_5150 r hr _ (List.getElem_mem i.2)) (fun i => h_dvd_hyp_104 r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← log_le_lem_1218] at core_arithmetic_eq_lem_23628
      have key := sum_le_lem_1330 (κ := Fin r.pl.length)
          (fun i => Arithmetic2.artinGaloisDef (y r.z r.pl[i].ϖ))
        (fun i => CoreArithmeticNs2860.logSumDef_28 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.coreArithmeticDef_1074)
          (x.eval fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b)) (x'.eval fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b)))
        (fun i => r.pl[i].g * s.N) hU.core_arithmetic_le_lem_4260 hU.core_arithmetic_le_lem_4924
        (R := ConvexMeasureNs2062.rel (x.eval fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b))
          (x'.eval fun b => V.matrixDef_172 (core_arithmetic_eq_lem_4396 b)))
        core_arithmetic_eq_lem_23628 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [h_sum_hyp_8, hε])
      rw [← core_arithmetic_le_of_abs_sum_lem, ← core_arithmetic_le_of_abs_sum_lem]
      exact key }, fun x => congrArg ConvexMeasureNs2062.val (ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12 V.matrixDef_172 core_arithmetic_eq_lem_4396 x).symm⟩

end ExplicitBounds.CoreArithmeticNs3364
