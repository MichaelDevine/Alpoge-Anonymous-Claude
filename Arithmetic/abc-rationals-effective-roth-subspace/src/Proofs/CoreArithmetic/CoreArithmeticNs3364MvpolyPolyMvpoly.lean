import Proofs.CoreArithmetic.CoreArithmeticNs3364LawsCardStruct94
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart20
import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CombinatoricsGraphIff

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2 Arithmetic2.E
open Arithmetic2.G (WittSubspaceNs122)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_exists_lem_324)

def mvpolyPolyMvpolyDef_170 {ι V : Type} (q : ℕ) (CombinatoricsGraphNs978 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (CombinatoricsGraphNs978 l - e v l)

private theorem core_arithmetic_le_of_abs_lem_56 {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem core_arithmetic_le_lem_586 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : Arithmetic2.WittSubspaceNs848} {K : CombinatoricsGraphNs514 d
    T.n}
    {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hyp : CoreArithmeticNs1428.CoreArithmeticNs400 T s m) (hQ : K.Q = 100 * m ^ 3) :
    CardStruct94 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.val_fld_320.card
  have hm : 0 < m := hk.2.2.trans_le hyp.mvpoly_poly_le_lem_180
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have h_log_le_hyp_818 : T.k ≤ K.Q := hyp.mvpoly_poly_le_lem_180.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.val_fld_320.dep, hyp.artin_galois_le_lem_3774, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (WittSubspaceNs122 T.dep) ≤ Fintype.card T.ι * T.n :=
          CoreArithmeticNs1428.card_le_lem_664 T.dep T.n fun l => (hyp.val_fld_320.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.mvpoly_poly_le_lem_180) (hk.2.1.trans hyp.mvpoly_poly_le_lem_180)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => absDef_456 (r.K T.o)).sum :=
          core_arithmetic_le_of_abs_lem_56 _ _ fun r _ => abs_exists_lem_324 _
      _ ≤ T.k := hyp.val_fld_320.size
      _ ≤ K.Q := h_log_le_hyp_818
  · have h_eq_hyp_6812 := hyp.val_fld_320.rule r hr
    have hK := h_eq_hyp_6812.2.1
    unfold WittSubspaceNs74.K at hK
    rw [ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem] at hK
    have hc : (CoreArithmeticNs2806.c r.ω r.γ : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k :=
      ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).1 hK.1).1
    have hS : (CoreArithmeticNs2806.t r.z r.T r.θ : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k :=
      (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).1 (by simpa only [WittSubspaceNs74.S] using h_eq_hyp_6812.1)
    simp only [CoreArithmeticNs2806.ConvexMeasureSitesNs2] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_step_hyp_14294 := h_eq_hyp_6812.2.2 f hf
    have ht : (CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic2.CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k :=
      ((CoreArithmeticNs1428.combinatorics_graph_eq_lem_2786 T hyp.val_fld_320 r hr).2 f hf).2
    simp only [CoreArithmeticNs2806.ConvexMeasureSitesNs2] at ht
    have h_le_hyp_9964 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_log_le_hyp_818
    refine ⟨h_step_hyp_14294.1, mul_nonneg h_step_hyp_14294.2 s.convex_measure_le_lem_744.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.exp_le_lem_612 h_step_hyp_14294.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem core_arithmetic_eq_zero_lem_228 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : Arithmetic2.WittSubspaceNs848) {K : CombinatoricsGraphNs514 d T.n}
    (a : CoreArithmeticLawsNs2 K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.CombinatoricsGraphNs1010) (hQ' : K.Q ^ 12 ≤ Q') (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.val_fld_5054 l) ∧ (∀ v, a.MatrixLinearNs106 (mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v)) ∧
      mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e T.o = 0 ∧
      ∀ v ∈ T.small, IsExpAbsExistsPred14 K a.q a.val_fld_5054 (mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have polynomial_rings_eq_lem_1442 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have h_lt_hyp_2238 : (0 : ℝ) < Q' := (h.core_arithmetic_le_lem_914 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : Arithmetic2.artinGaloisDef (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ h_lt_hyp_2238]
      linarith [(core_arithmetic_eq_lem_15176.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_914 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (Arithmetic2.artinGaloisDef (y v l)) := by
          rw [Arithmetic2.artinGaloisDef, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log polynomial_rings_eq_lem_1442]
  have he : ∀ v l, e v l ≤ a.val_fld_5054 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (core_arithmetic_eq_lem_15176.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.val_fld_5054 l * Real.log q := (a.log_le_fld_40 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.core_arithmetic_le_lem_4924.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.val_fld_5054 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [mvpolyPolyMvpolyDef_170, core_arithmetic_eq_lem_15176.zero], fun v hs => ?_⟩
  · calc |((mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.val_fld_5054 l - e v l) := by
          simp [mvpolyPolyMvpolyDef_170, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.val_fld_5054 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.val_fld_5054 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := core_arithmetic_eq_lem_15176.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [mvpolyPolyMvpolyDef_170, h0]⟩

end ExplicitBounds.CoreArithmeticNs3364
