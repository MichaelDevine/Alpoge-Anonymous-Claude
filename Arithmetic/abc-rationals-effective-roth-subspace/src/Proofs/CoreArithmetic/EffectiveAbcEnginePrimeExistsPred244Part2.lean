import Proofs.PolynomialRings.ExplicitBoundsExpAbsLe
import Proofs.CoreArithmetic.CoreArithmeticNs3364LogLe1218
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart18
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart23
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart19
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364FrameZmodPrime
import Proofs.CoreArithmetic.CoreArithmeticNs3364MvpolyPolyMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart15
import Proofs.CoreArithmetic.CoreArithmeticNs3364FinPlaceLog
import Proofs.WittSubspace.CoreArithmeticNs3364CoreArithmeticLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364ExpLe528Part2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088Part2
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 abs_le_lem_2314)

def IsPrimeExistsPred244 (T : WittSubspaceNs848) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) (𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic2.E.CoprimeLogStruct T Q J q y e →
    ∃ L : CoreArithmeticNs2322.CoreArithmeticNs940 T s m (fun v l => Arithmetic2.artinGaloisDef (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
          (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) ∧
          MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic2.E.IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.IsAbsExistsPred308 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m Q' : ℕ} {𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T))}

theorem core_arithmetic_prop_lem_2982 (K : ExplicitBounds.CoreArithmeticNs3364.CombinatoricsGraphNs514 d T.n) (hK : K.CombinatoricsGraphNs192) (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hsum : (𝒲.map absDef_456).sum ≤ 35 * m ^ 3) :
    IsPrimeExistsPred244 T s m Q' K.J 𝒲 := by
  have hN : K.CombinatoricsGraphNs1010 := hK.core_arithmetic_eq_lem_8706
  obtain ⟨h_coeff_eq_hyp_48, hlen, -⟩ := ExplicitBounds.CoreArithmeticNs3364.core_arithmetic_le_lem_586 (K := K) (core_arithmetic_eq_lem_13522 hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.core_arithmetic_mem_lem_184
    norm_num [h0] at this
  have h_le_hyp_11174 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM combinatorics_graph_ne_zero_lem_98
  have h_exp_hyp_50 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (ExplicitBounds.exp_abs_le_lem_8 combinatorics_graph_ne_zero_lem_98).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_11174) hN.core_arithmetic_le_lem_4924.le))
  obtain ⟨a, haM, h_step_hyp_2592⟩ := hK.core_arithmetic_eq_zero_of_exp_abs_lem_2 h_coeff_eq_hyp_48 (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM h_exp_hyp_50
  refine ⟨a.q, a.q.2, haM, (hN.contNormDef a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ExplicitBounds.CoreArithmeticNs3364.core_arithmetic_eq_zero_lem_228 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.core_arithmetic_exists_lem_242 hK h_coeff_eq_hyp_48
  obtain ⟨L, hL⟩ := V.core_arithmetic_eq_lem_7940 T s m Q' y e hK (core_arithmetic_eq_lem_13522 hT) hQ hQ' hy fun r hr =>
    h_step_hyp_2592 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨coreArithmeticDef_514 L, ?_⟩
  let g : CoreArithmeticNs2322.ArtinGaloisNs1958 T → G.CoreArithmeticModNs T.dep (T.ι → ℤ) :=
    G.CoreArithmeticModNs.map fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T => ExplicitBounds.CoreArithmeticNs3364.mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v.1
  have h_step_hyp_7150 : ∀ x ∈ 𝒲.map (·.map g), x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q := fun i => a.IsCoreArithmeticEqPred2242 (g i)) (fun i hi => (ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have log_height_finrank_log_le_lem_8 : ((𝒲.map (·.map g)).map absDef_456).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, abs_le_lem_2314, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_hyp_48220, h_eq_hyp_1520, h_eq_hyp_5400, E, hE, h_step_hyp_26672⟩ :=
    V.abs_zmod_mem_of_exp_lem hN h_coeff_eq_hyp_48 (𝒲.map (·.map g)) M h_step_hyp_7150 log_height_finrank_log_le_lem_8 hM h_exp_hyp_50
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => h_eq_hyp_1520 (Subtype.ext hq.symm)
  have hσ := hN.core_arithmetic_le_lem_5518
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.prime_eq_fld P, K.coreArithmeticDef_1074,
    ExplicitBounds.CoreArithmeticNs3364.absZmodZmodDef_8 a.q a.val_fld_5054 0 E, ?_, ?_,
    ExplicitBounds.CoreArithmeticNs3364.combinatorics_graph_eq_of_zmod_lem_92 a.val_fld_5054 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact h_eq_hyp_1520 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact h_eq_hyp_5400 hd
  · rw [hN.core_arithmetic_le_lem_5996]
    exact K.level.isExact P h_step_hyp_48220
  · have h2 : 100 * (K.Q : ℝ) ≤ K.coreArithmeticDef_152 := by
      simpa using (hN.core_arithmetic_le_lem_3370 (i := 1) (j := 60) (by norm_num)).trans hN.prop_fld_492
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_le_hyp_11174
    linarith [hσ.1, hN.core_arithmetic_le_lem_6550]
  · calc K.coreArithmeticDef_1074 ^ 3 ≤ K.coreArithmeticDef_152 ^ 3 :=
          pow_le_pow_left₀ hN.core_arithmetic_le_lem_4260.le (by linarith [hσ.2, hN.core_arithmetic_le_lem_2562]) 3
      _ ≤ _ := (hN.contNormDef P h_step_hyp_48220).1
  · intro y' hy' x hx
    have deriv_coeff_nat_deg_le_lem_6 : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.matrix_linear_exists_lem T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (ExplicitBounds.CoreArithmeticNs3364.absZmodZmodDef_8 a.q a.val_fld_5054 0 E) =
          ExplicitBounds.CoreArithmeticNs3364.absZmodZmodDef_8 a.q a.val_fld_5054 (ExplicitBounds.CoreArithmeticNs3364.mvpolyPolyMvpolyDef_170 a.q a.val_fld_5054 y e v) E :=
      fun v => ExplicitBounds.CoreArithmeticNs3364.combinatorics_graph_eq_of_zmod_lem_132 a.val_fld_5054 _ E hunit _ fun l =>
        deriv_coeff_nat_deg_le_lem_6 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_eq_hyp_6570 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_le_hyp_12986 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.core_arithmetic_le_lem_914 4) (by positivity), h_eq_hyp_6570]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_12986 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (h_step_hyp_26672 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.coreArithmeticDef_2120 i.y i.s i.t (i.β * K.coreArithmeticDef_1074) P E) =
        (x.map (G.CoreArithmeticModNs.map fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.primeZmodDef_38 (K.level.prime_eq_fld P) (ExplicitBounds.CoreArithmeticNs3364.absZmodZmodDef_8 a.q a.val_fld_5054 0 E) K.coreArithmeticDef_1074) := by
      rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.prime_eq_fld P F (G.wt T.dep i.s i.t)).step (i.β * K.coreArithmeticDef_1074))
        (hfr i.y.1).symm
    rw [abs_le_lem_2314] at hb
    have hL' : ConvexMeasureNs2062.val (x.eval (coreArithmeticDef_514 L).val) =
        ConvexMeasureNs2062.val ((x.map g).eval V.matrixDef_172) := hL x
    rwa [hL', ← h2]

theorem core_arithmetic_prop_lem_1488 {S : ExplicitBounds.CoreArithmeticNs1672 d T.n} {b C : ℕ} {J t : ℝ} (pre : ExplicitBounds.CoreArithmeticNs3364.CoreArithmeticNs490 S b C J t (100 * m ^ 3))
    (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    (hsum : (𝒲.map absDef_456).sum ≤ 35 * m ^ 3) : IsPrimeExistsPred244 T s m Q' J 𝒲 :=
  core_arithmetic_prop_lem_2982 (ExplicitBounds.CoreArithmeticNs3364.coreArithmeticDef_2792 S b J t (100 * m ^ 3))
    ⟨pre.core_arithmetic_eq_lem_8706, pre.core_arithmetic_prop_lem_2318, pre.witt_subspace_prop_lem_460, pre.combinatorics_graph_prop_lem_1380⟩
    hT rfl tol hw hsum

end Arithmetic2.EffectiveAbcEngine
