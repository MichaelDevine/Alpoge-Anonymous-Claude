module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart35
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart22
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2768

theorem zmod_eventually_lem_12 (w : CombinatoricsGraphNs232 L) {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g

theorem combinatorics_graph_eq_lem_170 (w : CombinatoricsGraphNs232 L) : ConvexMeasureConeNs14 (0 : w.W.M.F) := by
  have h0 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W (fun _ : towerBound => ())) := convex_measure_eq_lem_3042 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.convex_measure_prop_lem_88).2.2 0 _ h0
  rwa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this

theorem artin_galois_prop_lem_1354 (w : CombinatoricsGraphNs232 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, ConvexMeasureConeNs14 (u i)) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact combinatorics_graph_eq_lem_170 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.convex_measure_prop_lem_88).2.1 _ _ (hu a) ih

theorem zmod_eq_lem_214 {m0 sumDef_204 q : ℕ} [NeZero sumDef_204] (hd : m0 ∣ sumDef_204) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod sumDef_204)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem artin_galois_eq_lem_5052 {D : Type} [Fintype D] {m0 M v₁ sumDef_204 q : ℕ} [NeZero sumDef_204] (hA : sumDef_204 = m0 * M * v₁)
    (Y : towerBound → convexMeasureDef_696 D q) :
    IsConvexMeasureEqPred184 (fun o => zmodDef_24 m0 M v₁ sumDef_204 (Y o)) (fun o => IsZmodZmodLePred sumDef_204 (Y o)) := by
  intro o o' h
  have h' : IsZmodZmodLePred sumDef_204 (Y o) = IsZmodZmodLePred sumDef_204 (Y o') := h
  have hd : m0 ∣ sumDef_204 := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [zmodDef_24]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [zmod_eq_lem_214 (sumDef_204 := sumDef_204) hd (Y o j), zmod_eq_lem_214 (sumDef_204 := sumDef_204) hd (Y o' j)]
  exact congrArg (fun t : ZMod sumDef_204 => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end ArtinGaloisNs2768

namespace ArtinGaloisNs2016

theorem artin_galois_prop_lem_3128 (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : CoreArithmeticNs3364}
    (hs : IsArtinGaloisEqPred1792 D a s) (h₁ : IsArtinGaloisEqPred1026 s s₁) (hU : IsLogCardExistsPred8 w s sU)
    (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 s₁ 1 (sumDef_204 α) (D.g.sumDef_520 (D.iA α) (D.artinGaloisDef_970 α)))
    (JB : ∀ α, w.ConvexMeasureNs1206 s D.σ matrix_linear_exists_lem_1364 ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α)))
    (h_step_hyp_10880 : ∀ α, w.ConvexMeasureNs1206 s D.σ (sumDef_204 α) ((D.scheme_eq_lem_284 α).IsSumLtPred4 (D.iA α)))
    (J : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594))
    (α : κ) (Y : towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (hY : MatrixLinearNs1134 Y) :
    dist ((((prop_fld_1008 α).Y (fun o => IsZmodZmodLePred (sumDef_204 α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o)))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)))
      (w.mvpoly_poly_matrix_eq_lem_62 (J α) (fun o => zmodDef_256 w.m0 (D.M α) (Y o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.artin_galois_eq_lem_1964
  have : NeZero w.m0 := artin_galois_eq_lem_1236 D
  obtain ⟨-, -, -, -, -, -, -, -, h_card_lt_hyp⟩ := hs
  obtain ⟨h_mem_hyp_3100, h_ne_zero_hyp_1156, h_ideal_le_hyp_20, h_step_hyp_19634, h_deriv_norm_le_hyp, h_le_hyp_9454, h_step_hyp_28314, h_step_hyp_47854⟩ := h₁
  obtain ⟨h_step_hyp_11780, h_ideal_norm_ideal_hyp_2, h_log_hyp_72, hUY, hUT, h_step_hyp_18396, -, h_le_hyp_15224, h_step_hyp_28822, h_step_hyp_216, h_log_hyp_66⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, h_le_hyp_13716⟩ := h_card_lt_hyp
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW
  have h_le_hyp_13692 : (100 : ℝ) ≤ s.T := s.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ s.T := by linarith
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ s.T := by
    by_cases h : w.artinGaloisDef_1328 ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_hyp_13716
  have h_le_hyp_2972 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  have val_fld_6406 : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ val_fld_5822 (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) h_mem_hyp_3552 a)
  have h_le_hyp_5510 : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.artinGaloisDef_1328 < s.lo := lt_of_le_of_lt h_card_hyp_30 h_le_hyp_5510
  have hm0 : (w.m0 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.val_fld_1710
  have hA : sumDef_204 α = w.m0 * D.M α * D.v₁ := by
    rw [D.prop_fld_952 α]; simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]; ring
  have hq : matrix_linear_exists_lem_1364 = sumDef_204 α * D.v' α := D.prop_fld_516 α
  obtain ⟨h_step_hyp_52902, h_step_hyp_45454, hlt⟩ := convex_measure_iff_lem_102.1 (core_arithmetic_eq_lem_20604 hA hq hY)
  obtain ⟨h_step_hyp_9520, h_step_hyp_31826, h_step_hyp_53502⟩ := (convex_measure_iff_lem_102 (E := fun o => zmodDef_256 w.m0 (D.M α) (Y o))
    (E' := mvpoly_poly_eq_lem_28 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)) (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o)))).1
    (core_arithmetic_eq_lem_10206 hA hq hY)
  obtain ⟨h_step_hyp_52126, -, hct⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31826
  have hAN := (prop_fld_1008 α).toArtinGaloisNs814.coreArithmeticDef_824 _ h_step_hyp_52902
  have hAF := (prop_fld_1008 α).toArtinGaloisNs814.fix _ h_step_hyp_52902
  have hBN := (h_step_hyp_10880 α).toArtinGaloisNs814.coreArithmeticDef_824 _ h_step_hyp_52902
  have core_arithmetic_eq_lem_21894 := (h_step_hyp_10880 α).toArtinGaloisNs814.fix _ h_step_hyp_52902
  have h_eq_hyp_8930 := (w.toExt.convex_measure_prop_lem_88).2.1 _ _ hAN hBN
  have h_eq_hyp_1416 := (Eqv.box (prop_fld_1008 α).eqv (h_step_hyp_10880 α).eqv).polynomial_rings_exists_lem h_step_hyp_52902
  have h_eq_hyp_8062 := convex_measure_eq_lem_6708 (W := w.W) h_step_hyp_45454.1
  have h_eq_hyp_9696 := convex_measure_eq_lem_6708 (W := w.W) h_step_hyp_52126.1
  have h_eq_hyp_9312 := convex_measure_eq_lem_3042 (W := w.W) h_step_hyp_52126.1
  have h_eq_hyp_1398 := h_eq_hyp_9696.mono (ArtinGaloisNs2768.artin_galois_eq_lem_5052 hA Y)
  have h_eq_hyp_1582 := (w.toExt.convex_measure_prop_lem_88).2.1 _ _ h_eq_hyp_8930 h_eq_hyp_9312
  have matrix_linear_eq_lem_13958 := (convex_measure_eq_lem_7626 hlt hAN hBN h_eq_hyp_8930 hAF core_arithmetic_eq_lem_21894 (ArtinGaloisNs2768.zmod_eventually_lem_12 w _) h_eq_hyp_8062).2.2
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at matrix_linear_eq_lem_13958
  have artin_galois_le_lem_2990 := (convex_measure_eq_lem_7626 hlt h_eq_hyp_8930 h_eq_hyp_9312 h_eq_hyp_1582 h_eq_hyp_1416 h_eq_hyp_1398 h_eq_hyp_8062 (ArtinGaloisNs2768.zmod_eventually_lem_12 w _)).2.2
  simp only [convex_measure_eq_lem_2852] at artin_galois_le_lem_2990
  have val_fld_1900 := (ArtinGaloisNs848.artin_galois_eq_lem_9388 w (J α)).polynomial_rings_exists_lem h_step_hyp_9520
  have hMN : ConvexMeasureConeNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J α) fun o => zmodDef_256 w.m0 (D.M α) (Y o)) :=
    ArtinGaloisNs2768.artin_galois_prop_lem_1354 w _ _ fun τ' => (J α τ').toArtinGaloisNs814.coreArithmeticDef_824 _ h_step_hyp_9520
  have h_eq_hyp_3668 := h_eq_hyp_9696.mono (fun o o' h => congrArg Prod.fst h :
    IsConvexMeasureEqPred184 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o))
      (mvpoly_poly_eq_lem_28 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)) (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o))))
  have h_eq_hyp_5864 := h_eq_hyp_8062.mono (fun o o' h => congrArg Prod.snd h :
    IsConvexMeasureEqPred184 (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o))
      (mvpoly_poly_eq_lem_28 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)) (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o))))
  have mvpoly_poly_eq_lem_1066 := (convex_measure_eq_lem_7626 h_step_hyp_53502 hMN (ArtinGaloisNs2768.combinatorics_graph_eq_lem_170 w) (by rwa [convex_measure_eq_lem_2852]) val_fld_1900
    (ArtinGaloisNs2768.zmod_eventually_lem_12 w _) h_eq_hyp_3668 h_eq_hyp_5864).2.2
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at mvpoly_poly_eq_lem_1066
  have hk := core_arithmetic_eq_lem_9128 (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := matrix_linear_exists_lem_1364) hA hq
  have key : ∀ x y : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364, zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) x = zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) x, zmodDef_248 (sumDef_204 α) (D.v' α) x) =
        (zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) y, zmodDef_248 (sumDef_204 α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)) (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o)))
      (fun o => zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have h_step_hyp_37434 : IsConvexMeasureEqPred184 (fun o => zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (mvpoly_poly_eq_lem_28 (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o)) (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (convex_measure_eq_zero_lem_1022 (W := w.W) hct).1, convex_measure_eq_lem_5488 hPR h_step_hyp_37434] at mvpoly_poly_eq_lem_1066
  have h1 := w.artin_galois_le_lem_3574 s h_card_hyp_30 hlo (D.prop_fld_516 α) (JB α) (h_step_hyp_10880 α) Y hY
  have h2 := w.artin_galois_prop_of_card_lem_96 s s₁ sU D.g h_mem_hyp_3100 h_ne_zero_hyp_1156 h_ideal_le_hyp_20 h_step_hyp_19634 h_deriv_norm_le_hyp h_le_hyp_9454 h_step_hyp_28314 h_step_hyp_47854 h_card_hyp_30 hUT.ge h_step_hyp_11780 h_ideal_norm_ideal_hyp_2 h_log_hyp_72 hUY
    h_step_hyp_18396.le h_step_hyp_28822 h_step_hyp_216 (by rw [h_le_hyp_15224, hUT]) h_log_hyp_66 D.σ (D.scheme_eq_lem_284 α) (D.iA α) (D.artinGaloisDef_970 α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [h_step_hyp_18396]; exact (J α 1).hat) (prop_fld_1008 α) (h_step_hyp_10880 α) (J α) Y hY
  refine (dist_triangle _ ((((prop_fld_1008 α).Y fun o => IsZmodZmodLePred (sumDef_204 α) (Y o)) ⊞₂ ((h_step_hyp_10880 α).Y (fun o => IsZmodZmodLePred (sumDef_204 α) (Y o)) ⊞₂
    IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_248 (sumDef_204 α) (D.v' α) (Y o)))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, ← mvpoly_poly_eq_lem_1066]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative
