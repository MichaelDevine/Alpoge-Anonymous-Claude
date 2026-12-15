import Proofs.WittSubspace.OneMvpolyPoly276
import Proofs.WittSubspace.OneDegreesWittSubspaceDegrees
import Proofs.WittSubspace.OneWittEq96
import Proofs.WittSubspace.WittSubspaceNs1056WittTeichmullerMvpoly
import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs1056Prime130
import Proofs.WittSubspace.WittSubspaceNs1056MiscWittSubspaceEq

noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86 primeDef_202)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs228

section CoreArithmeticNs2644

theorem abelian_heights_le_lem_226 {r : ℕ} (f : WittSubspaceNs76 r) (s l m : ℕ) (hg : 0 < f.wittSubspaceDef_534 s l m) :
    (f.wittSubspaceDef_534 s l m : ℝ) ≤ (MatrixLinearNs1090 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold WittSubspaceNs76.wittSubspaceDef_534 at hg ⊢
  have h1 : f.e + m + 1 ≤ MatrixLinearNs1090 m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem submodule_prime_abs_le_lem {r : ℕ} (hr : 1 ≤ r) (f : WittSubspaceNs76 r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [WittSubspaceNs76.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [WittSubspaceNs76.e, Option.elim]
    exact ⟨by omega, i.2⟩

end CoreArithmeticNs2644

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem matrix_linear_mem_of_submodule_lem_122 {I : Submodule (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) (wittPrimeDef_22 ι m))} {a b : ℝ} {x H : CoreArithmeticNs16 (AlgClosureLoc6 p) (wittPrimeDef_22 ι m)}
    (hx : x ∈ I * IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 a) (hH : H ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 b) :
    H * x ∈ I * IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact witt_subspace_mem_lem_190 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem mvpoly_poly_eq_lem_694 (y : ι) (C : ℕ) :
    mvpolyPolySubmoduleDef_26 p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) (X y) ^ C := by
  simp [mvpolyPolySubmoduleDef_26, map_pow]

theorem witt_subspace_eq_lem_2702 (y : ι) :
    IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) (X y) = (threeSiteGhzOrWittVar p (wittPrimeDef_22 ι m) (AlgClosureLoc6 p) y).coeff 0 ^ p ^ m := by
  simp [IsPolynomialRingsExistsPred102, wittPrimeDef_22]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem witt_subspace_eq_lem_110 {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem witt_subspace_eq_of_weighted_homog_lem (hr : 1 ≤ r) (f : WittSubspaceNs76 r) (hk : 4 * (r ^ 2 + 2) * wittSubspaceDef_902 s l m + 1 ≤ k)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ IsWittSubmoduleWittLePred2 p (AlgClosureLoc6 p) m (fun j => (matrix_linear_exists_of_poly_lem j : WittSubspaceNs46 p)) (r ^ 2) l (MatrixLinearNs1090 m) s)
    (hhom : P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀) :
    ArtinGaloisNs134 p (m + 1) k WittSubspaceNs76.mvpolyPolyAbsDef_2 (mvpolyPolyIdealDef r) (X (.inr (f, 2)) ^ wittSubspaceDef_902 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.wittSubspaceDef_534 s l m) (fun _ => f.wittSubspaceDef_534 s l m * f.mvpolyPolyIdealDef 0) Finset.univ
      (IsCoeffNatDegTotDegLePred s l m + wittSubspaceDef_902 s l m * f.mvpolyPolyIdealDef 2)
      (ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (fun i => threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (AlgClosureLoc6 p) (.inl i)) P) := by
  classical
  haveI : CharP (AlgClosureLoc6 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, matrix_linear_eq_lem_4016⟩ := submodule_prime_abs_le_lem hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [ArtinGaloisNs134, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (IsCoeffNatDegTotDegLePred s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((MatrixLinearNs1090 m : ℝ) * ((l : ℝ) + s))) = (IsCoeffNatDegTotDegLePred s l m : ℝ) := by
      unfold IsCoeffNatDegTotDegLePred
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ wittSubmoduleWittDef p (AlgClosureLoc6 p) m (matrix_linear_exists_of_poly_lem f.1 : WittSubspaceNs46 p) f.e
      ((MatrixLinearNs1090 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 matrix_linear_eq_lem_4016
  obtain ⟨h_eq_hyp_998, h_step_hyp_56208⟩ := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056.WittSubspaceMiscNs.witt_subspace_ne_zero_of_weighted_homog_lem hhom
  have hN : N₀ ≤ p ^ m * IsCoeffNatDegTotDegLePred s l m := h_step_hyp_56208 _ hP0 hPdeg
  have hW := Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.witt_subspace_eq_lem_1310
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := convex_measure_eq_of_tendsto_log_lem (K := AlgClosureLoc6 p) (ι := CoreArithmeticNs2806 r) (m := m) Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.polynomial_rings_eq_lem_120
    (threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2)))
  set c := (threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 2))).coeff 0 ^ (m + 1) with h_step_hyp_53444
  set θ : WittVector p (AlgClosureLoc6 p) := (matrix_linear_exists_of_poly_lem f.1 : WittSubspaceNs46 p) with hθ
  set L := WittVector.teichmuller p c * threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inl 0) with h_log_abs_hyp_20
  set U := threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 1)) * w with h_step_hyp_7584
  set x : ArtinGaloisNs1088 p (Fin 2) (ConvexMeasureNs280 p (m + 1) (CoreArithmeticNs2806 r)) :=
    ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (.inr (f, 0)) ^ f.e * U] with h_step_hyp_6264
  set e : ArtinGaloisNs1088 p (Fin 2) (ConvexMeasureNs280 p (m + 1) (CoreArithmeticNs2806 r)) := ![0, Flat.symbol p (m + 1) f.mvpolyPolyAbsDef_2 * w] with h_step_hyp_48986
  have nat_deg_eq_of_mvpoly_poly_lem_12 : c ^ N₀ * ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (fun i => threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (AlgClosureLoc6 p) (.inl i)) P =
      ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (x + e) P := by
    rw [← Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.witt_subspace_eq_lem_164 p (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) _
      (fun i => threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (AlgClosureLoc6 p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (combinatorics_graph_eq_of_supp_zmod_lem_2 (K := AlgClosureLoc6 p) (dep := primeDef_54 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (AlgClosureLoc6 p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := witt_teichmuller_coeff_prop_lem_4 (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show primeDef_54 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolySubmoduleDef_26 p (m + 1) (X (.inr (f, 2)) ^ wittSubspaceDef_902 s l m : MvPolynomial (CoreArithmeticNs2806 r) ℤ) =
      c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * c ^ N₀ := by
    rw [mvpoly_poly_eq_lem_694, witt_subspace_eq_lem_2702, ← pow_add, Nat.sub_add_cancel hN, h_step_hyp_53444, ← pow_mul, ← pow_mul]
    congr 1
    unfold wittSubspaceDef_902
    ring
  have matrix_linear_exists_lem_288 : ∀ (ω : CoreArithmeticNs2806 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ L ∧ WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ (x 1) ∧
      WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY IsConvexMeasureExistsPred82
    have hn := WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := AlgClosureLoc6 p) (m := m) hW hω (.inr (f, 2))
    have h_eq_hyp_2932 := core_arithmetic_exists_lem_718 ω _ (hω _) hω hn
    have hc : c ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := abs_mem_lem_232 hn.coeff_eq_of_mvpoly_poly_lem_16 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (WittSubspaceDegreesNs4.witt_teichmuller_prop_lem_4 hW hω hc1 hc).mul hW hω hc1 (hω _) (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hω (.inl 0))
    have card_le_fld_18 := (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := AlgClosureLoc6 p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := AlgClosureLoc6 p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 h_eq_hyp_2932
    have h_ideal_eq_hyp_48 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := card_le_fld_18.mul hW hω h_ideal_eq_hyp_48 (add_nonneg (hω _) hm0) hUc
    have h_mem_hyp_1158 := (WittSubspaceDegreesNs4.const (ι := CoreArithmeticNs2806 r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := h_mem_hyp_1158.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg h_ideal_eq_hyp_48 (add_nonneg (hω _) hm0)) hY'
    have h_step_hyp_3008 := (WittSubspaceDegreesNs4.const (ι := CoreArithmeticNs2806 r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hω (.inl 0))
    have matrixLinearDef_1242 := (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := AlgClosureLoc6 p) (m := m) hW hω (.inl 1)).core_arithmetic_prop_lem_12 hW hω (hω _) (add_nonneg le_rfl (hω _)) h_step_hyp_3008
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) matrixLinearDef_1242
    have hYE := card_le_fld_18.mul hW hω h_ideal_eq_hyp_48 (hω _) (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hω (.inr (f, 1)))
    have hZ' := (hnl.core_arithmetic_prop_lem_12 hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg h_ideal_eq_hyp_48 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg h_ideal_eq_hyp_48 (hω _))) hm0 h_eq_hyp_2932
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have h_sum_zmod_eq_hyp : WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ (Flat.symbol p (m + 1) f.mvpolyPolyAbsDef_2 * w) := by
      rw [witt_eq_lem_96, ← map_intCast (WittVector.map (p := p) (C : AlgClosureLoc6 p →+* ConvexMeasureNs280 p (m + 1) (CoreArithmeticNs2806 r))) (matrix_linear_exists_of_poly_lem f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact h_sum_zmod_eq_hyp
  have hX := witt_subspace_eq_lem_110 (p := p) (m := m) hN
  have h_step_hyp_61424 : 0 ≤ ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have h_mem_hyp_2608 : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [matrix_linear_eq_lem_4016]
  have schemes_curves_mem_lem_272 : ((f.e + 2 * m + 2 : ℕ) : ℝ) * IsCoeffNatDegTotDegLePred s l m ≤ k := by
    have h := Nat.mul_le_mul_right (IsCoeffNatDegTotDegLePred s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * IsCoeffNatDegTotDegLePred s l m = 4 * (r ^ 2 + 2) * wittSubspaceDef_902 s l m := by
      unfold wittSubspaceDef_902
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * IsCoeffNatDegTotDegLePred s l m ≤ k by omega)
  push_cast at schemes_curves_mem_lem_272
  have hD0 : (0 : ℝ) ≤ IsCoeffNatDegTotDegLePred s l m := Nat.cast_nonneg _
  have matrix_linear_le_lem_796 : ∀ l : CoreArithmeticNs2806 r, (0 : ℝ) ≤ (1 : CoreArithmeticNs2806 r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, val_fld_5668, h_le_hyp_6614, val_fld_588⟩ := matrix_linear_exists_lem_288 1 matrix_linear_le_lem_796 (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.mvpolyPolyIdealDef 0 + f.mvpolyPolyIdealDef 1 = f.mvpolyPolyIdealDef 2 + 1 := by exact_mod_cast abs_eq_lem_1370 f
  have hwt : ∀ l : CoreArithmeticNs2806 r, (0 : ℝ) ≤ (mvpolyPolyIdealDef r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨h_step_hyp_22396, h_le_hyp_10040, h_eq_hyp_7864, h_eq_hyp_1896⟩ := matrix_linear_exists_lem_288 (fun l => (mvpolyPolyIdealDef r l : ℝ)) hwt ((m + 1) * f.mvpolyPolyIdealDef 2 + 1)
    (by simp only [mvpolyPolyIdealDef, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [mvpolyPolyIdealDef, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [mvpolyPolyIdealDef, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have h_step_hyp_24324 : ∀ (ω : CoreArithmeticNs2806 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ L → WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ (x 1) →
      WittSubspaceDegreesNs4 p (AlgClosureLoc6 p) (CoreArithmeticNs2806 r) m ω Λ (e 1) →
      c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * primeDef_86 p (AlgClosureLoc6 p) m P x e ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) ω
        ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.submodule_eq_lem_300 p (AlgClosureLoc6 p) (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) m ω P x e Λ _ hΛ hω ?_ h_eq_hyp_998
    · exact witt_subspace_mem_lem_190 (abs_mem_lem_232 hc _) polynomial_rings_le_of_mvpoly_poly_lem_152
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, primeDef_86 p (AlgClosureLoc6 p) m P x e =
      IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (X (.inr (f, 0))) ^ f.wittSubspaceDef_534 s l m * R := by
    by_cases hg : 0 < f.wittSubspaceDef_534 s l m
    · have h := witt_exists_lem_6 (K := AlgClosureLoc6 p) (ι := CoreArithmeticNs2806 r) (m := m) θ f.e
        ((MatrixLinearNs1090 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.wittSubspaceDef_534 s l m) hframe
        (abelian_heights_le_lem_226 f s l m hg)
      rw [h_step_hyp_6264]
      exact h
    · exact ⟨primeDef_86 p (AlgClosureLoc6 p) m P x e, by rw [show f.wittSubspaceDef_534 s l m = 0 by omega, pow_zero, one_mul]⟩
  have h_step_hyp_59266 : c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * primeDef_86 p (AlgClosureLoc6 p) m P x e =
      IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (X (.inr (f, 0))) ^ f.wittSubspaceDef_534 s l m *
        (c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) 1 (k : ℝ) := by
    have polynomial_rings_eq_lem_1442 := h_step_hyp_24324 1 matrix_linear_le_lem_796 ((f.e : ℝ) + m + 2) (by positivity) hc1
    have polynomial_rings_eq_lem_774 := polynomial_rings_eq_lem_1442 val_fld_5668
    have norm_le_lem_540 := polynomial_rings_eq_lem_774 h_le_hyp_6614
    have hq3 := norm_le_lem_540 val_fld_588
    have h := witt_subspace_mem_lem_420 (K := AlgClosureLoc6 p) (ι := CoreArithmeticNs2806 r) (m := m) (.inr (f, 0)) (f.wittSubspaceDef_534 s l m) 1 _ h_step_hyp_59266 hq3
    refine witt_subspace_mem_lem_394 h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.wittSubspaceDef_534 s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_step_hyp_61424,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) h_mem_hyp_2608]
      rw [hX] at h1
      linarith
    linarith
  have h_weighted_homog_hyp_12 : c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p)
      (fun l => (mvpolyPolyIdealDef r l : ℝ)) (((IsCoeffNatDegTotDegLePred s l m + wittSubspaceDef_902 s l m * f.mvpolyPolyIdealDef 2 : ℕ) : ℝ) -
        ((f.wittSubspaceDef_534 s l m * f.mvpolyPolyIdealDef 0 : ℕ) : ℝ)) := by
    have h := witt_subspace_mem_lem_420 (K := AlgClosureLoc6 p) (ι := CoreArithmeticNs2806 r) (m := m) (.inr (f, 0)) (f.wittSubspaceDef_534 s l m) (fun l => (mvpolyPolyIdealDef r l : ℝ)) _ h_step_hyp_59266
      (h_step_hyp_24324 _ hwt (((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 + 1) (by positivity) h_step_hyp_22396 h_le_hyp_10040 h_eq_hyp_7864 h_eq_hyp_1896)
    refine witt_subspace_mem_lem_394 h ?_
    simp only [mvpolyPolyIdealDef, Sum.elim_inr]
    have hsplit : ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.mvpolyPolyIdealDef 2 : ℝ) / p ^ m) =
        (m + 1) * f.mvpolyPolyIdealDef 2 * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold wittSubspaceDef_902
    push_cast
    have h_eq_hyp_2336 : (0 : ℝ) ≤ f.mvpolyPolyIdealDef 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          IsCoeffNatDegTotDegLePred s l m + (m + 1) * IsCoeffNatDegTotDegLePred s l m * f.mvpolyPolyIdealDef 2 := by
      have h1 : ((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.mvpolyPolyIdealDef 2 * ((((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have h_eq_hyp_7178 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (IsCoeffNatDegTotDegLePred s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * IsCoeffNatDegTotDegLePred s l m := by nlinarith
    linarith
  have h_step_hyp_7718 : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := core_arithmetic_exists_lem_718 1 1 zero_le_one matrix_linear_le_lem_796
      (by simpa using WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := AlgClosureLoc6 p) (m := m) hW matrix_linear_le_lem_796 (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have h_le_hyp_11164 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      IsSubmoduleAbsLePred p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact val_fld_5668
    · exact h_le_hyp_6614
  have hH := witt_subspace_prop_of_witt_mvpoly_lem_34 (p := p) (ι := CoreArithmeticNs2806 r) (κ := WittSubspaceNs76 r) (m := m) (k := k) WittSubspaceNs76.mvpolyPolyAbsDef_2 f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) h_eq_hyp_998 h_eq_hyp_7178 (by positivity) (by positivity) h_le_hyp_11164 h_step_hyp_7718
  have h_step_hyp_10130 : c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) *
      (ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (x + e) P - primeDef_86 p (AlgClosureLoc6 p) m P x e) ∈
        submodulePrimeDef_6 p (m + 1) k WittSubspaceNs76.mvpolyPolyAbsDef_2 := by
    have h := matrix_linear_mem_of_submodule_lem_122 hH (abs_mem_lem_232 hc1 (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => witt_subspace_mem_lem_394 hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_step_hyp_61424]
    rw [hX] at h1
    linarith
  unfold ArtinGaloisNs134
  rw [deriv_coeff_nat_deg_le_lem_6, mul_assoc, nat_deg_eq_of_mvpoly_poly_lem_12]
  have h_step_hyp_3796 : c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * (ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (x + e) P - primeDef_86 p (AlgClosureLoc6 p) m P x e) +
        IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (X (.inr (f, 0))) ^ f.wittSubspaceDef_534 s l m *
          (c ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R) := by
    rw [← h_step_hyp_59266]
    ring
  rw [h_step_hyp_3796]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right h_step_hyp_10130
  · refine Submodule.mem_sup_left ?_
    have h_mem_hyp_2074 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 (CoreArithmeticNs2806 r) m) (AlgClosureLoc6 p) (X (.inr (f, 0))) ^ f.wittSubspaceDef_534 s l m ∈
        Submodule.span (AlgClosureLoc6 p) {mvpolyPolySubmoduleDef_26 p (m + 1) (X (.inr (f, 0)) ^ f.wittSubspaceDef_534 s l m : MvPolynomial (CoreArithmeticNs2806 r) ℤ)} := by
      rw [mvpoly_poly_eq_lem_694]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul h_mem_hyp_2074 (Submodule.mem_inf.2 ⟨hR1, h_weighted_homog_hyp_12⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end WittSubspaceNs228

end Arithmetic2.Flat.One
