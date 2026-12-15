import Proofs.WittSubspace.CoreArithmeticNs156Matrix690Part3
import Proofs.WittSubspace.WittSubspaceNs404MvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs404Matrix228

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def WittSubspaceNs630 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (coreArithmeticDef_2142 p K m θ e) =
      WittJetPolynomials.arithmeticAction (matrixDef_690 θ)
        ![ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 1 ^ e *
            ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 2,
          ArtinGaloisNs1088.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 0]

def PolynomialRingsNs674 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))),
    WittJetPolynomials.IsValidWittAuxiliaryPolynomial (fun v => matrixDef_690 (θ v)) m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))),
      a ∈ (ev K _ (coreArithmeticDef_2142 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * WittSubspaceNs404.wt p I ≤ a (submoduleDef_8 m)

def IsPrimeEqPred82 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))),
    deg_ne_lem p 1 a = (Finsupp.weight (WittJetPolynomials.sumDef_514 p) (a.mapDomain fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def IsWittSubspaceEqPred264 : Prop := ∀ q c m l : ℕ, IsWittMatrixPrimeExistsPred 2 q c m l → IsPrimeExistsPred152 q (c + 2) m l

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def WittSubspaceNs616 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))),
    P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s → 2 * (m + 1) * deg_ne_lem p 1 I ≤ T →
        D p K I P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T (s + 1)

def WittSubspaceNs294 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))), P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s ∧
        P₁ ∈ submoduleAbsDef_16 p _ K 1 γ

def MatrixLinearNs2590 : Prop :=
  ∀ q s m l κ : ℕ, IsPrimeExistsPred152 q s m l → IsMvpolyPolyPrimeExistsPred28 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    IsWittMvpolyPolyExistsPred10 q (s + 1) l m κ

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem core_arithmetic_prop_lem_662 (hA : IsWittSubspaceEqPred264) (hC : MatrixLinearNs2590)
    (h_step_hyp_36448 : ∀ q l : ℕ, IsWittMatrixPrimeExistsPred 2 q (wittSubspaceDef_688 q) (wittSubspaceDef_748 q l) l)
    (h_step_hyp_41886 : ∀ m N : ℕ, 2 * m + 3 ≤ N → IsMvpolyPolyPrimeExistsPred28 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IsPrimeEqPred40 q (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (wittSubspaceDef_264 q) := fun l =>
  hC q (wittSubspaceDef_688 q + 2) (wittSubspaceDef_748 q l) l (wittSubspaceDef_264 q l)
      (hA q (wittSubspaceDef_688 q) (wittSubspaceDef_748 q l) l (h_step_hyp_36448 q l))
    (h_step_hyp_41886 _ _ (by nlinarith [Nat.zero_le ((wittSubspaceDef_748 q l + 1) ^ 2 * (l + wittSubspaceDef_688 q))]))

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs630

theorem witt_mvpoly_poly_eq_lem_32 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end WittSubspaceNs630

theorem matrix_eq_lem_1810 : WittSubspaceNs630 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [coreArithmeticDef_2142, matrixDef_690, WittJetPolynomials.arithmeticAction, WittJetPolynomials.IsAbelianHeightsLePred24, Matrix.mulVec, dotProduct, ArtinGaloisNs1088.map,
        Fin.sum_univ_two]
  · simp [coreArithmeticDef_2142, matrixDef_690, WittJetPolynomials.arithmeticAction, WittJetPolynomials.IsAbelianHeightsLePred24, Matrix.mulVec, dotProduct, ArtinGaloisNs1088.map,
        Fin.sum_univ_two,
      WittSubspaceNs630.witt_mvpoly_poly_eq_lem_32]
    ring

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs674

theorem polynomial_rings_lt_lem_114 {A : Type} [CommRing A] (θ : A) :
    matrixDef_690 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_690]

end PolynomialRingsNs674

theorem polynomial_rings_eq_lem_3468 (hF : WittSubspaceNs630) : PolynomialRingsNs674 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (WittSubspaceNs404.ConvexMeasureNs1122 K m) :=
    Infinite.of_injective _ (algebraMap K (WittSubspaceNs404.ConvexMeasureNs1122 K m)).injective
  refine WittSubspaceNs404.witt_subspace_le_of_poly_supp_lem ?_ ha
  have coeff_ne_zero_of_val_lem : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) ≠ submoduleDef_8 m :=
    fun l hl h => hl (congrArg (fun w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => w.1.1) h)
  rw [witt_eq_lem_238, hF p K m _ (WittSubspaceNs404.polyDef_50 K m) (θ v) e]
  refine WittSubspaceNs404.poly_prop_of_witt_lem hP v (PolynomialRingsNs674.polynomial_rings_lt_lem_114 (θ v)) he ?_ ?_ ?_ I
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.poly_ne_zero_lem_6
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 2 (by decide))
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 0 (by decide))

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_ne_zero_lem_516 : IsPrimeEqPred82 := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittJetPolynomials.sumDef_514, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_eq_lem_13746 (hL : PolynomialRingsNs674) (hD : IsPrimeEqPred82) : IsWittSubspaceEqPred264 := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixDef_690 (θ v))
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have val_fld_2864 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨supp_iff_lem_50.2 fun a ha => ?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · have hinj : Function.Injective fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg val_fld_2864 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs616

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem witt_subspace_mem_of_witt_lem_22 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (h : P ∈ wittSubmoduleWittDef p K m θ e g) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    D p K I P ∈ wittSubmoduleWittDef p K m θ e (g - (e + m + 1) * deg_ne_lem p 1 I) := by
  simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, sum_mem_lem_2046, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 L = deg_ne_lem p 1 J + deg_ne_lem p 1 I := by
    have h_step_hyp_57022 : absDef_436 p L = absDef_436 p J + absDef_436 p I := by simpa using hL
    simp only [sum_eq_lem_1924, h_step_hyp_57022, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [IsPolyCoeffNatDegLePred6]; ring

end WittSubspaceNs616

open WittSubspaceNs616 in
theorem witt_subspace_le_lem_1304 : WittSubspaceNs616 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := hP
  refine ⟨?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · have h := witt_subspace_mem_lem_516 I hd
    rw [supp_iff_lem_50] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := witt_subspace_mem_of_witt_lem_22 (core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016) I
    simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have matrix_eq_zero_lem_168 := h J
    rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at matrix_eq_zero_lem_168 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ matrix_eq_zero_lem_168 ha)
    have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ 2 * (m + 1) * e * deg_ne_lem p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * deg_ne_lem p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs2590

theorem matrix_linear_le_lem_20 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end MatrixLinearNs2590

theorem matrix_linear_eq_lem_1654 : ∀ (_ : WittSubspaceNs616) (_ : WittSubspaceNs294), MatrixLinearNs2590 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_le_hyp_838 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, h_step_hyp_3804⟩ := hκ p hp K P₁ γ h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) h_step_hyp_3804)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_eq_hyp_4562 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact MatrixLinearNs2590.matrix_linear_le_lem_20 hIc)
  simpa using h_eq_hyp_4562

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

end

section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

def CoreArithmeticNs1556 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ wittSubspaceDef_62 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((wittSubspaceDef_62 q + 1) * 2) ≤
      2 ^ wittSubspaceDef_584 q

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end

section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs1556

theorem core_arithmetic_le_lem_244 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end CoreArithmeticNs1556

theorem core_arithmetic_eq_lem_13274 : CoreArithmeticNs1556 := by
  intro q
  have h := CoreArithmeticNs1556.core_arithmetic_le_lem_244 q
  unfold wittSubspaceDef_62 wittSubspaceDef_584
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

end
