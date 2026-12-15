import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.CoreArithmetic.AbelianHeightsNs122AbelianHeightsLePart2

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

section h_step_hyp_59968
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def mvpolyPolyMatrixDef_146 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = abelianHeightsDef_36 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, abelianHeightsDef_36]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [abelianHeightsDef_36]

theorem deriv_eq_of_mvpoly_poly_lem_6 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem deriv_eq_of_mvpoly_poly_lem_76 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem inj_prop_lem_216 (h : IsMvpolyPolyPropPred234 𝓛 c a) :
    Function.Injective (mvpolyPolyMatrixDef_146 𝓛 c a).mulVecLin := by
  unfold IsMvpolyPolyPropPred234 IsMvpolyPolyPropPred238 at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [deriv_eq_of_mvpoly_poly_lem_76, mul_comm]

end h_step_hyp_59968

theorem cardDef_86 : PolynomialRingsStruct82 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (inj_prop_lem_216 𝓛 c a h)
  choose v core_arithmetic_eq_lem_15176 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (core_arithmetic_eq_lem_15176 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have coeff_ne_zero_of_val_lem : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (core_arithmetic_eq_lem_15176 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, coeff_ne_zero_of_val_lem]

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)

namespace PolynomialRingsNs1140

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_20 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
    {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) =
        (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)

theorem mvpoly_poly_deriv_eq_lem_66 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]

theorem deriv_sum_dvd_of_mvpoly_poly_lem {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← mvpoly_poly_deriv_eq_lem_66 (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l,
        h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact polynomial_rings_dvd_of_mvpoly_poly_lem_20 e (fun l => by simpa using hh l) p

theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem sum_eq_lem_276 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : IsMvpolyPolyPropPred238 T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have schemes_curves_eq_lem_3492 : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [schemes_curves_eq_lem_3492 w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    intro diff_det_eq_of_matrix_lem_6
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    have core_arithmetic_eq_lem_15176 : ext w = 0 := ha.2 (ext w) (schemes_curves_eq_lem_3492 w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun core_arithmetic_eq_lem_15176 l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩

theorem matrix_linear_eq_lem_192 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : IsMvpolyPolyPropPred238 T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := sum_eq_lem_276 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := deriv_sum_dvd_of_mvpoly_poly_lem (PowerSeries.X ^ m) x
        (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x
            (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have h_step_hyp_61688 : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, polynomial_rings_eq_of_mvpoly_poly_lem_352, hxa,
        h_step_hyp_61688, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring

end PolynomialRingsNs1140

open PolynomialRingsNs1140 in
theorem polynomial_rings_exists_lem_460 : PolynomialRingsNs1140 := by
  intro k ι _ _ T ρ a u ha hu
  have core_arithmetic_exists_lem_630 : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := matrix_linear_eq_lem_192 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using core_arithmetic_exists_lem_630
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := deriv_sum_dvd_of_mvpoly_poly_lem (PowerSeries.X : PowerSeries k)
        (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p =
        PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l))
        (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l :=
      fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l :=
      fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := polynomial_rings_dvd_of_mvpoly_poly_lem_20 _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)

namespace AbelianHeightsNs122

theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => log_height_le_lem_88 (c k)]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 g P)
    (hg : g ≤ g') :
    Arithmetic2.V.EffectiveForm.Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem polynomial_rings_le_lem_1326 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {g g' : ℕ}
    (h : 𝓛.PolynomialRingsNs10 g)
    (hg : g ≤ g') : 𝓛.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 i) hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2 i) hg⟩

theorem abelian_heights_prop_lem_492 {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') (hr : r ≤ r') : IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, hH, IsPolyCoeffNatDegLePred6, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, hH, IsPolyCoeffNatDegLePred6.trans he, fun α => (hc α).trans hr, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem abelian_heights_prop_lem_76 {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : IsMvpolyPolyExistsPred246 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem lin_indep_prop_of_matrix_lem_4 {k : Type} [Field k] {d : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (core_arithmetic_eq_lem_15176 : IsDerivSumMatrixEqZeroPred 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_lem_15176.1, Pi.zero_apply] at h0
  simpa using h0

theorem abelian_heights_le_lem_226 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_lt_hyp_1466 : 0 ≤ J) (core_arithmetic_eq_lem_15176 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_ne_zero_hyp_1368 : 0 ≤ A := le_trans (div_nonneg h_lt_hyp_1466 (by positivity)) core_arithmetic_eq_lem_15176
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_ne_zero_hyp_1368 hs1
  have h_le_hyp_1738 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_le_hyp_9172 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_of_card_lem_6 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (h_abs_hyp_36 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (matrix_eq_zero_lem_168 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_card_le_hyp_198 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have prop_fld_1538 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have val_fld_1626 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_card_le_hyp_198 prop_fld_1538
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem abelian_heights_le_lem_786 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (matrix_eq_zero_lem_168 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast core_arithmetic_le_lem_4866 hG
  push_cast at h1 matrix_eq_zero_lem_168
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := matrix_eq_zero_lem_168

theorem abelian_heights_le_lem_1172 {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (matrix_eq_zero_lem_168 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast core_arithmetic_le_lem_2590 Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end AbelianHeightsNs122

theorem abelian_heights_le_lem_782 : MatrixLinearNs1966 := by
  intro val_fld_5846 prop_fld_480 h_step_hyp_44922 h_step_hyp_11562 h_step_hyp_24468 h_le_hyp_9776 h_finrank_le_hyp_18 h_step_hyp_22306 h_step_hyp_61142 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_step_hyp_42128
      hs hL h_step_hyp_43232
    matrix_eq_zero_lem_168
  have h_le_hyp_4848 : 6 ≤ wittSubspaceDef_38 d := AbelianHeightsNs122.abelian_heights_le_lem_744 d
  have h_eq_hyp_7304 : 16 * d ^ 2 ≤ wittSubspaceDef_38 d := AbelianHeightsNs122.abelian_heights_le_lem_1006 d
  have h_le_hyp_88 : 4 * (n + 2) * wittSubspaceDef_38 d ≤ abelianHeightsDef_446 d n L := (AbelianHeightsNs122.abelian_heights_le_lem_334 d n L).2
  have hS0 : 0 ≤ mvpolyPolyIdealDef_30 (2 ^ 2 ^ abelianHeightsDef_446 d n L) k := le_trans zero_le_one ((val_fld_5846 k).2 _).1
  obtain ⟨h_step_hyp_7114, hJ1⟩ := AbelianHeightsNs122.abelian_heights_le_lem_1172 (AbelianHeightsNs122.mvpoly_poly_le_lem_62 c) hS0 matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, coeffDef_90 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact AbelianHeightsNs122.abelian_heights_prop_lem_76 (t := coeffDef_90 k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg h_lt_hyp_1466 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_44922 k d 𝓛 c _ h_step_hyp_42128
  obtain ⟨N, ξ, hN, hξ, h_eq_hyp_1620⟩ := h_step_hyp_22306 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) := le_max_left _ _
  have hg2 : wittSubspaceDef_38 d ≤ max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) := le_max_right _ _
  have hsize' := AbelianHeightsNs122.polynomial_rings_le_lem_1326 hsize hg1
  rcases h_step_hyp_11562 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_step_hyp_42128 core_arithmetic_eq_lem_15176 fun i =>
      AbelianHeightsNs122.witt_subspace_prop_of_mvpoly_poly_lem_190 (hξ i) hg2 with
    hrel | h_mem_hyp_3662
  ·
    have h_step_hyp_24042 := AbelianHeightsNs122.core_arithmetic_le_lem_6584 prop_fld_480 d n L
    exact AbelianHeightsNs122.abelian_heights_prop_lem_492 hrel h_step_hyp_24042
      (AbelianHeightsNs122.abelian_heights_le_lem_786 h_step_hyp_24042 (by linarith [AbelianHeightsNs122.mvpoly_poly_le_lem_62 c]) hS0 matrix_eq_zero_lem_168)
  have hG := h_eq_hyp_1620 k F x₀ 𝓛.s v hd hx0 hx1 (AbelianHeightsNs122.lin_indep_prop_of_matrix_lem_4 core_arithmetic_eq_lem_15176) h_mem_hyp_3662
  obtain ⟨r, h_step_hyp_10992, c', x, V, A, f, hr, hsr, h_step_hyp_53912, h_step_hyp_22514, hc', h_le_hyp_8720, h_step_hyp_20650, hxf, hxP⟩ :=
    h_step_hyp_24468 k d _ (wittSubspaceDef_38 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_step_hyp_42128 core_arithmetic_eq_lem_15176 hξ hz
  have h_abs_le_hyp_124 : 2 * ((n : ℝ) + 2) * (wittSubspaceDef_38 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * wittSubspaceDef_38 d : ℕ) : ℝ) ≤ (abelianHeightsDef_446 d n L : ℝ) := by exact_mod_cast h_le_hyp_88
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (wittSubspaceDef_38 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d :=
    AbelianHeightsNs122.abelian_heights_le_lem_226 hs h_lt_hyp_1466 h_step_hyp_43232 h_abs_le_hyp_124
  have hG' : IsInfPlaceFinPlaceFinrankExistsPred4 x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_finrank_le_hyp_18 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0} =>
        aeval (coeffDef_90 k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (coeffDef_90 k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have h_abs_hyp_36 : ∀ l, ht (x l) ≤ (wittSubspaceDef_38 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + wittSubspaceDef_38 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_le_hyp_9776 k F d x₀ hd).2 _ P hP
  have h_diff_on_diff_hyp_6 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * wittSubspaceDef_38 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := AbelianHeightsNs122.sum_le_of_card_lem_6 _ h_abs_hyp_36 hcard h_le_hyp_4848 h_eq_hyp_7304 hJ1
  have val_fld_1626 : 2 * wittSubspaceDef_38 d ≤ wittSubspaceDef_38 d ^ 3 := by
    have e : wittSubspaceDef_38 d ^ 3 = wittSubspaceDef_38 d * wittSubspaceDef_38 d * wittSubspaceDef_38 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul h_le_hyp_4848 h_le_hyp_4848))
  have hrel := h_step_hyp_61142 k (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r h_step_hyp_10992 c' x V A (ht x₀)
      (by omega)
    (AbelianHeightsNs122.abs_le_lem_356 d n L hL) hs hr (by omega) h_step_hyp_53912
    (AbelianHeightsNs122.polynomial_rings_le_lem_1326 h_step_hyp_22514 (AbelianHeightsNs122.core_arithmetic_le_lem_3058 d L)) h_le_hyp_8720
        (by rw [hc']; exact matrix_eq_zero_lem_168) hsum hG'
  rw [h_step_hyp_20650] at hrel
  exact hrel

end Arithmetic2.RelativeForm

end
