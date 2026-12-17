import Proofs.NumberField.NumberFieldPlaceMvpoly133
import Proofs.General.AuxLeLemmas154

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

section h_step_53080
variable {k : Type} [Field k] {d : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def mvpolyMatrixFinsetDef_5 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else aux_sym_636 c a (pderiv (.inr l) (𝓛.R i))

theorem aux_sym_2151 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = aux_sym_636 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, aux_sym_636]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [aux_sym_636]

theorem mvpoly_lem_10 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem mvpoly_aeval_eq_lem_48 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aux_injective_lem_334 (h : auxDef_13735 𝓛 c a) :
    Function.Injective (mvpolyMatrixFinsetDef_5 𝓛 c a).mulVecLin := by
  unfold auxDef_13735 mvpolyFinsetAevalDef_14 at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mvpoly_aeval_eq_lem_48, mul_comm]

end h_step_53080

theorem aux_decl_851 : auxDef_1953 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (aux_injective_lem_334 𝓛 c a h)
  choose v aux_sym_6589 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (aux_sym_6589 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have aux_sym_8036 : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (aux_sym_6589 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, aux_sym_8036]

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)

namespace AuxNs3399

theorem aeval_of_mvpoly_lem_46 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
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

theorem mvpoly_aeval_eq_lem_32 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]

theorem mvpoly_aeval_lem_55 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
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
      rw [← mvpoly_aeval_eq_lem_32 (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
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
    exact aeval_of_mvpoly_lem_46 e (fun l => by simpa using hh l) p

theorem aeval_lem_18 {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1

theorem aux_lem_3257 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : mvpolyFinsetAevalDef_14 T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have aux_sym_9549 : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [aux_sym_9549 w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have aux_sym_6395 : M.det ≠ 0 := by
    intro aux_sym_6395
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    have aux_sym_6589 : ext w = 0 := ha.2 (ext w) (aux_sym_9549 w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun aux_sym_6589 l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr aux_sym_6395))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩

theorem aux_sym_302 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : mvpolyFinsetAevalDef_14 T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := aux_lem_3257 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := mvpoly_aeval_lem_55 (PowerSeries.X ^ m) x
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
    have h_step_54585 : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, aeval_lem_18, hxa,
        h_step_54585, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring

end AuxNs3399

open AuxNs3399 in
theorem aux_lem_17423 : AuxNs3399 := by
  intro k ι _ _ T ρ a u ha hu
  have aux_sym_5024 : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := aux_sym_302 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using aux_sym_5024
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := mvpoly_aeval_lem_55 (PowerSeries.X : PowerSeries k)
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
    have h1 := aeval_of_mvpoly_lem_46 _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)

namespace AuxNs1516

theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_2100 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (c k)]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g P)
    (hg : g ≤ g') :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_sym_7553 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : AuxNs455 σ r} {g g' : ℕ}
    (h : 𝓛.AuxNs32 g)
    (hg : g ≤ g') : 𝓛.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => aux_sym_6714 (h.2.1 i) hg, fun i => aux_sym_6714 (h.2.2 i) hg⟩

theorem aux_lem_22205 {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') (hr : r ≤ r') : mvpolyDef_257 e' r' t := by
  obtain ⟨H, hH, aux_sym_8921, hc, aux_sym_398⟩ := h
  exact ⟨H, hH, aux_sym_8921.trans he, fun α => (hc α).trans hr, aux_sym_398⟩

theorem of_number_field_lem_9 {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : mvpolyDef_257 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [aux_sym_4157.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem lin_indep_of_matrix_lem_2 {k : Type} [Field k] {d : ℕ} {𝓛 : AuxNs455 (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (aux_sym_6589 : mvpolyMatrixSumDef_7 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_6589.1, Pi.zero_apply] at h0
  simpa using h0

theorem aux_sym_2026 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_step_35628 : 0 ≤ J) (aux_sym_6589 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_step_37854 : 0 ≤ A := le_trans (div_nonneg h_step_35628 (by positivity)) aux_sym_6589
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_step_37854 hs1
  have h_step_6520 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_step_32698 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_of_card_lem_4 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (h_step_12338 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (aux_sym_5952 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_step_24792 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have aux_sym_7333 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have aux_sym_2909 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => h_step_12338 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_step_24792 aux_sym_7333
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem aux_le_lem_7176 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (aux_sym_5952 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast aux_le_lem_7534 hG
  push_cast at h1 aux_sym_5952
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := aux_sym_5952

theorem aux_le_lem_10650 {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (aux_sym_5952 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast aux_le_lem_3904 Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end AuxNs1516

theorem aux_lem_22236 : AuxNs4864 := by
  intro aux_sym_9614 aux_sym_2575 h_step_39657 h_step_10155 h_step_21670 h_step_34840 h_step_6722 h_step_19722 h_step_54099 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_step_37160
      hs hL h_step_38176
    aux_sym_5952
  have h_step_17493 : 6 ≤ aux_sym_471 d := AuxNs1516.aux_le_lem_6787 d
  have h_step_41877 : 16 * d ^ 2 ≤ aux_sym_471 d := AuxNs1516.aux_le_lem_9055 d
  have h_step_366 : 4 * (n + 2) * aux_sym_471 d ≤ auxDef_7008 d n L := (AuxNs1516.aux_le_lem_2642 d n L).2
  have hS0 : 0 ≤ numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_7008 d n L) k := le_trans zero_le_one ((aux_sym_9614 k).2 _).1
  obtain ⟨h_step_6228, hJ1⟩ := AuxNs1516.aux_le_lem_10650 (AuxNs1516.aux_le_lem_2100 c) hS0 aux_sym_5952
  have h_step_35628 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, aux_sym_10132 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact AuxNs1516.of_number_field_lem_9 (t := aux_sym_10132 k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg h_step_35628 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, aux_sym_6589⟩ := h_step_39657 k d 𝓛 c _ h_step_37160
  obtain ⟨N, ξ, hN, hξ, h_step_9445⟩ := h_step_19722 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (aux_sym_471 d) := le_max_left _ _
  have hg2 : aux_sym_471 d ≤ max (2 ^ 2 ^ L) (aux_sym_471 d) := le_max_right _ _
  have hsize' := AuxNs1516.aux_sym_7553 hsize hg1
  rcases h_step_10155 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_step_37160 aux_sym_6589 fun i =>
      AuxNs1516.aux_sym_6714 (hξ i) hg2 with
    hrel | h_step_47011
  ·
    have h_step_21305 := AuxNs1516.aux_le_lem_10311 aux_sym_2575 d n L
    exact AuxNs1516.aux_lem_22205 hrel h_step_21305
      (AuxNs1516.aux_le_lem_7176 h_step_21305 (by linarith [AuxNs1516.aux_le_lem_2100 c]) hS0 aux_sym_5952)
  have hG := h_step_9445 k F x₀ 𝓛.s v hd hx0 hx1 (AuxNs1516.lin_indep_of_matrix_lem_2 aux_sym_6589) h_step_47011
  obtain ⟨r, h_step_9654, c', x, V, A, f, hr, hsr, h_step_47718, h_step_19900, hc', h_step_31185, h_step_18269, hxf, hxP⟩ :=
    h_step_21670 k d _ (aux_sym_471 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_step_37160 aux_sym_6589 hξ hz
  have h_step_23322 : 2 * ((n : ℝ) + 2) * (aux_sym_471 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * aux_sym_471 d : ℕ) : ℝ) ≤ (auxDef_7008 d n L : ℝ) := by exact_mod_cast h_step_366
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (aux_sym_471 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * aux_sym_5624 x₀ - aux_sym_471 d :=
    AuxNs1516.aux_sym_2026 hs h_step_35628 h_step_38176 h_step_23322
  have hG' : matrixDetLogDef x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_step_6722 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0} =>
        aeval (aux_sym_10132 k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (aux_sym_10132 k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have h_step_12338 : ∀ l, ht (x l) ≤ (aux_sym_471 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + aux_sym_471 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_step_34840 k F d x₀ hd).2 _ P hP
  have h_step_12493 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * aux_sym_471 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := AuxNs1516.sum_le_of_card_lem_4 _ h_step_12338 hcard h_step_17493 h_step_41877 hJ1
  have aux_sym_2909 : 2 * aux_sym_471 d ≤ aux_sym_471 d ^ 3 := by
    have e : aux_sym_471 d ^ 3 = aux_sym_471 d * aux_sym_471 d * aux_sym_471 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul h_step_17493 h_step_17493))
  have hrel := h_step_54099 k (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r h_step_9654 c' x V A (ht x₀)
      (by omega)
    (AuxNs1516.aux_le_lem_1571 d n L hL) hs hr (by omega) h_step_47718
    (AuxNs1516.aux_sym_7553 h_step_19900 (AuxNs1516.aux_le_lem_4681 d L)) h_step_31185
        (by rw [hc']; exact aux_sym_5952) hsum hG'
  rw [h_step_18269] at hrel
  exact hrel

end aux_sym_5167.AuxNs108

end
