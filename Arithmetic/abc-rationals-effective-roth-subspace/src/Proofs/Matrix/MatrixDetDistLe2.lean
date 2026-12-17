import Proofs.Topology.ZmodFilterDist
import Proofs.Finset.FinsetCardSumEq7
import Proofs.Measure.MeasureDistNnrealNeZero

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 Finset

namespace AuxNs3522

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem dist_le_lem_369 [Infinite K] (D D' : aux_sym_10033.AuxStruct29 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (D.z b) + aux_sym_2804 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : aux_sym_10033.AuxStruct29 M (j + 1) → aux_sym_10033.AuxStruct29 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using AuxNs6519.aux_lem_8914
               · simpa [Function.update_of_ne h] using E.int a }
  let aux_sym_5108 : aux_sym_10033.AuxStruct29 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      aux_sym_6434 := fun v w h => D.aux_sym_6434 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have aux_sym_3679 : ∀ E : aux_sym_10033.AuxStruct29 M (j + 1), dist (E.aux_sym_228.aux_sym_347 p) ((drop E).aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (E.z b) := fun E => by
    refine (aux_sym_10033.dist_sum_le_lem_20 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, aux_sym_2804]
  have left : ∀ E : aux_sym_10033.AuxStruct29 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).aux_sym_228.aux_sym_347 p = aux_sym_5108.aux_sym_228.aux_sym_347 p := fun E hE h_step_42058 => by
    have := aux_sym_10033.sum_eq_lem_482 aux_sym_5108 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, aux_sym_5108, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, aux_sym_5108, h_step_42058 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := aux_sym_3679 D
  have n₂ := aux_sym_3679 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) (aux_sym_5108.aux_sym_228.aux_sym_347 p)]


def aux_sym_118 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem aux_injective_lem_112 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (aux_sym_118 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem aux_lem_22181 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ aux_sym_118 σ a ∧ aux_sym_118 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem aux_eq_lem_15730 {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    aux_sym_118 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [aux_sym_118]

theorem aux_eq_lem_8049 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    aux_sym_118 (Function.update σ b i) a = aux_sym_118 σ a := by
  simp [aux_sym_118, Function.update_of_ne h]

variable [CharZero K]

def auxDef_7061 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, aux_sym_10033.AuxNs2652 (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    aux_sym_10033.AuxStruct29 M k where
  g a := aux_sym_9362 K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  aux_sym_6434 a b h := by simpa [aux_sym_9362] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem sum_le_lem_146 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, aux_sym_10033.AuxNs2652 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (auxDef_7061 z hz x hx).aux_sym_228.auxDef_7978 (auxDef_7061 z hz x hx).aux_sym_228 ≤
      ∑ a, aux_sym_6129 (z (x a)) ((auxDef_7061 z hz x hx).aux_sym_228.aux_sym_347 ((x a : K), 1)) := by
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_4728, aux_sym_10033.AuxStruct29.AuxNs6552]
  have dg := AuxNs6519.aux_le_lem_5696 (auxDef_7061 z hz x hx).aux_sym_228
  have aux_sym_805 : ∀ a, (auxDef_7061 z hz x hx).aux_sym_228.matrixDef_241 ((auxDef_7061 z hz x hx).g a) ((auxDef_7061 z hz x hx).z a)
      ((auxDef_7061 z hz x hx).R a) ≤ aux_sym_6129 (z (x a)) ((auxDef_7061 z hz x hx).aux_sym_228.aux_sym_347 ((x a : K), 1)) := fun a => by
    have := (aux_sym_10033.aux_le_lem_914 ((auxDef_7061 z hz x hx).det a) (auxDef_7061 z hz x hx).aux_sym_228 _ _
      ((auxDef_7061 z hz x hx).int a)).2
    have e : (-(auxDef_7061 z hz x hx).g a 0 1, (auxDef_7061 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [auxDef_7061, aux_sym_9362]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => aux_sym_805 a]

theorem aux_le_lem_1340 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have aux_sym_9348 := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end AuxNs3522

open AuxNs3522 in
theorem aux_lem_30387 : AuxNs3522 := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → aux_sym_10033.AuxStruct29 M k := fun σ => auxDef_7061 z hz (aux_sym_118 σ) (aux_injective_lem_112 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).aux_sym_228.aux_sym_347 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).aux_sym_228.auxDef_7978 (D σ).aux_sym_228
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => aux_sym_6129 (z (aux_sym_118 σ b)) (h σ (aux_sym_118 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    aux_sym_6129 (z (aux_sym_118 (Function.update σ b i) b)) (h σ (aux_sym_118 (Function.update σ b i) b))
  have aux_sym_6612 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => sum_le_lem_146 z hz (aux_sym_118 σ) (aux_injective_lem_112 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (dist_le_lem_5 _ _ _).trans ?_
    have aux_sym_3679 : dist (h (Function.update σ b i) (aux_sym_118 (Function.update σ b i) b))
        (h σ (aux_sym_118 (Function.update σ b i) b)) ≤ r + r :=
      (dist_le_lem_369 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, auxDef_7061, aux_eq_lem_8049 σ ha])
        (fun a ha => by simp [D, auxDef_7061, aux_eq_lem_8049 σ ha]) (AuxNs6519.aux_ne_zero_lem_515 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => aux_sym_6129 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, aux_eq_lem_15730]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => AuxNs6519.aux_eq_lem_14070 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨aux_sym_118 σ, D σ, aux_lem_22181 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, aux_sym_2804 (h σ x) ^ 2 = G σ := fun x => ((D σ).aux_sym_228.aux_eq_lem_7502 (AuxNs6519.aux_ne_zero_lem_515 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * aux_sym_6129 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, hr, mul_pow, norm]
    push_cast
    ring
  have zero : aux_sym_2804 ((k : ℝ≥0)⁻¹ • (D σ).aux_sym_228.aux_sym_347 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [aux_eq_lem_14871, mul_pow, ← (D σ).aux_sym_228.aux_eq_lem_7502 (AuxNs6519.aux_ne_zero_lem_515 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact aux_le_lem_1340 (by exact_mod_cast hk) hσ

end aux_sym_5167.E.AuxNs6906
