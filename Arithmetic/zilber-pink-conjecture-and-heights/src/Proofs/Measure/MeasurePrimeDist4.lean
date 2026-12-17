module
public import Proofs.General.Nnreal47
public import Proofs.Measure.MeasurePolyPrime4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_step_39495 : Type}

open Classical in
def auxDef_3262 {ι : Type} (cls : h_step_39495 → OnePoint K) (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) (y : ι → h_step_39495) (v : OnePoint K) : aux_sym_6424 M :=
  if h : ∃ i, cls (y i) = v then aux_sym_5829 (y h.choose) else 0

open Classical in
def finsetDef_275 {ι : Type} [Fintype ι] (cls : h_step_39495 → OnePoint K) (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) (y : ι → h_step_39495) : aux_sym_3096 p M :=
  aux_sym_48 p (Finset.univ.image (cls ∘ y)) (auxDef_3262 cls aux_sym_5829 y)

variable {p}

theorem aux_eq_lem_6437 {ι : Type} {cls : h_step_39495 → OnePoint K} (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) {y : ι → h_step_39495}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : auxDef_3262 cls aux_sym_5829 y (cls (y i)) = aux_sym_5829 (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold auxDef_3262
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem finset_sum_eq_lem_35 {ι : Type} [Fintype ι] {cls : h_step_39495 → OnePoint K} (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) {y : ι → h_step_39495}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → aux_sym_6424 M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (auxDef_3262 cls aux_sym_5829 y v) = ∑ i, f (cls (y i)) (aux_sym_5829 (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, aux_eq_lem_6437 aux_sym_5829 hy i]

open Classical in
theorem dist_le_lem_309 {ι : Type} [Fintype ι] [DecidableEq ι] {cls : h_step_39495 → OnePoint K} (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) {y : ι → h_step_39495}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (finsetDef_275 p cls aux_sym_5829 y) (finsetDef_275 p cls aux_sym_5829 fun i : {i // i ≠ i₀} => y i) ≤ aux_sym_2804 (aux_sym_5829 (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → h_step_39495 := fun i => y i with hy'
  have h_step_21209 : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → aux_sym_6424 M := fun v => if v = cls (y i₀) then 0 else auxDef_3262 cls aux_sym_5829 y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have h_step_35346 : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have h_step_43093 : ∀ v ∈ N', z' v = auxDef_3262 cls aux_sym_5829 y' v := by
    intro v aux_sym_6589
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at aux_sym_6589
    obtain ⟨i, rfl⟩ := aux_sym_6589
    have aux_sym_8036 : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg aux_sym_8036]
    rw [aux_eq_lem_6437 aux_sym_5829 h_step_21209 i]
    exact aux_eq_lem_6437 aux_sym_5829 hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have h_step_28045 : ∀ ξ : aux_sym_3096 p M, AuxNs4528.AuxNs6552 N z' ξ = AuxNs4528.AuxNs6552 N' (auxDef_3262 cls aux_sym_5829 y') ξ := by
    intro ξ
    unfold AuxNs4528.AuxNs6552
    rw [h_step_35346, Finset.sum_insert hnot, h0, AuxNs4528.aux_eq_zero_lem_1836, zero_add,
      Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h_step_43093 v aux_sym_6589]]
  have H := aux_lem_17755 p N (auxDef_3262 cls aux_sym_5829 y)
  have H' := aux_lem_17755 p N' (auxDef_3262 cls aux_sym_5829 y')
  have H'' : AuxNs4528.AuxNs3240 N z' (aux_sym_48 p N' (auxDef_3262 cls aux_sym_5829 y')) :=
    ⟨H'.fin, fun ξ hξ => (h_step_28045 ξ).le.trans (H'.le ξ hξ), (h_step_28045 _).trans H'.eq⟩
  refine (H.aux_le_lem_87 H'').trans (le_of_eq ?_)
  rw [h_step_35346, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v aux_sym_6589 => ?_), add_zero]
  · rw [aux_eq_lem_6437 aux_sym_5829 hy i₀]
    rfl
  · have aux_sym_8036 : v ≠ cls (y i₀) := fun h => hnot (h ▸ aux_sym_6589)
    simp [z', if_neg aux_sym_8036]

open Classical in
theorem card_le_lem_8 {ι : Type} [Fintype ι] (cls : h_step_39495 → OnePoint K) {aux_sym_5829 : h_step_39495 → aux_sym_6424 M} (y : ι → h_step_39495) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (aux_sym_9320 : ∀ θ, aux_sym_2804 (aux_sym_5829 θ) ≤ ℓ) : aux_sym_2804 (finsetDef_275 p cls aux_sym_5829 y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold finsetDef_275
  rw [aux_eq_lem_12179 p _ _ OnePoint.infty]
  refine (sum_le_lem_265 p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), aux_sym_2804 (auxDef_3262 cls aux_sym_5829 y v) ≤ ℓ := by
    intro v _
    unfold auxDef_3262
    split_ifs
    · exact aux_sym_9320 _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem aux_eq_lem_11751 {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end aux_sym_9833
