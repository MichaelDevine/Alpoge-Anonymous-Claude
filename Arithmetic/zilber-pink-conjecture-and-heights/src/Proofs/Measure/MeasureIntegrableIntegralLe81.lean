module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq20
public import Proofs.Measure.MeasureIntegrableIntegralLe73

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_10033
namespace MeasureIntegrableNs47
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) {k : ℕ} (E : h.AuxNs4061 k)

theorem sum_le_lem_13 {p : L × L} (hp : p ≠ 0) :
    E.aux_sym_228.aux_sym_92 ≤ ∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-(E.g v 0 1), E.g v 0 0)) - aux_sym_2804 (E.aux_sym_228.aux_sym_347 p) ^ 2 := by
  have h1 := E.toAuxStruct29.aux_eq_lem_4728
  have h2 := E.aux_sym_228.aux_eq_lem_7502 hp
  have h3 : ∀ v, E.aux_sym_228.matrixDef_241 (E.g v) (E.z v) (E.R v) ≤ aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (aux_sym_10033.aux_le_lem_914 (E.det v) E.aux_sym_228 (E.z v) (E.R v) (E.int v)).2
  simp only [aux_sym_10033.AuxStruct29.AuxNs6552] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem aux_eq_lem_14208 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j)) :
    E.toAuxStruct29.aux_sym_204 a = j + 1 := by
  have hc : ⌈a⌉ = (E.aux_sym_5734 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [aux_sym_10033.AuxStruct29.aux_sym_204, hc]
  omega

theorem finset_sum_le_lem_48 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 ≤ E.aux_sym_228.aux_sym_92 := by
  set f : ℝ → ℝ := fun a => (E.aux_sym_228.step a).aux_sym_92 with hf
  have aux_sym_706 : ∀ a, 0 ≤ f a := fun a => aux_sym_10033.AuxNs4727.aux_le_lem_6648 _
  have hint : Integrable f := aux_sym_10033.AuxNs6356.integrable_lem_10 E.aux_sym_228
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.aux_sym_5734)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have aux_sym_1515 : ∀ j, ∫ a in s j, f a = (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92)
      (fun a ha => by simp only [hf]; rw [show E.aux_sym_228.step a = E.toAuxStruct29.aux_sym_7152 (E.toAuxStruct29.aux_sym_204 a) from rfl,
        aux_eq_lem_14208 h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (E.toAuxStruct29.aux_sym_7152 (j + 1)).aux_sym_92
      = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (aux_sym_1515 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.aux_sym_5734), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall aux_sym_706)
    _ = E.aux_sym_228.aux_sym_92 := rfl

theorem aux_sym_3134 (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem aux_lem_30265 (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.aux_sym_10349 ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_3134 h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem aux_eq_zero_lem_2170 : h.auxDef_6549 (E.aux_decl_973 0) = 0 := by
  have : h.e (Fin 0) (E.aux_decl_973 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.auxDef_6549, this, ← AuxNs273.aux_eq_lem_12969 h.deg, AuxNs273.aux_eq_zero_lem_23, zero_div]

theorem aux_le_lem_7005 {d k R : ℝ} (aux_sym_1538 : 1 ≤ d) (aux_sym_6640 : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have h_step_3248 : k ≤ k ^ 2 := by nlinarith
  have h_step_53081 : 1 ≤ k * R := by nlinarith
  have h_step_54812 : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have aux_sym_3753 : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, h_step_53081⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem aux_le_lem_8105 {c1 aux_sym_5734 K Λ h_step_35810 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (h_step_10213 : aux_sym_5734 = K) (h_step_2433 : aux_sym_5734 + 1 ≤ 2 * K)
    (h_step_30777 : 0 ≤ h_step_35810) (h_step_47213 : h_step_35810 ≤ 2 * Λ) : 2 * aux_sym_5734 * (c1 * (aux_sym_5734 + 1) * h_step_35810) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst h_step_10213
  have h1 : (aux_sym_5734 + 1) * h_step_35810 ≤ (2 * aux_sym_5734) * (2 * Λ) := mul_le_mul h_step_2433 h_step_47213 h_step_30777 (by linarith)
  have h2 : 0 ≤ 2 * aux_sym_5734 * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end MeasureIntegrableNs47
end aux_sym_9833.Field
