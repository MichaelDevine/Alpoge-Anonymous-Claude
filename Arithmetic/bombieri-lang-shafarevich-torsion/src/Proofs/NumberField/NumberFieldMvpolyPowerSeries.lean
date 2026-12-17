import Proofs.NumberField.NumberFieldMvpolyPowerSeries2
import Proofs.NumberField.NumberFieldMvpolyPolyEq9
import Proofs.MvPolynomial.MvpolyMatrixDet57
import Proofs.NumberField.NumberFieldMvpolyFinrankEq7
import Proofs.MvPolynomial.MvpolyPolyMatrix9
import Proofs.WittVector.WittDerivationMvpolyEq3

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892 (aux_lem_21978)
open aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs6245 (aux_sym_2151 alg_hom_lem_166 alg_hom_of_mvpoly_finset_lem)
open aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs4309
  (of_mvpoly_alg_hom_lem_6 sum_of_mvpoly_alg_hom_lem aux_lem_22205)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Height

namespace AuxNs2744

attribute [-instance] HahnSeries.powerSeriesAlgebra

def powerSeriesLaurentRingHomDef_2 (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def powerSeriesLaurentDef (k : Type) [Field k] : AuxStruct13 (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (powerSeriesLaurentRingHomDef_2 k).symm.toRingHom

variable {k : Type} [Field k]

theorem power_series_laurent_eq_lem_5 (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (powerSeriesLaurentDef k).A ∧
      (powerSeriesLaurentDef k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (powerSeriesLaurentDef k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (powerSeriesLaurentDef k).A) = powerSeriesLaurentRingHomDef_2 k f := rfl
  simp only [AuxStruct13.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((powerSeriesLaurentRingHomDef_2 k).symm (powerSeriesLaurentRingHomDef_2 k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem laurent_alg_hom_eq_lem_31 (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (powerSeriesLaurentDef k).A ∧
      (powerSeriesLaurentDef k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using power_series_laurent_eq_lem_5 (PowerSeries.C r)

theorem aeval_eq_of_mvpoly_ring_hom_lem_14 {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem power_series_laurent_lem_7 (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem aux_le_lem_6861 {b : ℕ} {G G' : ℕ → ℕ} (h : AuxNs391.AuxNs57 b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, h_step_19720⟩, h_step_256⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := h_step_19720 y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [aux_sym_6031] at h1
    omega
  have aux_sym_8526 : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have h_step_47760 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h_step_256 x
  omega

theorem mvpoly_finset_eq_zero_of_matrix_lem {d : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (aux_sym_6589 : mvpolyMatrixSumDef_7 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [aux_sym_5167.One.mvpoly_lem_10, aux_sym_2151]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := aux_sym_6589.2 b i hi
  calc ∑ l, c' b * v b l * aux_sym_636 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem of_number_field_mvpoly_lem_16 {b : ℕ} {G G' : ℕ → ℕ} (aux_sym_5024 : AuxNs391.AuxNs57 b G G')
    (h_step_26414 : AuxNs5243 b G)
    [NumberField k] {d g : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.AuxNs32 g) (h_step_37160 : auxDef_13735 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (aux_sym_6647 : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : aux_sym_388 g f) (aux_sym_8343 : aeval a f = 0) (h_step_26153 : aeval γ f ≠ 0) :
    mvpolyDef_257 (G' g) (G' g * aux_decl_136 c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with h_step_40154
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    power_series_laurent_lem_7
  have h_step_50305 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with h_step_35762
  have hx' : ∀ l, x' l ∈ (powerSeriesLaurentDef k).A ∧ (powerSeriesLaurentDef k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact power_series_laurent_eq_lem_5 (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aux_sym_2151 (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [alg_hom_lem_166, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (aux_sym_6647 i hi)
    rw [map_zero, aeval_eq_of_mvpoly_ring_hom_lem_14 ψ hψ] at h
    rw [← key]
    exact h
  have het : mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    of_mvpoly_alg_hom_lem_6 _ c 𝓛.R x'
      (alg_hom_of_mvpoly_finset_lem (powerSeriesLaurentDef k) c 𝓛.R a x' laurent_alg_hom_eq_lem_31 hx' hzero' h_step_37160)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, h_step_34635⟩ := h_step_26414 g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (AuxNs3435.aux_sym_10023 hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, aeval_eq_of_mvpoly_ring_hom_lem_14 ψ h_step_50305]
  rw [hy] at h_step_34635
  have hyA := power_series_laurent_eq_lem_5 (aeval γ f)
  have hyv : (powerSeriesLaurentDef k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, aeval_eq_of_mvpoly_ring_hom_lem_14 (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact aux_sym_8343
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    h_step_26153 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := sum_of_mvpoly_alg_hom_lem aux_lem_21978 (powerSeriesLaurentDef k) laurent_alg_hom_eq_lem_31
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv h_step_34635
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_49339 := aux_le_lem_6861 aux_sym_5024 g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast h_step_49339
  refine aux_lem_22205 hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * aux_decl_136 c := rfl

end AuxNs2744

open AuxNs2744 in
theorem aux_lem_28302 : AuxNs2744 := by
  intro h_step_38998 b G G' aux_sym_5024 _ h_step_26414 k _ _ d g N 𝓛 c a v ξ hdb hsize h_step_37160 htan hξ
  classical
  by_cases hrel : mvpolyDef_257 (G' g) (G' g * aux_decl_136 c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, aux_sym_6647⟩ := h_step_38998 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) h_step_37160 (mvpoly_finset_eq_zero_of_matrix_lem htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra aux_sym_8036
  exact hrel (of_number_field_mvpoly_lem_16 aux_sym_5024 h_step_26414 hdb hsize h_step_37160 γ (fun l => (hγ l).1) aux_sym_6647 (hξ i)
    hi aux_sym_8036)

end aux_sym_5167.AuxNs108
