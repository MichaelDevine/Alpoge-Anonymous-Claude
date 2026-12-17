module

public import Proofs.Measure.MeasureZmodPrime103
import Proofs.Measure.MeasureZmodPrime99
import Proofs.Measure.MeasureZmodPrimeLe32
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (X : AuxNs112 a)
include hM
theorem aux_eq_lem_10906 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_step_8403, ∀ j ≥ j₀, ∀ ϱ ≥ h_step_8403, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : AuxNs473 X ε, Φ.H = X.aux_sym_9834 j θ ϱ ∧ (∀ Z, Φ.AuxNs11 0 Z) ∧ (∀ Y, Φ.aux_sym_384 ε Y) ∧ Φ.AuxNs99 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := aux_le_lem_4237 (E := fun η => 2 * η * aux_sym_2804 X.auxDef_10489) (by fun_prop) (by simp) hε
  have e₂ := aux_le_lem_4237 (E := fun η => 4 * (p + 1) * η * aux_sym_2804 X.auxDef_10489) (by fun_prop)
    (by simp) hε
  have e₃ := aux_le_lem_4237 (E := fun η => (p + 1) * (2 * η * aux_sym_2804 X.auxDef_10489) +
    p * (2 * η * aux_sym_2804 (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * aux_sym_2804 X.auxDef_10489 +
      p * aux_sym_2804 (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, aux_sym_1391⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨h_step_8403, h_step_54613⟩ := eventually_atTop.1
    ((tendsto_order.1 (aux_sym_6440.tendsto_nhds_lem_263 (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, h_step_8403, fun j hj ϱ h_step_2350 θ hθ => ?_⟩
  have hF := dist_lem_20 hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [aux_sym_1391 j hj, h_step_54613 ϱ h_step_2350]⟩
  refine ⟨{
    H := aux_decl_476 X j (auxDef_3599 p X.aux_sym_2786 j θ ϱ)
    fld_2958 g v aux_sym_6589 := hF.aux_eq_lem_1082 g aux_sym_6589
    aux_sym_6056 r v hr := eq_of_zmod_lem_298 X j _ hr v
    tail A := (dist_of_nnreal_lem_3 X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [aux_eq_lem_14719, hε.le]
    mean := by simp [aux_eq_zero_lem_1830, hε.le]
    aux_sym_4773 i hi := (hF.aux_sym_4773 i hi).trans b₁
    fld_227 := hF.aux_le_lem_5825.trans b₁
    aux_sym_3472 := hF.aux_sym_3472.trans (by linarith) }, rfl, fun Z aux_sym_5944 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.aux_sym_233 aux_sym_5944
  · linarith [hF.aux_sym_353 hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (aux_sym_6881 _)) : 1 ≤ (1 + aux_sym_2804 (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using sum_le_lem_460 X j θ ϱ φ (hφ Unit) hn hk

theorem nnreal_lem_51 (j θ ϱ) : X.aux_sym_9834 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (zmodFinsetDef_13 X.aux_sym_9018).auxDef_6872 j (0 : K) (auxDef_3599 p X.aux_sym_2786 j θ ϱ) := by
  have key := of_nnreal_lem_454 (c := auxDef_3599 p X.aux_sym_2786 j θ ϱ) j (0 : K) X.aux_lem_27520
    (fun s => (X.aux_sym_9629.aux_lem_11901 s).1) (aux_lem_16353 X.aux_sym_2786 j θ ϱ (aux_lem_5773 X))
    (aux_lem_16353 X.aux_sym_2786 j θ ϱ (aux_lem_3663 X)) (1 / 2 : ℝ≥0)
  have aux_sym_10363 : (fun s => X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (zmodDef_38 (e p 0) s) := by
    funext s; rw [aux_eq_lem_748]; exact (X.nnreal_eq_lem_35 s).1
  rwa [aux_sym_10363, mul_one_div] at key

theorem nnreal_lem_13 (h : aux_sym_6440.aux_sym_9799 (X.h 1) (X.f 1)) (j θ ϱ) :
    a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.aux_sym_9834 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.aux_decl_343.V') =
      (zmodFinsetDef_13 X.aux_sym_9018).auxDef_6872 j (0 : K) (auxDef_3599 p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := zmod_eq_lem_208 (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.f 0) = X.h 1 := by rw [aux_eq_lem_2885, aux_eq_lem_9467]; rfl
  have hz' : a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.h 0) = X.f 1 := by rw [aux_eq_lem_13608, aux_eq_lem_7911]; rfl
  have h' : aux_sym_6440.aux_sym_9799 (a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.f 0))
      (a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.h 0)) := hz ▸ hz' ▸ h
  have hc := aux_eq_lem_1752 (p := p) X.aux_decl_343.aux_sym_2786 j θ ϱ (a.hom (primeDef_163 p 0 1)) (a.aux_sym_6360 (primeDef_163 p 0 1) Unit) h'
  rw [aux_eq_lem_11005 h h' hz.symm hz'.symm, nnreal_lem_51 hM X.aux_decl_343, AuxStruct247.aux_sym_4638,
    aux_lem_27447 (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have aux_sym_10363 : (fun s => aux_sym_3844.aux_decl_926 _ _ (X.aux_decl_343.aux_sym_9018 s)) = fun s => X.aux_sym_9018 (γ • s) :=
    funext (eq_of_zmod_lem_38 X hinf hγ)
  rw [aux_sym_10363, ← aux_sym_3539 (K := K) (p := p), eq_of_zmod_lem_49, hγ, mul_zero]
  rfl

theorem AuxNs473.aux_lem_28127 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : AuxNs473 X η) (c : aux_sym_10033.AuxNs66 M),
    (∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z = c.z ∧ a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z' = c.z') →
    (∀ i ≤ 1, aux_sym_6440.AuxNs5301 c.z c.z' (X.f i) ∧ aux_sym_6440.AuxNs5301 c.z c.z' (X.h i)) →
    ∃ Φ' : AuxNs473 X ε, (∀ v, Φ'.H v = c.aux_sym_10573.aux_sym_4638 (Φ.H v)) ∧ ∀ δ, Φ.AuxNs99 δ → Φ'.AuxNs99 δ := by
  have e₁ := aux_le_lem_4237 (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := aux_le_lem_4237 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv aux_sym_10934 => ?_⟩
  have hc : AuxNs95 X c := ⟨inv, aux_sym_10934⟩
  refine ⟨{
    H := fun v => c.aux_sym_10573.aux_sym_4638 (Φ.H v)
    fld_2958 g v aux_sym_6589 := by rw [hc.aux_eq_lem_3265, Φ.fld_2958 g v aux_sym_6589]
    aux_sym_6056 r v hr := by rw [Φ.aux_sym_6056 r v hr]
    tail A := by
      have e := aux_sym_6440.integral_dist_eq_of_nnreal_lem A (c.aux_sym_10573.aux_sym_4638 Φ.H₀)
      rw [aux_eq_lem_8936, ← aux_sym_6440.integral_dist_eq_of_nnreal_lem, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [aux_eq_lem_5348]; linarith [Φ.norm]
    mean := by rw [aux_eq_lem_5575]; linarith [Φ.mean]
    aux_sym_4773 i hi := (hc.aux_sym_4773 Φ i hi).trans (by linarith)
    fld_227 := (hc.aux_le_lem_5825 Φ).trans (by linarith)
    aux_sym_3472 := (hc.aux_sym_3472 Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (aux_le_lem_7310 c φ (hφ Unit) hn hk _)⟩

end aux_sym_4249.aux_sym_1256
