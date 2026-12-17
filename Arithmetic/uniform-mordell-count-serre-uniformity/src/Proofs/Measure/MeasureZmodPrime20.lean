module

public import Proofs.Measure.MeasureZmodPrime5
import Proofs.Measure.MeasureZmodPrime12
import Proofs.Measure.MeasureZmodPrime18
import Proofs.Measure.MeasureIntegrableIntegral19

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open AuxNs112
def AuxNs2619.aux_sym_81 {G G' : Type} [Group G] [Group G'] {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T) (ρ : G' →* G) :
    AuxNs2619 𝒰 (S.aux_sym_81 ρ) (T.aux_sym_81 ρ) :=
  { toExt := E.toExt.aux_sym_81 ρ, U := E.U, U' := E.U', fld_1157 := E.fld_1157, fld_2560 := E.fld_2560, aux_sym_8744 := E.aux_sym_8744
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem AuxNs458.aux_decl_133 {N : I → aux_sym_3844.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : AuxNs458 𝒰 fun i => (x i).aux_decl_133 A :=
  AuxNs6010.AuxNs2532.aux_lem_33218 (.of_forall fun i => aux_sym_6440.of_nnreal_lem_371 (x i) A)
theorem AuxStruct134.tendsto_nhds_lem_254 {N : I → aux_sym_3844.{0} K} {Ω} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1) {x} (hx : AuxNs458 𝒰 x) :
    Tendsto (fun i => aux_sym_2804 (x i)) 𝒰 (𝓝 (aux_sym_2804 (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  rw [← lim x hx]
  exact (V.auxDef_7650 Unit).tendsto_nhds_lem_254 hx
namespace AuxNs2619
variable {G : Type} [Group G] {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T) {x : I → S.src.M.F} (hx : AuxNs458 𝒰 x)
include hx
theorem tendsto_nhds_lem_30 (y : S.src.M.F) : Tendsto (fun n => aux_sym_6129 (x n) y) 𝒰 (𝓝 (aux_sym_6129 (E.U.lim x) (E.i.aux_sym_4638 y))) :=
  E.aux_eq_lem_9457 y ▸ E.U.tendsto_nhds_lem_260 (fun _ => S.src.one) hx (AuxNs458.const y)
theorem aux_eq_lem_4555 (y : S.src.M.F) :
    AuxNs458 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.aux_sym_4638 y :=
  ⟨hx.box (fun _ => S.src.one) (AuxNs458.const y), E.aux_eq_lem_9457 y ▸ E.U.aux_eq_lem_11431 (fun _ => S.src.one) hx (AuxNs458.const y)⟩
theorem tendsto_nhds_lem_219 (y y' : S.src.M.F) :
    Tendsto (fun n => aux_sym_3781 y y' (x n)) 𝒰 (𝓝 (aux_sym_3781 (E.i.aux_sym_4638 y) (E.i.aux_sym_4638 y') (E.U.lim x))) :=
  ((E.tendsto_nhds_lem_30 hx y).add (E.tendsto_nhds_lem_30 hx y')).neg
theorem tendsto_nhds_lem_56 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).aux_decl_133 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).aux_decl_133 A))) :=
  E.U.eq_of_nnreal_lem_91 (fun _ => S.src.one) A hx ▸ E.U.tendsto_nhds_lem_268 (fun _ => S.src.one) hx (AuxNs458.aux_decl_133 x A)
end AuxNs2619
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendsto_nhds_of_zmod_lem_3 {N : I → aux_sym_3844.{0} K} {Ω} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, AuxNs458 𝒰 (z s)) :
    Tendsto (fun i => aux_sym_10836 fun s => z s i) 𝒰 (𝓝 (aux_sym_10836 fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  have aux_sym_6996 : ∀ v ∈ Finset.univ.map (aux_sym_138 (K := K) p), aux_sym_6440.AuxNs2532 𝒰 (z (Function.invFun (aux_sym_138 p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), aux_sym_10836, aux_sym_6767]
  rw [aux_eq_lem_14147 p _ _ V (fun i => (h i).le) _ aux_sym_6996]
  exact (V.auxDef_7650 Unit).tendsto_nhds_lem_254 (aux_lem_633 p _ _ (fun i => (h i).le) _ aux_sym_6996)
variable {S T : AuxNs3481 K (AuxNs6406 p)} (E : AuxNs2619 𝒰 S T) {X : AuxNs112 S.src.a} {ε : I → ℝ}
open MeasureZmodNs104
omit [IsAlgClosed K] in
private theorem AuxNs473.aux_eq_lem_3532 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {η : ℝ} (Φ : AuxNs473 X η) {j} (hj : j ≠ 0) :
    (Φ.H j).aux_decl_3 = Φ.H₀.aux_decl_3 := by
  obtain ⟨g, rfl⟩ := AuxNs5822.aux_lem_16621 hj
  rw [← Φ.fld_2958 g _ (aux_ne_zero_lem_5 0)]
  exact aux_sym_3844.aux_eq_lem_3425 _ _ _
omit [IsAlgClosed K] in
private theorem of_tendsto_nhds_lem_22 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) {j} (hj : j ≠ 0) :
    AuxNs458 𝒰 fun n => (Φ n).H j := by
  refine AuxNs458.aux_lem_19640 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).aux_eq_lem_3532 hj
  obtain ⟨A, hA⟩ := AuxNs458.const (𝒰 := 𝒰) X.auxDef_10489 (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem AuxNs473.eq_of_tendsto_nhds_lem_12 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) :
    ∃ Φ' : AuxNs473 (X.aux_decl_668 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.aux_sym_127 = 1 := fun _ => S.src.one
  have h₀ := of_tendsto_nhds_lem_22 hε Φ (aux_ne_zero_lem_5 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    fld_2958 g j hj := by simp only [E.aux_eq_lem_13758 _ (of_tendsto_nhds_lem_22 hε Φ hj), fun n => (Φ n).fld_2958 g j hj]
    aux_sym_6056 c j hc := by simp only [fun n => (Φ n).aux_sym_6056 c j hc]
    tail A := by
      rw [aux_eq_lem_6171, dist_eq_of_nnreal_lem_4]
      exact le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_56 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [aux_eq_lem_6171, aux_eq_lem_3315]
      exact le_of_tendsto_of_tendsto' ((E.U.tendsto_nhds_lem_254 one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_nhds_lem_186 one h₀).abs hε fun n => (Φ n).mean
    aux_sym_4773 i hi := le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_219 h₀ _ _) hε fun n => (Φ n).aux_sym_4773 i hi
    fld_227 := by
      simp only [aux_eq_lem_16360, aux_eq_lem_3315]
      exact le_of_tendsto_of_tendsto' (((E.tendsto_nhds_lem_30 h₀ _).add (E.tendsto_nhds_lem_30 h₀ _)).sub_const _).abs hε
        fun n => (Φ n).fld_227
    aux_sym_3472 := ?_ }, fun _ => rfl⟩
  have label := fun s => E.aux_eq_lem_4555 (of_tendsto_nhds_lem_22 hε Φ (ne_zero_of_zmod_lem_21 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendsto_nhds_of_zmod_lem_3 E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, aux_lem_5346] at lim
  simp only [aux_eq_lem_10104, aux_eq_lem_16360, aux_eq_lem_3315]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).aux_sym_3472
theorem AuxNs473.aux_lem_21994 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) :
    ∃ Φ' : AuxNs473 (X.aux_decl_668 E.i) 0,
      (AuxNs458 𝒰 (fun n => (Φ n).aux_sym_3452) ∧ Φ'.aux_sym_3452 = E.U.lim fun n => (Φ n).aux_sym_3452) ∧
      (AuxNs458 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AuxNs5286 G (ε n)) → Φ'.AuxNs5286 (G.aux_decl_668 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).AuxNs11 (ε n) Z) → Φ'.AuxNs11 0 (E.i.aux_sym_4638 Z)) ∧
      ∀ Y, (∀ n, (Φ n).aux_sym_384 (ε n) Y) → Φ'.aux_sym_384 0 (Y.aux_decl_668 E.i) := by
  obtain ⟨Φ', hH⟩ := AuxNs473.eq_of_tendsto_nhds_lem_12 E hε Φ
  have h₀ := of_tendsto_nhds_lem_22 hε Φ (aux_ne_zero_lem_5 0)
  have aux_sym_8974 : AuxNs881 fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.aux_sym_8974
  obtain ⟨h_step_24647, h_step_13825⟩ := E.U.aux_eq_lem_336 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).aux_sym_8974)
    (fun k n => (Φ n).aux_eq_lem_3532 (aux_ne_zero_lem_5 k)) aux_sym_8974
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [AuxNs473.b, hH] using h_step_13825.symm
  obtain ⟨h_step_22671, h_step_14078⟩ := E.aux_eq_lem_4555 h_step_24647 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨h_step_21856, h_step_20142⟩ := E.aux_eq_lem_4555 h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨h_step_22671, ?_⟩, ⟨h_step_21856, ?_⟩, fun G hG i hi => ?_, fun Z aux_sym_5944 hk => ?_, fun Y hY hk => ?_⟩
  · rw [AuxNs473.aux_sym_3452, hb, AuxNs112.h, aux_eq_lem_13074, ← aux_lem_5346]
    exact h_step_14078.symm
  · rw [AuxNs473.sig, AuxNs473.H₀, hH, aux_eq_lem_1391, ← aux_lem_5346]
    exact h_step_20142.symm
  · rw [AuxNs473.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_219 h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, aux_eq_lem_16360, aux_eq_lem_3308, aux_eq_lem_3315]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendsto_nhds_lem_30 h₀ Z)
      fun n => aux_sym_5944 n ((aux_iff_lem_1418 E.i).1 hk)
  · simp only [hH, aux_eq_lem_10104, aux_eq_lem_16360, aux_eq_lem_13074, ← aux_eq_lem_2898, aux_eq_lem_3315]
    exact ge_of_tendsto' (((((E.tendsto_nhds_lem_30 h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((aux_iff_lem_1418 E.i).1 hk)

end aux_sym_4249.aux_sym_1256
