module

public import Proofs.Measure.MeasureZmodPrime63
import Proofs.Measure.MeasureLinIndepZmod
import Proofs.Measure.MeasureZmodPrime85
import Proofs.Measure.MeasurableMeasureIntegrable94

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open AuxNs112
def AuxNs2619.aux_sym_81 {G G' : Type} [Group G] [Group G'] {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T) (ρ : G' →* G) :
    AuxNs2619 𝒰 (S.aux_sym_81 ρ) (T.aux_sym_81 ρ) :=
  { toExt := E.toExt.aux_sym_81 ρ, U := E.U, U' := E.U', fld_1157 := E.fld_1157, fld_2560 := E.fld_2560, aux_sym_8744 := E.aux_sym_8744
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem AuxNs458.aux_decl_133 {N : I → aux_sym_3844.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    AuxNs458 𝒰 fun i => (x i).aux_decl_133 A :=
  AuxNs6010.AuxNs2532.aux_lem_33218 (.of_forall fun i => aux_sym_6440.of_nnreal_lem_371 (x i) A)
theorem AuxStruct134.tendsto_nhds_lem_254 {N : I → aux_sym_3844.{0} K} {Ω} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1) {x}
    (hx : AuxNs458 𝒰 x) : Tendsto (fun i => aux_sym_2804 (x i)) 𝒰 (𝓝 (aux_sym_2804 (U.lim x))) := by
  have hsq := (U.tendsto_nhds_lem_260 h hx hx).sqrt
  simpa only [aux_sym_2604, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), aux_sym_2804] using hsq
namespace AuxNs2619
variable {G : Type} [Group G] {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T) {x : I → S.src.M.F}
  (hx : AuxNs458 𝒰 x)
include hx
theorem tendsto_nhds_lem_30 (y : S.src.M.F) :
    Tendsto (fun n => aux_sym_6129 (x n) y) 𝒰 (𝓝 (aux_sym_6129 (E.U.lim x) (E.i.aux_sym_4638 y))) := by
  rw [E.aux_eq_lem_9457]
  exact E.U.tendsto_nhds_lem_260 (fun _ => S.src.one) hx (AuxNs458.const y)
theorem aux_eq_lem_4555 (y : S.src.M.F) :
    AuxNs458 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.aux_sym_4638 y := by
  rw [E.aux_eq_lem_9457]
  exact ⟨AuxNs458.box (fun _ => S.src.one) hx (AuxNs458.const y),
    E.U.aux_eq_lem_11431 (fun _ => S.src.one) hx (AuxNs458.const y)⟩
theorem tendsto_nhds_lem_219 (y y' : S.src.M.F) :
    Tendsto (fun n => aux_sym_3781 y y' (x n)) 𝒰 (𝓝 (aux_sym_3781 (E.i.aux_sym_4638 y) (E.i.aux_sym_4638 y') (E.U.lim x))) :=
  ((E.tendsto_nhds_lem_30 hx y).add (E.tendsto_nhds_lem_30 hx y')).neg
theorem tendsto_nhds_lem_56 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).aux_decl_133 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).aux_decl_133 A))) := by
  rw [← E.U.eq_of_nnreal_lem_91 (fun _ => S.src.one) A hx]
  exact E.U.tendsto_nhds_lem_268 (fun _ => S.src.one) hx (AuxNs458.aux_decl_133 x A)
end AuxNs2619
end Ultra
variable [IsAlgClosed K]
theorem tendsto_nhds_of_zmod_lem_3 {N : I → aux_sym_3844.{0} K} {Ω} (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, AuxNs458 𝒰 (z s)) :
    Tendsto (fun i => aux_sym_10836 fun s => z s i) 𝒰 (𝓝 (aux_sym_10836 fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  have hy : ∀ v ∈ Finset.univ.map (aux_sym_138 (K := K) p), aux_sym_10033.AuxNs2532 𝒰 (z (Function.invFun (aux_sym_138 p) v)) :=
    fun _ _ => hz _
  have ht := aux_lem_633 p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := aux_eq_lem_14147 p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [aux_sym_10836, aux_sym_6767, e] using U.tendsto_nhds_lem_254 h ht
variable {S T : AuxNs3481 K (AuxNs6406 p)} (E : AuxNs2619 𝒰 S T) {X : AuxNs112 S.src.a} {ε : I → ℝ}
open MeasureZmodNs104
omit [IsAlgClosed K] in
private theorem AuxNs473.aux_eq_lem_3532 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {η : ℝ} (Φ : AuxNs473 X η)
    {j} (hj : j ≠ 0) : (Φ.H j).aux_decl_3 = Φ.H₀.aux_decl_3 := by
  obtain ⟨g, rfl⟩ := AuxNs5822.aux_lem_16621 hj
  rw [← Φ.fld_2958 g _ (aux_ne_zero_lem_5 0)]
  exact aux_sym_3844.aux_eq_lem_3425 _ _ _
omit [IsAlgClosed K] in
private theorem of_tendsto_nhds_lem_22 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) {j} (hj : j ≠ 0) :
    AuxNs458 𝒰 fun n => (Φ n).H j := by
  refine AuxNs458.aux_lem_19640 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => AuxNs473.aux_eq_lem_3532 (Φ n) hj
  refine (AuxNs458.const (𝒰 := 𝒰) X.auxDef_10489 (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem AuxNs473.eq_of_tendsto_nhds_lem_12 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) :
    ∃ Φ' : AuxNs473 (X.aux_decl_668 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.aux_sym_127 = 1 := fun _ => S.src.one
  have t₀ := of_tendsto_nhds_lem_22 hε Φ (aux_ne_zero_lem_5 (p := p) 0)
  have hz := fun s =>
    E.aux_eq_lem_4555 (of_tendsto_nhds_lem_22 hε Φ (ne_zero_of_zmod_lem_21 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    fld_2958 g j hj := by
      rw [E.aux_eq_lem_13758 _ (of_tendsto_nhds_lem_22 hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).fld_2958 g j hj)
    aux_sym_6056 c j hc := congrArg E.U.lim (funext fun n => (Φ n).aux_sym_6056 c j hc)
    tail A := by
      rw [aux_eq_lem_6171, dist_eq_of_nnreal_lem_4, add_zero]
      exact le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_56 t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [aux_eq_lem_6171, aux_eq_lem_3315]
      exact le_of_tendsto_of_tendsto' (((E.U.tendsto_nhds_lem_254 one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_nhds_lem_186 one t₀).abs hε fun n => (Φ n).mean
    aux_sym_4773 i hi := le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_219 t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).aux_sym_4773 i hi
    fld_227 := by
      have := (((E.tendsto_nhds_lem_30 t₀ (X.f 0)).add (E.tendsto_nhds_lem_30 t₀ (X.f 1))).sub_const
        ((p + 1) * aux_sym_2804 (X.f 0) ^ 2)).abs
      rw [show (X.aux_decl_668 E.i).f 0 = E.i.aux_sym_4638 (X.f 0) from rfl, aux_eq_lem_3315]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).fld_227
    aux_sym_3472 := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendsto_nhds_of_zmod_lem_3 E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).aux_sym_3472
      simp only [fun s => (hz s).2, aux_lem_5346] at key
      rw [aux_eq_lem_10104]
      simpa only [AuxNs112.f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, aux_eq_lem_3315] using key }, fun _ => rfl⟩
theorem AuxNs473.aux_lem_21994 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, AuxNs473 X (ε n)) :
    ∃ Φ' : AuxNs473 (X.aux_decl_668 E.i) 0,
      (AuxNs458 𝒰 (fun n => (Φ n).aux_sym_3452) ∧ Φ'.aux_sym_3452 = E.U.lim fun n => (Φ n).aux_sym_3452) ∧
      (AuxNs458 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AuxNs5286 G (ε n)) → Φ'.AuxNs5286 (G.aux_decl_668 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).AuxNs11 (ε n) Z) → Φ'.AuxNs11 0 (E.i.aux_sym_4638 Z)) ∧
      ∀ Y, (∀ n, (Φ n).aux_sym_384 (ε n) Y) → Φ'.aux_sym_384 0 (Y.aux_decl_668 E.i) := by
  obtain ⟨Φ', h_step_43071⟩ := AuxNs473.eq_of_tendsto_nhds_lem_12 E hε Φ
  have t₀ := of_tendsto_nhds_lem_22 hε Φ (aux_ne_zero_lem_5 (p := p) 0)
  have h_step_265 : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := h_step_43071 _
  have tb := E.U.aux_eq_lem_336 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).aux_sym_8974)
    (fun k n => AuxNs473.aux_eq_lem_3532 (Φ n) (aux_ne_zero_lem_5 k)) (by simp only [← h_step_43071]; exact Φ'.aux_sym_8974)
  have hb := E.aux_eq_lem_4555 tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.aux_eq_lem_4555 t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z aux_sym_5944 hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← h_step_43071] at tb
    simp only [AuxNs473.aux_sym_3452, AuxNs473.b]
    rw [hb.2, tb.2, aux_lem_5346]
    rfl
  · simp only [AuxNs473.sig, hs.2, aux_lem_5346, aux_eq_lem_1391, h_step_265]
  · rw [h_step_265]
    exact le_of_tendsto_of_tendsto' (E.tendsto_nhds_lem_219 t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.auxDef_9106 0 Z := (aux_lem_13510 E.i.hom (E.i.aux_sym_6360 Unit)).1 hk
    simp only [aux_eq_lem_16360, aux_eq_lem_3308, aux_eq_lem_3315, h_step_265]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendsto_nhds_lem_30 t₀ Z) fun n => aux_sym_5944 n hk'
  · have hk' : X.auxDef_9106 0 (Y.f 0) := (aux_lem_13510 E.i.hom (E.i.aux_sym_6360 Unit)).1 hk
    simp only [aux_eq_lem_10104, AuxNs112.f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, ← aux_eq_lem_2898, aux_eq_lem_3315, h_step_265]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendsto_nhds_lem_30 t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end aux_sym_4249.aux_sym_1256
