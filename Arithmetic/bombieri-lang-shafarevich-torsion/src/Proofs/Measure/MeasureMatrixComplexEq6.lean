import Proofs.Measure.MeasureIntegralMatrixLe

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_4117
variable {n : ℕ}

theorem aux_decl_204 {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem of_complex_lem_846 {g g' : E n → aux_sym_5046 n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : complexEventuallyNhdsDef_26 g θ y₀) (q : complexEventuallyNhdsDef_26 g' θ' y₀) :
    complexEventuallyNhdsDef_26 (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold complexEventuallyNhdsDef_26 at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => aux_decl_204 a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := q.2 j k
  unfold aux_decl_11 at p1 aux_sym_1323 ⊢
  unfold aux_sym_874 at p2 aux_sym_1492 ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 aux_sym_1323 aux_sym_1492 ⊢
  exact ⟨by linear_combination p1 + a * aux_sym_1323, by linear_combination p2 + a * aux_sym_1492⟩

theorem aux_lem_32875 (y₀ : E n) : complexEventuallyNhdsDef_26 (fun _ => (0 : aux_sym_5046 n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [aux_decl_11, aux_sym_874]⟩

theorem eq_of_complex_lem_484 {Z : AuxNs6851 n} (g g' : Z.M → aux_sym_5046 n) (a : ℂ) (c : AuxStruct121 n Z.M) :
    auxDef_9352 (fun x => g x + a • g' x) c = fun y => auxDef_9352 g c y + a • auxDef_9352 g' c y := by
  funext y
  simp only [auxDef_9352, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem aux_lem_22072 {Z : AuxNs6851 n} (c : AuxStruct121 n Z.M) : auxDef_9352 (fun _ => (0 : aux_sym_5046 n)) c = fun _ => 0 := by
  funext y
  simp only [auxDef_9352, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : AuxNs6851 n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M) (g₀ : Z₀.M → aux_sym_5046 n) (g : Z.M → aux_sym_5046 n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (aux_sym_10320 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), complexEventuallyNhdsDef_26 (auxDef_9352 g₀ c₀) aux_sym_10320 (c₀ x) ∧ complexEventuallyNhdsDef_26 (auxDef_9352 g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ complexDef_633 η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (aux_sym_9322 j ∘L aux_sym_79 c₀ (aux_decl_16 Φ c) y) - ∑ j, aux_sym_10320 y j • aux_sym_9322 j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : AuxStruct121 n Z₀.M} {c : AuxStruct121 n Z.M}

theorem of_complex_lem_375 {g₀ g₀' : Z₀.M → aux_sym_5046 n} {g g' : Z.M → aux_sym_5046 n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨aux_sym_10320, θ, ψ, p1, p2, aux_sym_838⟩ := p
  obtain ⟨h_step_19992, θ', ψ', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q
  refine ⟨fun y => aux_sym_10320 y + a • h_step_19992 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [eq_of_complex_lem_484]; exact of_complex_lem_846 a p1 aux_sym_1323
  · rw [eq_of_complex_lem_484]; exact of_complex_lem_846 a p2 aux_sym_1492
  filter_upwards [aux_sym_838, aux_sym_4257] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : complexDef_633 (fun x => η x + a • η' x) c₀ y = complexDef_633 η c₀ y + a • complexDef_633 η' c₀ y := rfl
  rw [e, p.2, q.2, aux_decl_204 a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem aux_lem_70 : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [aux_lem_22072]; exact aux_lem_32875 _
  · rw [aux_lem_22072]; exact aux_lem_32875 _
  · simp [complexDef_633]

theorem sum_mem_of_complex_finset_lem_15 {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → aux_sym_5046 n} {g : ι → Z.M → aux_sym_5046 n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using aux_lem_70
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using of_complex_lem_375 1 (h i) ih

theorem aux_decl_266 {A B : aux_sym_5046 n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem aux_sym_1035 {ι : Type} (s : Finset ι) {A : ι → aux_sym_5046 n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end aux_sym_4117

open aux_sym_4117 in
theorem aux_lem_30541 : AuxStruct228 → auxDef_7306 → integralDetComplexDef_3 → detComplexContinuousDef_3 → integralDetSumDef := by
  intro h aux_sym_7136 aux_sym_5985 aux_sym_7769 n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M), complexDerivDef_28 c₀ ∧ complexDerivDef_28 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, aux_sym_10320, θ, ψ, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, aux_sym_6438, sum_mem_of_complex_finset_lem_15 _ fun i => hξ i x c₀ c a1 a2 a3 aux_sym_6438, aux_sym_10320, θ, ψ, aux_sym_6135⟩
  have cont : ∀ {g : E n → aux_sym_5046 n} {θ y}, complexEventuallyNhdsDef_26 g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := aux_sym_7769 n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨aux_sym_10320, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := aux_sym_7769 n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, aux_sym_6438, ⟨aux_sym_10320, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, aux_sym_6438, cont p⟩
  haveI := K.aux_sym_10069.1
  haveI := K₀.aux_sym_10069.1
  have l₀ := AuxNs3231.aux_decl_25 K₀.μ d₀
  have l := AuxNs3231.aux_decl_25 K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : auxDef_14156 Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => aux_decl_266 (aux_sym_1035 _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨aux_sym_10320, θ, ψ, p, -⟩ := of_complex_lem_375 (ε : ℂ) p q
      exact ⟨c₀, aux_sym_10320, a1, a3, p⟩⟩
  have k : auxDef_14156 Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => aux_decl_266 (aux_sym_1035 _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, aux_sym_6438, p, q⟩ := key x
      obtain ⟨aux_sym_10320, θ, ψ, -, p, -⟩ := of_complex_lem_375 (ε : ℂ) p q
      exact ⟨c, θ, a2, aux_sym_6438, p⟩⟩
  obtain ⟨h_step_9047⟩ := (h.aux_sym_3143 n V G (Z₀.aux_sym_152 _ k₀)).1
  obtain ⟨K'⟩ := (h.aux_sym_3143 n V G (Z.aux_sym_152 _ k)).1
  have v := aux_sym_7136 n V G (Z.aux_sym_152 _ k) K' (Z₀.aux_sym_152 _ k₀) h_step_9047 Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, aux_sym_6438, p, q⟩ := key x
    obtain ⟨aux_sym_10320, θ, ψ, p⟩ := of_complex_lem_375 (ε : ℂ) p q
    exact ⟨c₀, c, aux_sym_10320, θ, ψ, a1, a2, a3, aux_sym_6438, p⟩⟩
  have r₀ := (aux_sym_5985 n V G Z₀ K₀ _ k₀ h_step_9047).1 (fun _ => 1) continuous_const
  have r₁ := (aux_sym_5985 n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end aux_sym_7646.aux_sym_8701
