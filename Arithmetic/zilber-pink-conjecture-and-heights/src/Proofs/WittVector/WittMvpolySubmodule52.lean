module
public import Proofs.WittVector.WittMvpolyRingHom16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs1871

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def auxDef_6818 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem aux_lem_25494 (σ : ℤ) (t : Fin 3) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (if t = 1 then 0 else σ) m (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < auxDef_2553 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : aux_sym_384 (auxDef_2553 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t).coeff j = X w := by
    rw [aux_sym_3790, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * auxDef_6818 p m w := by
    by_cases ht : t = 1 <;> simp [auxDef_6818, w, ht]
  rw [hc, hw]
  exact aux_sym_6310.aux_mem_lem_2527 (R := K) (fun v => σ * auxDef_6818 p m v) w

private theorem witt_ring_hom_lem_2 (σ : ℤ) (θ : WittVector p K) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) 0 m (WittVector.map (C : K →+* AuxStruct4 K (auxDef_2553 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

private theorem of_witt_lem_52 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (auxDef_10120 p K m θ e i) := by
  have h0 := aux_lem_25494 (p := p) (K := K) (m := m) σ 0
  have h1 := aux_lem_25494 (p := p) (K := K) (m := m) σ 1
  have h2 := aux_lem_25494 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_ring_hom_lem_2 σ θ).mul h0).aux_lem_439 (zero_add σ)
  have hl := ((h1.pow e).mul h2).aux_lem_439 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem finsupp_sum_eq_of_witt_lem {θ : WittVector p K} {e : ℕ} {a : aux_sym_87 (auxDef_2553 2 (m + 1))} {c : K}
    {b : aux_sym_87 (auxDef_2553 3 (m + 1))} (hb : b ∈ (ev K _ (auxDef_10120 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (auxDef_6818 p m) b = ∑ i, (aux_sym_8248 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (auxDef_6818 p m) b ≤ σ * ∑ i, (aux_sym_8248 p a i : ℤ) := by
    intro σ
    have aux_sym_398 : ev K _ (auxDef_10120 p K m θ e) (monomial a c) ∈
        (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v).F (σ * ∑ i, (aux_sym_8248 p a i : ℤ)) := by
      refine mem_of_alg_hom_coeff_lem_2 (K := K) (dep := auxDef_2553 2 (m + 1)) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (aux_sym_6310.aux_mono_lem_153 _)
        (fun c => ?_) (z := auxDef_10120 p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c
      · exact of_witt_lem_52 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 aux_sym_398 b hb
    have hσ : Finsupp.weight (fun v => σ * auxDef_6818 p m v) b = σ * Finsupp.weight (auxDef_6818 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem finsupp_sum_eq_lem_18 (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = ∑ i, aux_sym_8248 p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [aux_sym_8248]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [aux_sym_8248, aux_sym_8158, Finsupp.weight_single]
    · intro i _ hi
      simp [aux_sym_8248, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem finsupp_mem_of_witt_lem {θ : WittVector p K} {e : ℕ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))}
    {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {b : aux_sym_87 (auxDef_2553 3 (m + 1))}
    (hb : b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a : ℤ) =
      Finsupp.weight (auxDef_6818 p m) b + Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_50472⟩ := aux_eq_lem_3130 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsupp_sum_eq_of_witt_lem hb', finsupp_sum_eq_lem_18, finsupp_sum_eq_lem_18, h_step_50472]
  simp [Finset.sum_add_distrib]

private theorem mem_of_witt_lem_21 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : AuxStruct4 K (auxDef_2553 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ wittSubmoduleComapDef p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a ≠ N) :
    P ∈ wittSubmoduleComapDef p K m θ e g := by
  simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (b (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (b (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (auxDef_10120 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsupp_mem_of_witt_lem hb
    obtain ⟨a', ha', hd'⟩ := finsupp_mem_of_witt_lem hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end AuxNs1871

open AuxNs1871 in
theorem aux_lem_22338 : AuxNs1871 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_step_12352 : ∀ a ∈ (P - P₁).support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [wittSubmoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨aux_sym_6919.2 fun a ha => aux_sym_6919.1 h.1 a (hsupp a ha).2, fun v e he aux_sym_3326 => ?_⟩
  refine mem_of_witt_lem_21 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_step_12352
  rw [add_sub_cancel]
  exact h.2 v e he aux_sym_3326

end aux_sym_5167.AuxNs477.aux_sym_9507
