module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureZmodFilter

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249.aux_sym_1256 (AuxNs4788 AuxNs2909 aux_sym_1797 aux_sym_2902 aux_sym_253 aux_sym_7019)

namespace AuxNs889

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def aux_decl_629 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem sum_eq_lem_728 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    aux_decl_629 a f x = x + ∑ k, f k x • a k := by
  simp [aux_decl_629]

theorem aux_eq_lem_13970 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : aux_decl_629 a f (aux_decl_629 b f x) = aux_decl_629 (a + b) f x := by
  simp only [sum_eq_lem_728, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem aux_eq_lem_16214 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : aux_decl_629 0 f x = x := by
  simp [sum_eq_lem_728]

def aux_sym_4519 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (aux_decl_629 a f) (aux_decl_629 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, aux_eq_lem_13970 (fun j k => by simp [h]), add_neg_cancel, aux_eq_lem_16214]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, aux_eq_lem_13970 h, neg_add_cancel, aux_eq_lem_16214]; rfl)

def eventuallyFilterFinsuppDef (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : AuxNs4788 R :=
  ⟨aux_sym_4519 a f h, hf.mono fun n hn => by simp [aux_sym_4519, sum_eq_lem_728, hn]⟩

theorem sum_eq_of_eventually_filter_lem (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (eventuallyFilterFinsuppDef a f h hf).1 x = x + ∑ k, f k x • a k :=
  sum_eq_lem_728 a f x

theorem eq_of_eventually_filter_lem_6 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (eventuallyFilterFinsuppDef a f h hf).1 x 0 = x 0 := by
  rw [sum_eq_of_eventually_filter_lem]
  simp [ha]

theorem aux_lem_31689 [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (aux_sym_10642 : ∀ k, v k 0 = 0)
    (h_step_43690 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_step_20513 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : AuxNs4788 R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_step_20513]
  let E₁ := eventuallyFilterFinsuppDef v f h1 hf1
  let E₂ := eventuallyFilterFinsuppDef (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, eq_of_eventually_filter_lem_6 _ _ _ _ (fun k => by simp [hc0 k]),
      eq_of_eventually_filter_lem_6 _ _ _ _ aux_sym_10642]
  · rw [hmul, sum_eq_of_eventually_filter_lem, sum_eq_of_eventually_filter_lem]
    simp [f, h_step_43690, hc0]
  · rw [hmul, sum_eq_of_eventually_filter_lem, sum_eq_of_eventually_filter_lem]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_step_20513, hd]

theorem aux_eq_lem_8836 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => aux_sym_8036 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [aux_sym_4249.aux_sym_1256.aux_sym_297, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem card_le_lem_125 (A : Type) [Fintype A] (k : A) : 0 < aux_sym_6703 A k ∧ aux_sym_6703 A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem aux_iff_lem_2005 {p m : ℕ} (x : aux_sym_7019 p m) : x ∈ aux_sym_4249.AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 ↔ x 0 = 0 := by
  have : aux_sym_4249.AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl h_step_17229 => hl (h_step_17229 ▸ h0)⟩

end AuxNs889

theorem aux_lem_16926 : AuxNs889 := by
  intro p _ m A A' _ _ _ _ Z L _ h_step_10613
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := AuxNs889.aux_eq_lem_8836 h_step_10613 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => aux_sym_6703 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (aux_sym_6703 A).injective (by simpa [c] using h)
  have hA := AuxNs889.card_le_lem_125 A
  have hA' := AuxNs889.card_le_lem_125 A'
  have h_step_54585 : ∀ j k, aux_sym_6703 A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have h_step_10045 : ∀ β k, aux_sym_6703 A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_step_35753, hS⟩ := AuxNs889.aux_lem_31689 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (aux_sym_6703 A k) 1) (fun j => Finsupp.lapply (aux_sym_6703 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [h_step_54585 j k]) (fun j k => by simp [Ne.symm (h_step_54585 j k)])
    (fun j k => by simp [Finsupp.single_apply, (aux_sym_6703 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (aux_sym_6703 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (aux_sym_6703 A' β)
  have aux_sym_6589 : ∀ k l, (∀ β, aux_sym_6703 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (aux_sym_6703 A' β) := fun j x => by simp [ψ]
  have h_step_48820 : ∀ k β, v k (aux_sym_6703 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (aux_sym_6703 A').injective.eq_iff]
  have h_step_17786 : ∀ β, aux_sym_6703 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, aux_sym_4786, h_step_39840, hT⟩ := AuxNs889.aux_lem_31689 v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => aux_sym_6589 k 0 h_step_17786)
    (fun j => by simp [hψ, h_step_17786])
    (fun j k => aux_sym_6589 j _ fun β => h_step_10045 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (h_step_10045 β k)])
    (fun j k => by
      rw [hψ]
      simp only [h_step_48820, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ aux_sym_6703 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have h_step_38964 : ∀ k, S.1.symm (Finsupp.single (aux_sym_6703 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_step_53117 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, aux_sym_4786, h_step_53117]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_step_35753.symm, h_step_39840]
  · ext x
    simp only [aux_sym_4249.AuxNs4096.aux_sym_192, Submodule.mem_map, AuxNs889.aux_iff_lem_2005]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [h_step_38964, hT]

end aux_sym_10207.AuxNs2450.AuxNs4129
