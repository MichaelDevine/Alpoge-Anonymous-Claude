module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs6018
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_24287 {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem aeval_lem_55 (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  aux_lem_24287 (aeval_mem_adjoin_singleton k u)

theorem aeval_mem_of_poly_lem_15 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def auxDef_10480 (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem aux_lem_9886 {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (aux_lem_24287
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem aux_le_lem_6419 {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    auxDef_10480 k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold auxDef_10480
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem aux_lem_29392 {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ auxDef_10480 k t f) := by
  classical
  have hex := aux_exists_lem_543 ht hf
  unfold auxDef_10480
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem aux_iff_lem_615 {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ auxDef_10480 k t f ≤ D :=
  ⟨aux_le_lem_6419, aux_lem_9886 (aux_lem_29392 ht hf)⟩

theorem eq_zero_of_alg_hom_lem_16 (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (aux_lem_24287 (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (aux_lem_11664 ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have h_step_20935 : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have aux_sym_8200 := (aux_lem_24287
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at aux_sym_8200
  exact aux_lem_11664 ht
    (aux_lem_24287 (Algebra.self_mem_adjoin_singleton k t)) h_step_20935

variable {ι : Type} [Fintype ι]

structure AuxNs4343 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  aux_sym_2770 : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem aux_eq_lem_11664 (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem AuxNs4343.lin_indep_lem {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : AuxNs4343 k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.aux_sym_2770 _ hy
  have h_step_15471 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have aux_sym_8175 : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem aux_sym_8175) (aeval_mem_of_poly_lem_15 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [aux_eq_lem_11664, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem eq_of_poly_lin_indep_lem {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), aeval_mem_of_poly_lem_15 t _⟩ : k⟮t⟯)) (by
      simp only [aux_eq_lem_11664, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem AuxNs4343.aux_lem_610 {t : K} {ω : ι → K} (hω : AuxNs4343 k t ω) (e : ι ≃ ι) :
    AuxNs4343 k t (ω ∘ e) where
  integral l := hω.integral (e l)
  aux_sym_2770 f hf := by
    obtain ⟨c, hc⟩ := hω.aux_sym_2770 f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem AuxNs4343.aux_lem_416 [DecidableEq ι] {t : K} {ω : ι → K} (hω : AuxNs4343 k t ω)
    (aux_sym_7933 : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    AuxNs4343 k t (Function.update ω aux_sym_7933
      (algebraMap k K a * ω aux_sym_7933 + ∑ l ∈ univ.erase aux_sym_7933, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l aux_sym_7933 with rfl | hl
    · rw [Function.update_self]
      refine ((aux_lem_24287 (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (aeval_lem_55 t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  aux_sym_2770 f hf := by
    obtain ⟨c, hc⟩ := hω.aux_sym_2770 f hf
    let c0 : k[X] := C a⁻¹ * c aux_sym_7933
    refine ⟨Function.update (fun l => c l - c0 * q l) aux_sym_7933 c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ aux_sym_7933), ← Finset.add_sum_erase _ _ (mem_univ aux_sym_7933)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase aux_sym_7933, aeval t (Function.update (fun l => c l - c0 * q l) aux_sym_7933 c0 x) *
        Function.update ω aux_sym_7933 (algebraMap k K a * ω aux_sym_7933 + ∑ l ∈ univ.erase aux_sym_7933, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase aux_sym_7933, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c aux_sym_7933) := by
      change aeval t (C a⁻¹ * c aux_sym_7933) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω aux_sym_7933) * hc0

theorem AuxNs4343.aux_sym_4519 {t : K} {ω : ι → K} (hω : AuxNs4343 k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    AuxNs4343 k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((aeval_lem_55 t _).mul (hω.integral j))
  aux_sym_2770 f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.aux_sym_2770 f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem aeval_of_poly_lem_8 {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + auxDef_10480 k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + auxDef_10480 k t w := ⟨E - auxDef_10480 k t w, by omega⟩
  have h_step_42058 : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + auxDef_10480 k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ auxDef_10480 k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, aeval_eq_of_poly_lem_63 ht h_step_42058]
  exact (aeval_lem_55 _ _).mul (aux_lem_29392 ht hw)

theorem aux_eq_zero_lem_1026 (t : K) : auxDef_10480 k t (1 : K) = 0 :=
  Nat.le_zero.1 (aux_le_lem_6419 (D := 0) (by simpa using isIntegral_one))

def AuxNs2464 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  AuxNs4343 k t ω ∧ ∀ ω' : ι → K, AuxNs4343 k t ω' →
    ∑ l, auxDef_10480 k t (ω l) ≤ ∑ l, auxDef_10480 k t (ω' l)

theorem aux_exists_lem_407 {t : K} (h : ∃ ω : ι → K, AuxNs4343 k t ω) :
    ∃ ω : ι → K, AuxNs2464 k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, AuxNs4343 k t ω ∧ ∑ l, auxDef_10480 k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' h_step_22505 => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', h_step_22505, rfl⟩

theorem AuxNs2464.aux_sym_224 {t : K} {ω ω' : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    (h_step_22505 : AuxNs4343 k t ω') (hle : ∀ l, auxDef_10480 k t (ω' l) ≤ auxDef_10480 k t (ω l)) :
    AuxNs2464 k t ω' :=
  ⟨h_step_22505, fun h_step_19949 h'' => (Finset.sum_le_sum fun l _ => hle l).trans (aux_sym_2099.2 h_step_19949 h'')⟩

end AuxNs3019.AuxNs6255.AuxNs6018
