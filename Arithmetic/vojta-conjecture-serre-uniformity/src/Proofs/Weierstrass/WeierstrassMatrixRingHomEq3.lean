module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Polynomial.PolyRingHomAlgHomMem2
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationEq3

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AuxNs3512.C

theorem aux_lem_477 {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨ring_hom_eq_lem_17 ι, fun z h => by
  obtain ⟨f, rfl⟩ := aux_lem_477 ι
  obtain ⟨y, rfl⟩ := AuxNs3823.AuxNs289.aux_mem_lem_906 f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := alg_hom_mem_lem_60 (x := y) fun g => by
    obtain ⟨σ, s⟩ := AuxNs3823.AuxNs289.ring_hom_complex_eq_of_alg_hom_lem_2 f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem weierstrass_eq_of_complex_lem_11 {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem weierstrass_iff_of_ring_hom_complex_lem_3 (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : weierstrassComplexDef_10 W L)
    (hM : weierstrassComplexDef_10 (W.map σ) M) {t u : ℂ}
    (h : aux_sym_8733 (W.map σ) M u = auxDef_7842 σ (aux_sym_8733 W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := aux_sym_6140
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← iff_of_complex_lem_109 hF hL, ← iff_of_complex_lem_109 hF hM, h]
    exact (map_eq_zero_iff (auxDef_8265 σ rfl) (aux_injective_lem_246 σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := eq_of_complex_lem_283 hF hL ht
  obtain ⟨h₂, e₂⟩ := eq_of_complex_lem_283 hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [auxDef_7842] at h
  injection h with hx
  simp only [aux_sym_2585, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem aux_sym_5846 (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (h_step_31829 : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := aux_sym_6140
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : weierstrassComplexDef_10 W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : weierstrassComplexDef_10 (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ h_step_31829
  obtain ⟨s, hs⟩ := complex_finset_exists_lem (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := weierstrass_complex_eq_of_ring_hom_lem hF σ hL hM hs
  have h_step_6593 := (map_ne_zero σ).2 h_step_31829
  obtain ⟨M₃, h_step_10582, d₂, d₃, -⟩ := weierstrass_iff_of_complex_lem_2 M₂ h_step_6593
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← h_step_10582, aux_eq_lem_399 (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, weierstrass_sum_eq_lem hs', weierstrass_sum_eq_lem hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, weierstrass_sum_eq_lem_2 hs', weierstrass_sum_eq_lem_2 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := aux_surjective_lem_66 hF hM (auxDef_7842 σ (aux_sym_8733 W L₁ z))
  have P0 := weierstrass_iff_of_ring_hom_complex_lem_3 σ hL hM hz'
  have aux_sym_3628 := fun t : s => weierstrass_iff_of_ring_hom_complex_lem_3 σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (complexDef_458 hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (complexDef_458 hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (auxDef_9259 σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((aux_sym_3628 ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((aux_sym_3628 t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (aux_sym_3628 t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(weierstrass_sum_eq_of_complex_lem h_step_6593 hM' hs' z').1, (weierstrass_sum_eq_of_complex_lem h_step_31829 hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (weierstrass_eq_of_complex_lem_11 k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (weierstrass_eq_of_complex_lem_11 (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def aux_sym_283 (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def AuxNs196 (β : ℂ) (X : aux_sym_10380) (τ τ' : ℍ) : Prop := ∀ w, β * aux_sym_283 τ w = aux_sym_283 τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : aux_sym_10380} {β : ℂ}

theorem aux_iff_lem_47 {z : ℂ} : z ∈ (aux_sym_2315 τ).lattice ↔ ∃ w, aux_sym_283 τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [aux_sym_283, aux_sym_2315] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [aux_sym_283, aux_sym_2315, sub_eq_add_neg] using e⟩⟩

theorem aux_eq_lem_15367 {w w' : Fin 2 → ℤ} (h : aux_sym_283 τ w = aux_sym_283 τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [aux_sym_283, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [aux_sym_283, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem AuxNs196.aux_sym_208 (h : AuxNs196 β X τ τ') : ∀ ω ∈ (aux_sym_2315 τ).lattice, β * ω ∈ (aux_sym_2315 τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := aux_iff_lem_47.1 k
  exact aux_iff_lem_47.2 ⟨_, (h w).symm⟩

theorem aux_ne_zero_lem_323 (h : aux_sym_9908 X τ τ') : ∃ β ≠ 0, AuxNs196 β X τ τ' := by
  refine ⟨aux_sym_283 τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := aux_eq_lem_15367 (w' := 0) (z.trans (by simp [aux_sym_283]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [aux_sym_283, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem aux_exists_lem_102 (h_step_31829 : β ≠ 0) (h : ∀ ω ∈ (aux_sym_2315 τ).lattice, β * ω ∈ (aux_sym_2315 τ').lattice) :
    ∃ X, aux_sym_9908 X τ τ' ∧ AuxNs196 β X τ τ' := by
  obtain ⟨a, aux_sym_10896⟩ := aux_iff_lem_47.1 (h _ (aux_iff_lem_47.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, aux_sym_8738⟩ := aux_iff_lem_47.1 (h _ (aux_iff_lem_47.2 ⟨![0, 1], rfl⟩))
  simp [aux_sym_283] at aux_sym_10896 aux_sym_8738
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re aux_sym_10896
    have a2 := congrArg Complex.im aux_sym_10896
    have aux_sym_8407 := congrArg Complex.re aux_sym_8738
    have aux_sym_6691 := congrArg Complex.im aux_sym_8738
    simp at a1 a2 aux_sym_8407 aux_sym_6691
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * aux_sym_6691 - (a 1 * τ'.im) * aux_sym_8407 + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 h_step_31829) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * aux_sym_10896 + aux_sym_8738
  · simp [aux_sym_283, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * aux_sym_10896 - w 1 * aux_sym_8738

variable {N : ℕ} [NeZero N]

theorem aux_lem_535 {w : Fin 2 → ℤ} : aux_sym_283 τ w / N ∈ (aux_sym_2315 τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [aux_iff_lem_47, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← aux_eq_lem_15367 (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [aux_sym_283]; ring)]; simp
  · choose v aux_sym_6589 using h
    exact ⟨v, by simp [aux_sym_283, aux_sym_6589]; ring⟩

omit [NeZero N] in
theorem aux_eq_lem_9000 (a : Fin 2 → ZMod N) : aux_sym_728 N a τ = aux_sym_283 τ (fun i => (a i).val) / N := by
  simp only [aux_sym_728, aux_sym_283, Int.cast_natCast]

theorem aux_lem_11139 {a : Fin 2 → ZMod N} : aux_sym_728 N a τ ∈ (aux_sym_2315 τ).lattice ↔ a = 0 := by
  simp [aux_eq_lem_9000, aux_lem_535, funext_iff]

theorem AuxNs196.aux_sym_5862 (h : AuxNs196 β X τ τ') (a : Fin 2 → ZMod N) :
    (β * aux_sym_728 N a τ ∈ (aux_sym_2315 τ').lattice ↔ aux_sym_27 N X *ᵥ a = 0) ∧
      (aux_sym_2315 τ').weierstrassP (β * aux_sym_728 N a τ) = weierstrassZmodComplexDef N (aux_sym_27 N X *ᵥ a) τ' := by
  have k : β * aux_sym_728 N a τ - aux_sym_728 N (aux_sym_27 N X *ᵥ a) τ' ∈ (aux_sym_2315 τ').lattice := by
    have s : ∀ v w, aux_sym_283 τ' v - aux_sym_283 τ' w = aux_sym_283 τ' (v - w) := fun v w => by simp [aux_sym_283]; ring
    rw [aux_eq_lem_9000, aux_eq_lem_9000, ← mul_div_assoc, h, ← sub_div, s, aux_lem_535]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ aux_lem_11139, weierstrass_eq_of_complex_lem_11 k⟩

end AuxNs3512.C
