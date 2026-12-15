module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

theorem matrix_linear_eq_lem_6772 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic2.Roth.wt]

def IsMatrixLinearIffPred12 (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (Arithmetic2.Roth.wt a b) d = u

theorem matrix_linear_iff_lem_128 {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ IsMatrixLinearIffPred12 a b u ↔ Finsupp.weight (Arithmetic2.Roth.wt a b) d = u := by
  unfold IsMatrixLinearIffPred12
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [matrix_linear_eq_lem_6772] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem submodule_eq_lem_178 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (Arithmetic2.Roth.wt a b) u =
      restrictSupport K (↑(IsMatrixLinearIffPred12 a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, matrix_linear_iff_lem_128 ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (matrix_linear_iff_lem_128 ha hb d).1 (hs (mem_support_iff.2 hd))

theorem submodule_finite_lem_4 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (Arithmetic2.Roth.wt a b) u) := by
  rw [submodule_eq_lem_178 K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_submodule_card_eq_lem_6 (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (Arithmetic2.Roth.wt a b) u) = (IsMatrixLinearIffPred12 a b u).card := by
  rw [submodule_eq_lem_178 K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem card_le_of_sum_lem {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((IsMatrixLinearIffPred12 a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (IsMatrixLinearIffPred12 a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [matrix_linear_iff_lem_128 ha hb, matrix_linear_eq_lem_6772] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have absDef_164 : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, absDef_164]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem card_le_of_coprime_lem_6 {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (IsMatrixLinearIffPred12 a b w).card ≤ (IsMatrixLinearIffPred12 a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := IsMatrixLinearIffPred12 a b w) fun d => d 0 < n * b
  have hlt := card_le_of_sum_lem (w := w) (n := n) ha hb hab
  have IsSumExistsPred28 : ((IsMatrixLinearIffPred12 a b w).filter fun d => ¬ d 0 < n * b).card ≤ (IsMatrixLinearIffPred12 a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [matrix_linear_iff_lem_128 ha hb, matrix_linear_eq_lem_6772] at e
      rw [Finset.mem_coe, matrix_linear_iff_lem_128 ha hb, matrix_linear_eq_lem_6772]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have sqrtNormIntegralDef : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le sqrtNormIntegralDef, heq]
  omega

theorem card_le_of_coprime_lem {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (IsMatrixLinearIffPred12 a b w).card ≤ n := by
  have core_arithmetic_eq_lem_7230 : ((IsMatrixLinearIffPred12 a b w).filter fun d => d 0 < n * b) = IsMatrixLinearIffPred12 a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [matrix_linear_iff_lem_128 ha hb, matrix_linear_eq_lem_6772] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← core_arithmetic_eq_lem_7230]
  exact card_le_of_sum_lem ha hb hab

theorem matrix_linear_exists_lem_1248 : IsWeightedHomogPrimeCoprimeExistsPred := by
  intro p _ a b δ m w h ha hb hab log_height_le_lem_26 infPlaceFinPlaceDiscrDef hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' log_height_le_lem_26).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) w
  let I : Submodule (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) := (Ideal.span {h ^ m}).restrictScalars (CoreArithmeticNs2718 p)
  let coreArithmeticDef_1170 : Submodule (CoreArithmeticNs2718 p) V := I.comap V.subtype
  haveI : FiniteDimensional (CoreArithmeticNs2718 p) V := submodule_finite_lem_4 (CoreArithmeticNs2718 p) ha hb w
  have hV : Module.finrank (CoreArithmeticNs2718 p) V = (IsMatrixLinearIffPred12 a b w).card := finrank_submodule_card_eq_lem_6 (CoreArithmeticNs2718 p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank coreArithmeticDef_1170
  have hq : Module.finrank (CoreArithmeticNs2718 p) (V ⧸ coreArithmeticDef_1170) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (CoreArithmeticNs2718 p) V' := submodule_finite_lem_4 (CoreArithmeticNs2718 p) ha hb (w - n * b * a)
      have h_submodule_mem_hyp_26 : ∀ g : V', h ^ m * (g : MatrixLinearNs1918 p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[CoreArithmeticNs2718 p] coreArithmeticDef_1170 :=
        LinearMap.codRestrict coreArithmeticDef_1170
          (LinearMap.codRestrict V ((LinearMap.mulLeft (CoreArithmeticNs2718 p) (h ^ m)).comp V'.subtype) h_submodule_mem_hyp_26)
          (fun g => by
            simp only [coreArithmeticDef_1170, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : MatrixLinearNs1918 p) = h ^ m * (g' : MatrixLinearNs1918 p) := congrArg (fun x : coreArithmeticDef_1170 => ((x : V) : MatrixLinearNs1918 p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m infPlaceFinPlaceDiscrDef) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (CoreArithmeticNs2718 p) V' = (IsMatrixLinearIffPred12 a b (w - n * b * a)).card := finrank_submodule_card_eq_lem_6 (CoreArithmeticNs2718 p) ha hb (w - n * b * a)
      have h3 := card_le_of_coprime_lem_6 ha hb hab hw
      omega
    · have h3 := card_le_of_coprime_lem (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ coreArithmeticDef_1170) →ₗ[CoreArithmeticNs2718 p] (Fin n → CoreArithmeticNs2718 p), Function.Injective j := by
    let e := (Module.finBasis (CoreArithmeticNs2718 p) (V ⧸ coreArithmeticDef_1170)).equivFun
    let ext : (Fin (Module.finrank (CoreArithmeticNs2718 p) (V ⧸ coreArithmeticDef_1170)) → CoreArithmeticNs2718 p) →ₗ[CoreArithmeticNs2718 p] (Fin n → CoreArithmeticNs2718 p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (CoreArithmeticNs2718 p) (V ⧸ coreArithmeticDef_1170) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : MatrixLinearNs1918 p →ₗ[CoreArithmeticNs2718 p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (Arithmetic2.Roth.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ coreArithmeticDef_1170.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (coreArithmeticDef_1170.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : coreArithmeticDef_1170.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ coreArithmeticDef_1170 := by
    rw [← Submodule.ker_mkQ coreArithmeticDef_1170, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : MatrixLinearNs1918 p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : MatrixLinearNs1918 p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end Arithmetic2.Roth.WittSubspaceNs1056
