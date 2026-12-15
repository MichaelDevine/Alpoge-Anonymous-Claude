module
public import Proofs.CoreArithmetic.CoreArithmeticNs1666CoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs1666
open scoped NNReal
open IsLocalRing

namespace MatrixLinearNs1988

variable {K L E F : Type} [Field K] [Field L] [Field E] [Field F]

theorem artin_galois_prop_lem_180 {a : K →+* L} {b : K →+* E} {c : L →+* F} {φ : E →+* F}
    (h : IsCompositum a b c φ) {ι : Type} {x : ι → E} (hx : letI := b.toAlgebra; LinearIndependent K x) :
    letI := c.toAlgebra; LinearIndependent L (φ ∘ x) := by
  classical
  letI := b.toAlgebra; letI := c.toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have := h.2.1 s.card (x ∘ Subtype.val ∘ s.equivFin.symm)
    (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
  exact (linearIndependent_equiv s.equivFin.symm).1 this

theorem matrix_linear_eq_of_val_lem {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : IsUnit x) : v x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hx1 : v x ≤ 1 := (v.mem_valuationSubring_iff _).1 x.2
  have hy1 : v y ≤ 1 := (v.mem_valuationSubring_iff _).1 y.2
  have hxy : v x * v y = 1 := by
    have := congrArg (fun z : v.valuationSubring => v (z : M)) hy
    simpa using this
  by_contra coeff_ne_zero_of_val_lem
  have hlt : v x * v y < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne hx1 coeff_ne_zero_of_val_lem) hy1
  exact hlt.ne hxy

theorem matrix_linear_prop_of_val_lem_2 {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x = 1) : IsUnit x := by
  have hx0 : (x : M) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hinv : (x : M)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hx, inv_one]
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem ideal_iff_lem_112 {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x < 1) : residue v.valuationSubring x = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => hx.ne (matrix_linear_eq_of_val_lem v hu)

theorem matrix_linear_prop_of_val_lem {a : K →+* L} {b : K →+* E} {c : L →+* F} {ψ : E →+* F}
    (h : IsCompositum a b c ψ) (vK : Valuation K ℝ≥0) (h_step_hyp_46056 : ValuationSubring L) (h_eq_hyp_4756 : ValuationSubring E)
    (coreArithmeticDef_1982 : vK.valuationSubring →+* h_step_hyp_46056) (IsCoreArithmeticLePred324 : vK.valuationSubring →+* h_eq_hyp_4756)
    (ha : ∀ x, (coreArithmeticDef_1982 x : L) = a x) (hb : ∀ x, (IsCoreArithmeticLePred324 x : E) = b x)
    (ι' : ResidueField vK.valuationSubring →+* ResidueField h_step_hyp_46056)
    (hι : ∀ r, ι' (residue _ r) = residue h_step_hyp_46056 (coreArithmeticDef_1982 r))
    (f : ResidueField h_eq_hyp_4756 →+ ResidueField vK.valuationSubring)
    (hf : ∀ r y, f (residue h_eq_hyp_4756 (IsCoreArithmeticLePred324 r) * y) = residue _ r * f y)
    {ι : Type} [DecidableEq ι] (β : ι → h_eq_hyp_4756) (s : Finset ι) :
    ∀ α : ι → h_step_hyp_46056, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue h_step_hyp_46056 (α i) * ι' (f (residue h_eq_hyp_4756 (β i))) = 0 := by
  letI : Algebra K E := b.toAlgebra
  letI : Algebra L F := c.toAlgebra
  refine Finset.strongInduction (p := fun s => ∀ α : ι → h_step_hyp_46056, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue h_step_hyp_46056 (α i) * ι' (f (residue h_eq_hyp_4756 (β i))) = 0) ?_ s
  intro s ih α hα
  by_cases hind : LinearIndepOn K (fun i => (β i : E)) (s : Set ι)
  · have hL : LinearIndepOn L (fun i => ψ (β i : E)) (s : Set ι) :=
      artin_galois_prop_lem_180 h (x := fun i : (s : Set ι) => (β i : E)) hind
    rw [linearIndepOn_finset_iff] at hL
    have h0 := hL (fun i => (α i : L))
      (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hα)
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_step_hyp_14612 : α i = 0 := Subtype.ext (h0 i hi)
    simp [h_step_hyp_14612]
  · rw [linearIndepOn_finset_iff] at hind
    push_neg at hind
    obtain ⟨g, hg, j, hj, h_ne_zero_hyp_298⟩ := hind
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => vK (g i)) ⟨j, hj⟩
    have hg₀ : g i₀ ≠ 0 := by
      intro h0
      have hle := hmax j hj
      simp only [h0, map_zero] at hle
      exact h_ne_zero_hyp_298 (vK.zero_iff.1 (nonpos_iff_eq_zero.1 hle))
    have hpos : 0 < vK (g i₀) := pos_iff_ne_zero.2 (vK.ne_zero_iff.2 hg₀)
    let k : ι → vK.valuationSubring := fun i =>
      if hi : i ∈ s then ⟨g i / g i₀, by
        rw [Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀ hpos]
        exact hmax i hi⟩ else 0
    have hk : ∀ i ∈ s, (k i : K) = g i / g i₀ := fun i hi => by simp [k, hi]
    have hk₀ : k i₀ = 1 := Subtype.ext (by rw [hk i₀ hi₀, div_self hg₀]; rfl)
    have h_sum_mem_hyp_138 : ∑ i ∈ s, b (k i) * (β i : E) = 0 := by
      have e : ∀ i ∈ s, b (k i : K) * (β i : E) = (b (g i₀))⁻¹ * (g i • (β i : E)) := by
        intro i hi
        rw [hk i hi, map_div₀, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hg, mul_zero]
    have hrel : ∑ i ∈ s.erase i₀, IsCoreArithmeticLePred324 (k i) * β i = -β i₀ := by
      have h1 : ∑ i ∈ s, IsCoreArithmeticLePred324 (k i) * β i = 0 := by
        apply Subtype.val_injective
        push_cast
        simp only [hb]
        exact h_sum_mem_hyp_138
      rw [← Finset.add_sum_erase s _ hi₀, hk₀, map_one, one_mul] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hE : ∑ i ∈ s.erase i₀, b (k i) * (β i : E) = -(β i₀ : E) := by
      have h2 := congrArg Subtype.val hrel
      push_cast at h2
      simpa only [hb] using h2
    have hcomm : ∀ x, c (a x) = ψ (b x) := fun x => (RingHom.congr_fun h.1 x).symm
    let α' : ι → h_step_hyp_46056 := fun i => α i - coreArithmeticDef_1982 (k i) * α i₀
    have hsum' : ∑ i ∈ s.erase i₀, c (α' i) * ψ (β i) = 0 := by
      have e1 : ∀ i, c (α' i : L) * ψ (β i) = c (α i) * ψ (β i) - c (α i₀) * ψ (b (k i) * β i) := by
        intro i
        simp only [α']
        push_cast
        simp only [ha, map_sub, map_mul, hcomm]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hE,
        map_neg]
      rw [← Finset.add_sum_erase s _ hi₀] at hα
      linear_combination hα
    have h_mem_hyp_962 := ih (s.erase i₀) (Finset.erase_ssubset hi₀) α' hsum'
    have hres : ∑ i ∈ s.erase i₀, residue _ (k i) * f (residue h_eq_hyp_4756 (β i)) = -f (residue h_eq_hyp_4756 (β i₀)) := by
      simp_rw [← hf, ← map_mul, ← map_sum, hrel, map_neg]
    have e2 : ∀ i, residue h_step_hyp_46056 (α' i) * ι' (f (residue h_eq_hyp_4756 (β i))) = residue h_step_hyp_46056 (α i) * ι' (f (residue h_eq_hyp_4756 (β i)))
        - residue h_step_hyp_46056 (α i₀) * ι' (residue _ (k i) * f (residue h_eq_hyp_4756 (β i))) := by
      intro i
      simp only [α', map_sub, map_mul, ← hι]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e2 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum ι', hres,
      map_neg] at h_mem_hyp_962
    rw [← Finset.add_sum_erase s _ hi₀]
    linear_combination h_mem_hyp_962

end MatrixLinearNs1988

open MatrixLinearNs1988 in
public theorem matrix_linear_eq_lem_2366 : IsCoreArithmeticEqPred1060 := by
  intro K L E F _ _ _ _ a b c ψ u w h _ huw n α β hint h_step_hyp_47216 hsum
  classical
  let vK : Valuation K ℝ≥0 := u.comap a
  let h_step_hyp_46056 := u.valuationSubring
  let h_eq_hyp_4756 := w.valuationSubring
  let coreArithmeticDef_1982 : vK.valuationSubring →+* h_step_hyp_46056 := (a.comp vK.valuationSubring.subtype).codRestrict h_step_hyp_46056 (fun x => x.2)
  let IsCoreArithmeticLePred324 : vK.valuationSubring →+* h_eq_hyp_4756 := (b.comp vK.valuationSubring.subtype).codRestrict h_eq_hyp_4756 (fun x => by
    show w (b x) ≤ 1
    rw [← huw]
    exact x.2)
  haveI : IsLocalHom coreArithmeticDef_1982 := ⟨fun x hx => matrix_linear_prop_of_val_lem_2 vK (matrix_linear_eq_of_val_lem u hx)⟩
  haveI : IsLocalHom IsCoreArithmeticLePred324 := ⟨fun x hx => matrix_linear_prop_of_val_lem_2 vK (by
    show u (a x) = 1
    rw [huw]
    exact matrix_linear_eq_of_val_lem w hx)⟩
  letI : Algebra (ResidueField vK.valuationSubring) (ResidueField h_eq_hyp_4756) := (ResidueField.map IsCoreArithmeticLePred324).toAlgebra
  obtain ⟨f, hf1⟩ := Module.Projective.exists_dual_eq_one (ResidueField vK.valuationSubring)
    (one_ne_zero : (1 : ResidueField h_eq_hyp_4756) ≠ 0)
  have hf : ∀ r y, f.toAddMonoidHom (residue h_eq_hyp_4756 (IsCoreArithmeticLePred324 r) * y) = residue _ r * f.toAddMonoidHom y := by
    intro r y
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [← ResidueField.map_residue]
    change f (algebraMap _ _ _ * y) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let α₁ : Option (Fin n) → h_step_hyp_46056 := fun o => o.elim (-1) fun i => ⟨α i, (hint i).1⟩
  let β₁ : Option (Fin n) → h_eq_hyp_4756 := fun o => o.elim 1 fun i => ⟨β i, (hint i).2⟩
  have hz : ∑ o ∈ Finset.univ, c (α₁ o) * ψ (β₁ o) = 0 := by
    rw [Fintype.sum_option]
    simp [α₁, β₁, hsum]
  have key := matrix_linear_prop_of_val_lem h vK h_step_hyp_46056 h_eq_hyp_4756 coreArithmeticDef_1982 IsCoreArithmeticLePred324 (fun _ => rfl) (fun _ => rfl) (ResidueField.map coreArithmeticDef_1982)
    (ResidueField.map_residue coreArithmeticDef_1982) f.toAddMonoidHom hf β₁ Finset.univ α₁ hz
  rw [Fintype.sum_option] at key
  have witt_subspace_eq_zero_lem_174 : ∑ i : Fin n, residue h_step_hyp_46056 (α₁ (some i)) *
      ResidueField.map coreArithmeticDef_1982 (f.toAddMonoidHom (residue h_eq_hyp_4756 (β₁ (some i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h_step_hyp_47216 i with hi | hi
    · rw [show α₁ (some i) = ⟨α i, (hint i).1⟩ from rfl, ideal_iff_lem_112 u hi, zero_mul]
    · rw [show β₁ (some i) = ⟨β i, (hint i).2⟩ from rfl, ideal_iff_lem_112 w hi, map_zero, map_zero, mul_zero]
  rw [witt_subspace_eq_zero_lem_174, add_zero] at key
  simp [α₁, β₁, hf1] at key

end Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs1666
