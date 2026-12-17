import Proofs.NumberField.NumberFieldMatrixDet14
import Proofs.Matrix.MatrixDetComplexEq34
import Proofs.MvPolynomial.MvpolyMatrixDetIff

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_sym_280.AuxNs3886.complex_eq_lem_380 [Fintype ι] (h : X.AuxNs3886 ψ) {t : V (Fin g)}
    (ht : AuxNs1177 X.map.ker ((16 : ℝ) • t)) : ∃ c : ι → ℂ, ∀ y, aux_sym_79 1 t (aux_sym_4578 X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := aux_eq_lem_6472 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227] at hn
    exact ⟨-n, by rw [aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_2536]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ := (aux_iff_lem_286.2 ⟨l, (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).aux_lem_27891 k₀
  obtain rfl : t = aux_sym_283 b + aux_sym_5846 l' := by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e
  have hb : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_5543] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [aux_sym_6445.aux_eq_lem_6377]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.aux_sym_2770 b)
  have e' := eq_of_complex_lem_1000 1 (aux_sym_283 b) (aux_sym_5846 l') (aux_sym_4578 X.Ω)
  rw [X.aux_sym_5808.complex_eq_lem_402, aux_sym_6445.aux_eq_lem_401, ← inv_smul_eq_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), smul_smul] at e'
  rw [aux_sym_280.aux_decl_183, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem aux_sym_280.AuxNs3886.aux_exists_lem_33 [Fintype ι] (h : X.AuxNs3886 ψ) : ∃ f Λ, X.AuxNs6188 ψ f Λ := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : V (Fin g)) : (16 : ℝ) • a = 16 • a := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : V (Fin g)) := ex ((1 : ℝ) * (aux_sym_822 (16 • a).1 ⬝ᵥ aux_sym_5201 X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by rw [value, inv_smul_smul₀ (aux_sym_6445.aux_ne_zero_lem_866 _)]
  have diff : Differentiable ℂ f := differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : aux_sym_6119 (Fin g) 2 => h.complex_eq_lem_380 (aux_lem_17919 (Λ := X.map.ker) X.integral b)
  have two (z) : aux_sym_7047 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.aux_sym_5808.aux_eq_lem_3278 2 ((8 : ℝ) • a)
    have h₂ : ex ((2 : ℕ) ^ 2 * (aux_sym_822 ((8 : ℝ) • a).1 ⬝ᵥ aux_sym_5201 X.Ω ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, complex_eq_lem_304, ← inv_smul_eq_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [AuxNs2092.K.aux_sym_317, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 := AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩, hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _), hP ▸ value' a⟩⟩
  · exact (aux_lem_6342 X.aux_sym_5808).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((aux_lem_6342 X.aux_sym_5808).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (aux_lem_6342 X.aux_sym_5808).complex_fld_17 _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ => mem_of_matrix_complex_lem_18 (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.aux_sym_5808 X.integral
      fun t ht => ?_, fun o => ⟨(E a)⁻¹ * (ex ((1 : ℝ) * sym (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.complex_eq_lem_380 ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), aux_sym_79, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • aux_sym_5846 (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [aux_sym_5846] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [aux_sym_5846] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end AuxNs4304
