import Proofs.Polynomial.PolyMatrixDetEq57
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomMem

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R aux_sym_6671.aux_sym_6929 Polynomial
open Algebra (adjoin)
open aux_sym_2639 (aux_sym_6650 aux_sym_251)
open aux_sym_10278 (aux_sym_9701)

theorem aux_decl_321 {n : ℕ} {M e : aux_sym_5046 n ℂ} (d : aux_sym_235 M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : aux_sym_235 (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, aux_sym_7829 c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [aux_sym_5461 _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (aux_iff_lem_723.2 ⟨v, z, k⟩)) (by simp))

theorem aux_sym_9828 (aux_sym_5655 : F.AuxNs5713) : aux_sym_3065.auxDef_11408 := by
  intro D U y e 𝔱 B a f d aux_sym_1530 fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := aux_lem_19479 aux_sym_5655 aux_sym_1530
  replace fa := iff_of_complex_lem_116.1 fa
  have N := aux_mem_lem_556 (L := D.L) (V := 𝔱) fun t m => aux_mem_lem_2654 (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [aux_sym_5935, add_mulVec, aux_eq_lem_10312 c, aux_iff_lem_1823.1 q b k, neg_zero, add_zero]
    exact (aux_lem_12019 aux_sym_1530.1).2.1 u p b (aux_le_lem_5559 k)
  have aux_sym_6784 := aux_lem_15541 ((ker _).1.2 (aux_sym_6513 _))
  have aux_sym_1691 : ∀ x, x ∈ aux_sym_13 𝔱 ↔ ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 a)) *ᵥ x = 0 := fun x => ⟨aux_lem_7480 (V := ⊥) (fun b m => (complex_eq_lem_688 _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => aux_lem_3956.2 fun φ => (ker _).1.2 (aux_decl_26 φ k)⟩
  have aux_sym_10368 : ∀ t ∈ aux_sym_13 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 a))} := (aux_lem_4604 (S := (adjoin ℂ
    {ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 a))}).toSubmodule.comap (aux_sym_5248 D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [aux_sym_10566, aux_sym_10566]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (aux_sym_7755 a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have aux_sym_2616 : aeval (ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, aux_sym_5937, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have aux_sym_6198 := fun τ : ℂ ≃+* ℂ => aux_eq_lem_2510 τ (aux_sym_7755 a)
  generalize aux_sym_5937 _ (aux_sym_7755 a) = A at aux_sym_6784 aux_sym_1691 aux_sym_10368 aux_sym_2616 aux_sym_6198
  have dg := aux_lem_7463 (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ aux_sym_2616))
  have aux_sym_1303 : ∀ s ∈ aux_sym_13 𝔱, ∀ t ∈ aux_sym_13 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => aux_eq_zero_lem_175 D.mem (aux_sym_10368 s p) ((aux_sym_1691 t).1 q)
  obtain ⟨R⟩ := aux_lem_25891 _ D.L ℂ _ ⟨_, D.mem⟩ aux_sym_1303 fun x m => (aux_sym_1691 x).2 (by
    obtain ⟨M, -, k⟩ := dg.aux_decl_130 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, aux_eq_lem_10312 A x, mulVec_neg, (aux_sym_1691 _).1 (aux_iff_lem_794.1 m A aux_sym_6784), neg_zero, mulVec_zero])
  have c : ∀ t ∈ aux_sym_13 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.aux_lem_290 σ (N t m) x).symm
  have eT : ∀ b, b ∈ aux_sym_4369 e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ aux_sym_13 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.aux_sym_2758 t, aux_sym_3887 R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ aux_sym_4369 e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := eq_of_matrix_lem_323 R (fun t o => by rw [← mulVec_mulVec, aux_sym_1303 x q _ (aux_sym_3887 R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := aux_sym_3177 R fa.id c i
      · rw [k, ((R.aux_sym_7358 x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.aux_eq_zero_lem_871 σ p fun b k => aux_eq_zero_lem_1820 (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => aux_sym_1303 s ((eT s).1 p).2 b m, fun h => (aux_sym_1691 b).2
    ((fa.aux_sym_47 σ (N A aux_sym_6784) k).trans (h _ ⟨A, aux_sym_6784, rfl⟩))⟩), fun s m => aux_decl_321 (dg.aux_decl_157 (aux_sym_10368 s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, aux_eq_lem_4102.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (aux_eq_lem_4102.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, aux_sym_9214 F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => aux_eq_lem_12617 R i fun s m => by
    have k := ((R.aux_sym_7358 A aux_sym_6784).2 i).1
    obtain ⟨ψ, p⟩ := aux_exists_lem_476 (aux_sym_10368 s m)
    rw [p (R.α i A) _ (by
      rw [← aux_sym_6198 τ, ← complex_eq_lem_235, k, aux_eq_lem_16489, aux_sym_6198, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := aux_sym_5461 _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [aux_sym_2616, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (aux_ne_zero_lem_548 R i)))))]; rfl),
      smul_left_injective ℂ (aux_ne_zero_lem_548 R i) ((p _ _ k).symm.trans ((R.aux_sym_7358 s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, aux_sym_9214 F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (aux_sym_3177 R fa.id c i).resolve_left fun k => aux_lem_14509 τ (aux_ne_zero_lem_548 R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.aux_sym_8686 σ (fa.map τ fun _ _ => aux_mem_lem_1145 _) q, ← mulVec_mulVec, ← aux_eq_lem_12904, k, p, mulVec_smul, k])
    obtain ⟨x, x1, aux_sym_9368⟩ := fa.ex
    refine aux_sym_9368 (z x ((eT x).2 ⟨x1, (aux_iff_lem_301 R x).2 fun i => ?_⟩) fun i o => (aux_ne_zero_lem_548 R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, eq_of_matrix_lem_323 R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, aux_sym_3700 R i (aux_sym_3887 R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => AuxNs5499.aux_sym_1778 fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => AuxNs5499.aux_sym_1778 fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← aux_eq_lem_12904, p], aux_mem_lem_1145 τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (aux_iff_lem_723.2 ⟨_, aux_ne_zero_lem_548 R i, by rw [← mulVec_mulVec, k, ((R.aux_sym_7358 ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (aux_lem_14509 τ (aux_ne_zero_lem_548 R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← aux_eq_lem_16489, ← ((R.aux_sym_7358 ν o).2 i).1, complex_eq_lem_235, s, mulVec_smul, ((R.aux_sym_7358 _ (aux_mem_lem_1145 τ o)).2 i).1, smul_comm]

end aux_sym_6671.aux_sym_3065.aux_sym_10729
