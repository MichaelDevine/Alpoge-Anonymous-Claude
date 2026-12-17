import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.Derivation.DerivationMvpolyPolyIff
set_option autoImplicit false

namespace aux_sym_4033
open MvPolynomial aux_sym_5167 aux_sym_5167.AuxNs5459 Filter Topology

theorem AuxNs4293 : AuxNs5779 → AuxNs2591 → auxDef_868 → derivationMvpolyPolyDef_3 → intermediateFieldDerivationAlgHomDef_6 → derivationSumDef_9 := by
  intro sh aux_sym_5811 aux_sym_5928 aux_sym_5664 aux_sym_572 k E ι _ _ _ _ _ p A _ τ δ ξ u aux_sym_1403 fg h_step_16194 hδ ex h_step_9542
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (aux_sym_572 k E).2.1 p ξ h_step_9542.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((aux_sym_572 k E).2.2 E).2 p _ D' h_step_16194 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((aux_sym_572 k E).2.2 E).2 p ξ D h_step_9542 hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, aux_sym_5944, hS⟩ := aux_sym_5928 k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) aux_sym_1403 h_step_9542
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : AuxStruct22 p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have aux_sym_2758 : ∀ q S, e q S = aux_sym_636 (aux_sym_4501 S) q := fun q S => aux_sym_9243.aux_sym_4538 S q.1 q.2
  have aux_sym_5049 : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have aux_sym_7311 : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.aux_sym_8326 := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [aux_sym_5944.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := aux_sym_9243.aux_decl_367 v (c := Polynomial.C Δ) (aux_sym_5049 ▸ (map_ne_zero_iff _ h_step_9542.1).2 fun z => Z.aux_sym_2307 (by rw [aux_sym_5944.1, z, map_zero]))
  rw [aux_sym_5049] at hR pt
  have aux_sym_2431 : ∀ q ∈ Z.aux_sym_8060, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, aux_sym_3308⟩ := aux_sym_5944.2.1
    refine pt (e q) (fun S z => ?_) (aux_sym_7311 q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (aux_sym_3308 S).1 z
    rw [map_mul, aux_sym_2758, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (aux_sym_2431 q hq).nonempty
  choose! ev aux_sym_398 using aux_sym_2431
  have aux_sym_6506 := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => aux_sym_6506 (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.aux_sym_8060, ∀ (x : R) S, auxDef_7241 ξ t S = aeval ξ Δ * x → ev q x = aux_sym_636 (aux_sym_4501 S) q / eval q.1 Z.aux_sym_8326 := fun q hq x S a => by
    rw [aux_sym_398 q hq x 1 S (by rw [pow_one]; exact a), pow_one, aux_sym_7311, aux_sym_2758]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * auxDef_7241 ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, aux_sym_5944, fun i => ⟨aux_sym_6506 (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (aux_sym_398 q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, aux_sym_2758])
  have aux_sym_5420 : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have h_step_47035 := ((aux_sym_5811 p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((aux_sym_7311 (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((aux_sym_9243.aux_sym_5420 S h_step_47035).div ((aux_sym_9243.aux_sym_5420 (Polynomial.C Δ) h_step_47035).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (aux_sym_398 _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), aux_sym_6506 (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), aux_sym_6506 (.inr (.inr (.inr (i, j))))⟩
  refine ⟨aux_sym_5420, fun y => .of fun j i => ev (y, σ y) (V j i), aux_sym_9243.aux_decl_22 fun j i => (aux_sym_5420 (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact aux_sym_9243.det_lem_24 _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine aux_sym_9243.aux_sym_1508 (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (aux_decl_1015 j) 
      (fun a => (aux_sym_5420 (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => aux_sym_636 (aux_sym_4501 S) (z, σ z) / eval z Z.aux_sym_8326 :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (aux_sym_9243.aux_sym_13 _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (aux_decl_1015 j)).trans ((aux_sym_5664 k E p ξ t Δ Z (D j) j a S S' aux_sym_5944 (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end aux_sym_4033
