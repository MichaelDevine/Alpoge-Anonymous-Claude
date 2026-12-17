import Proofs.NumberField.NumberFieldDerivationMvpoly17

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.aux_sym_5752
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem aux_decl_220 (G : Fin (s + 1) → aux_sym_123 N A) (j : Fin (s + 1)) (u : aux_sym_123 N A) : aux_sym_3187 (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (aux_sym_6570 s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem aux_eq_lem_14170 (G : Fin (s + 1) → aux_sym_123 N A) (j : Fin (s + 1)) (u : aux_sym_123 N A) {v : aux_sym_123 N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, aux_sym_3187 (Function.update G j (u + v)) = aux_sym_3187 (Function.update G j u) + C c * aux_sym_3187 G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [aux_decl_220, aux_decl_220, aux_sym_3187, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : aux_sym_6570 s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem of_matrix_lem_55 (Y : Matrix (Fin N) (Fin N) A) {f : aux_sym_123 N A} (h : f.IsHomogeneous d) (p : 0 < d) : (aux_sym_47 Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem aux_eq_lem_4112 (Y : Matrix (Fin N) (Fin N) A) (f g : aux_sym_123 N A) : aux_sym_47 Y (f + g) = aux_sym_47 Y f + aux_sym_47 Y g := by
  simp only [aux_sym_47, map_add, mul_add, Finset.sum_add_distrib]
theorem aux_eq_lem_12521 (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : aux_sym_123 N A) : aux_sym_47 Y (a • f) = a • aux_sym_47 Y f := by
  simp only [aux_sym_47, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem eq_of_matrix_lem_554 (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : aux_sym_6570 s N A) : mvpolyMatrixSumDef_6 (Y + a • Z) F = mvpolyMatrixSumDef_6 Y F + C a * mvpolyMatrixSumDef_6 Z F := by
  simp only [mvpolyMatrixSumDef_6, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem aux_sym_216 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (st : idealRingHomEvalDef_2) (ms : derivationMvpolyMatrixDef_5) (tb : submoduleCoeffDef_2) (pb : derivationMatrixDetDef_13) (aux_sym_6129 : auxDef_2363) : AuxNs332 := by
  intro s N n d a b k E _ _ _ _ F D aux_sym_3431 ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, aux_sym_8653, hG⟩ := aux_sym_6129 s N n d a b E F aux_sym_3431
  have aux_sym_7769 : ∀ (f : aux_sym_123 N E) α, (aux_decl_520 D f).coeff α = D (f.coeff α) := fun f => ((aux_sym_6682 N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F aux_sym_3431.aux_sym_3079).1
  have h_step_3229 : ∀ β, aux_sym_6351 d (derivationCoeffSumDef D F) β = aux_decl_520 D (aux_sym_6351 d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, aux_sym_7769, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ aux_sym_407 d F := fun i => by
    obtain ⟨f, p, q⟩ := aux_sym_3431.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, aux_sym_407] using q⟩
  choose Y hY using this
  have m1 : ∀ β, aux_decl_520 D (aux_sym_6351 d F β) - aux_sym_47 (.of Y) (aux_sym_6351 d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((aux_sym_6682 N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (of_matrix_lem_55 _ (hT β) aux_sym_3431.pos)⟩
    rw [aux_sym_407, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (aux_sym_6351 d F β) * g i l - X l ^ e * aux_sym_6351 d (derivationCoeffSumDef D F) β ∈ aux_sym_407 d F := h3 β l
    show _ ∈ aux_sym_407 d F
    convert (aux_sym_407 d F).sub_mem ((aux_sym_407 d F).sum_mem fun i (_ : i ∈ Finset.univ) => (aux_sym_407 d F).mul_mem_left (pderiv i (aux_sym_6351 d F β)) (hY i l)) p using 1
    rw [h_step_3229]
    simp only [mul_sub, Finset.sum_sub_distrib, aux_sym_47, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, aux_sym_838, aux_sym_2364, -, -, -, aux_sym_9482, h_step_15049⟩ := pb s N d E G hh
  rw [← aux_sym_8653] at aux_sym_838 aux_sym_2364 aux_sym_9482 h_step_15049
  have aux_sym_1112 : ∀ f ∈ Submodule.span E (Set.range (aux_sym_6351 d F)), f ∈ Submodule.span E (Set.range G) ∧ aux_decl_520 D f - aux_sym_47 (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨aux_sym_838 β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [aux_decl_520, aux_sym_47]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : aux_decl_520 D (x + y) = aux_decl_520 D x + aux_decl_520 D y := MvPolynomial.ext _ _ fun α => by simp [aux_sym_7769]
      rw [this, aux_eq_lem_4112, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : aux_decl_520 D (c • x) = c • aux_decl_520 D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [aux_sym_7769, mul_comm]
      rw [this, aux_eq_lem_12521, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_3431.ne
  choose c hc using fun j => aux_eq_lem_14170 G j (aux_sym_47 (.of Y) (G j)) (aux_sym_1112 _ ((Submodule.smul_mem_iff _ hα).1 (aux_sym_2364 α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [eq_of_matrix_lem_554, ((ms s N E F).2.2.2.1 d aux_sym_3431.aux_sym_3079).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos aux_sym_3431.pos).ne'), aux_sym_9482, h_step_15049, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_sym_8653, ← hc, add_sub_cancel]
end aux_sym_7646.aux_sym_5752
