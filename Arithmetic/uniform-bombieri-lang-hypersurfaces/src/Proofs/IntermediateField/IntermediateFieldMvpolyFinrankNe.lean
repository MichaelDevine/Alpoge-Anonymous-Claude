import Proofs.IntermediateField.IntermediateFieldValuationMvpoly60
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3107.Y
open IntermediateField Set Module AuxNs2186.AuxNs6517.W AuxNs2186.AuxNs3107.V
open Fintype (card)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype τ] {z : ι → K} {b φ : K} {c c' s : ℕ}

theorem aux_sym_1126 {x : τ → K} (h : ∀ i, ∃ φ ≠ (0 : K), H k z c φ ∧ H k z c (φ * x i)) : ∃ φ ≠ (0 : K), H k z (card τ * c) φ ∧ ∀ i, H k z (card τ * c) (φ * x i) := by
  classical
  choose g aux_sym_6713 g1 g2 using h
  have aux_sym_10448 : ∑ _i : τ, c ≤ card τ * c := by rw [Finset.sum_const, smul_eq_mul]; rfl
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_6713 i, (aux_sym_8200 _ fun i _ => g1 i).mono aux_sym_10448, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((aux_sym_8200 _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ i)).trans_le aux_sym_10448)
theorem aux_sym_903 (n : card τ ≤ s) {w : τ → K} (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) {e : ℕ} (x : τ → Fin (e + 1)) :
    H k z (s * c * e) ((∏ _o : τ, φ ^ e) * ∏ o, w o ^ (x o : ℕ)) := by
  rw [← Finset.prod_mul_distrib]
  refine (aux_sym_8200 _ (d := fun _ => c * e) fun o _ => ?_).mono (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ n)
  have := (aux_sym_5406 h (e - x o)).mul (aux_sym_5406 (hw o) (x o))
  rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
theorem aux_sym_8888 [CharZero k] (aux_sym_6750 : AuxNs2186.mvpolyAevalDef_80) (hz : IsTranscendenceBasis k z) [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s)
    (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b) (n : card ι ≤ s) {ι' : Type} [Finite ι'] {x : ι' → K} (aux_sym_4382 : adjoin k (range x) = ⊤) {l : τ → K}
    (aux_sym_1545 : card τ ≤ s + 1) (dep : ¬ AlgebraicIndependent k l) (aux_sym_5027 : φ ≠ 0) (h : H k z c φ) (hl : ∀ o, H k z c (φ * l o)) (hx : ∀ o, H k z c (φ * x o)) :
    ∃ P ≠ (0 : MvPolynomial τ k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + (s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval l P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  obtain ⟨R, m, r, y, lR, yx, h_step_42991, e1, e2⟩ := AuxNs6587.W.aux_decl_33 x aux_sym_4382 (hz.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype ι)) (l ∘ (Fintype.equivFin τ).symm)
    (mt (algebraicIndependent_equiv _).1 dep)
  have lR : ∀ i, l i ∈ R := fun i => by simpa using lR (Fintype.equivFin τ i)
  have aux_sym_7635 : LinearIndependent k fun α : τ → Fin (e + 1) => (⟨∏ i, l i ^ (α i : ℕ), prod_mem fun i _ => pow_mem (lR i) _⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap
    (AuxNs6587.W.box l e fun A d v => by_contra fun aux_sym_2105 => q A aux_sym_2105 (d.trans (Nat.mul_le_mul_right e aux_sym_1545)) v)
  have p0 : ∀ (σ : Type) [Fintype σ], ∏ _o : σ, φ ^ e ≠ 0 := fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ aux_sym_5027
  have li := (linearIndependent_smul aux_sym_7635 (AuxNs6587.W.box y e fun A _ v => h_step_42991 (v.trans (map_zero _).symm))).map'
    (LinearMap.mulLeft k ((∏ _o : τ, φ ^ e) * ∏ _o : Fin m, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero (p0 _) (p0 _))))
  have := card_le_of_lin_indep_lem aux_sym_6750 hz.1 hs top hb li (c := (s + 1) * c * e + (s + 1) * c * e) fun x => by
    have := (aux_sym_903 aux_sym_1545 h hl x.1).mul (aux_sym_903 (w := y) (s := s + 1) (by rw [Fintype.card_fin]; omega) h (fun o => by obtain ⟨i, e⟩ := yx o; exact e ▸ hx i) x.2)
    rwa [mul_mul_mul_comm] at this
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_right e.succ_pos (show card ι + 1 ≤ card τ + m by omega)).trans this
  have aux_sym_8407 : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right aux_sym_8407 n))
  omega
theorem aux_sym_1281 [CharZero k] {Ω μ ν : Type} [Field Ω] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Finite μ] [Finite ν] {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {e : μ → Ω} (aux_sym_7413 : adjoin k (range e) = ⊤) {g : ν → K} (tg : adjoin Ω (range g) = ⊤) : ∃ (d : ℕ) (u : Fin d → K) (θ : K), (∀ i, u i ∈ range g) ∧ IsTranscendenceBasis Ω u ∧
      θ ∈ Submodule.span k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ∧ adjoin k (range fun o : Option (τ ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω K ∘ t) u)) = ⊤ := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin Ω (range g)) K := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, tg.ge trivial⟩ : adjoin Ω (range g)))⟩
  obtain ⟨d, u, aux_sym_10248, hu⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range g) ∧ IsTranscendenceBasis Ω y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range g)
    have := ((finite_range g).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have := (aux_sym_9017.alg_hom_lem_93 ht hu).isAlgebraic_field
  have tt : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) = ⊤ := top_unique fun x _ => by
    have : x ∈ adjoin Ω (range g) := tg.ge trivial
    induction this using adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r => exact (adjoin_le_iff (T := (adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g))).comap (IsScalarTower.toAlgHom k Ω K))).2 (by
        rintro _ ⟨i, rfl⟩; exact subset_adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ⟨.inl i, rfl⟩) (aux_sym_7413.ge trivial)
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  obtain ⟨t1, _⟩ := eq_of_intermediate_field_lem_27 (adjoin k (range (Sum.elim (algebraMap Ω K ∘ t) u))) (finite_range _) tt
  obtain ⟨θ, m, t2⟩ := aux_sym_9431 _ t1
  refine ⟨d, u, θ, aux_sym_10248, hu, m, ?_⟩
  have aux_sym_9222 : adjoin k (insert θ (range (Sum.elim (algebraMap Ω K ∘ t) u))) = ⊤ := by rw [← union_singleton, ← adjoin_adjoin_left, t2, restrictScalars_top]
  rw [Option.range_eq]
  exact aux_sym_9222
theorem aux_sym_2926 {s c : ℕ} (hc : c = (s + s * s + (s + 1)) * (s * s + s + 1)) :
    s + (s + 1) * (s * ((s + 1) * c + (s + 1) * c + (s * s + s) * s + 1) ^ s) ≤ W.aux_sym_2532 7 (100 ^ 2) s := by
  have h : W.aux_sym_5701 7 5 s ((s + 1) * c) := hc ▸ .mul (.aux_decl_289 .aux_decl_256) (.mul (.add (.add .aux_decl_256 (.mul .aux_decl_256 .aux_decl_256)) (.aux_decl_289 .aux_decl_256)) (.aux_decl_289 (.add (.mul .aux_decl_256 .aux_decl_256) .aux_decl_256)))
  exact W.aux_sym_5701.mono (j := 12) (.add .aux_decl_256 (.mul (.aux_decl_289 .aux_decl_256) (.mul .aux_decl_256 (.pow (.aux_decl_289 (.add (.add h h) (.mul (.add (.mul .aux_decl_256 .aux_decl_256) .aux_decl_256) .aux_decl_256))) .aux_decl_256))))
end AuxNs2186.AuxNs3107.Y
