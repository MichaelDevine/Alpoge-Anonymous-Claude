import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe4

set_option autoImplicit false

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037

theorem aux_sym_7646.E.aux_sym_7683.eq_of_matrix_ring_hom_lem_17 {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : aux_sym_7646.aux_sym_6570 s N A) : aux_sym_7646.aux_sym_6299 (g.map ψ) (map ψ F) = map ψ (aux_sym_7646.aux_sym_6299 g F) := by
  unfold aux_sym_7646.aux_sym_6299
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem aux_sym_7646.E.aux_lem_29496 : aux_sym_7646.AuxStruct3 → aux_sym_7646.E.AuxStruct338 → aux_sym_7646.E.finrankRingHomComplexDef := by
  intro _ e
  obtain ⟨aux_sym_10046, h4, aux_sym_9345⟩ := e.fld_502
  have aux_sym_3549 := e.fld_1204
  have aux_sym_3452 := e.aux_sym_9467
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((aux_sym_3549 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((aux_sym_3549 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have aux_sym_1123 : Computable fun σ => (σ + 1) ^ (σ * σ) := ((aux_sym_3549 _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → AuxNs32 H x → AuxNs32 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => aux_sym_10046 σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad aux_sym_1123 (cs 1))) (cs 0)) (cs 1)) aux_sym_1123, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H h_step_49344 h_step_18773 H0 ⟨g, g', gg, aux_sym_4870, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := finrank_ring_hom_le_of_matrix_lem φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := aux_sym_4870 i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have h_step_39824 : N ≤ σ := by omega
  have aux_sym_3178 : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ h_step_49344) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h_step_39824 h_step_39824))))
  generalize (σ + 1) ^ (σ * σ) = m at aux_sym_3178 ⊢
  have aux_sym_7933 := (aux_sym_3452 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, AuxNs32 (aux_sym_2926 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono aux_sym_7933
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, aux_sym_3178.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((aux_sym_3452 (aux_sym_10046 σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 aux_sym_3178).1.trans
      ((aux_sym_3452 _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (aux_sym_9345 σ k h_step_49344 p h_step_18773 L _ _ _ (H0.trans aux_sym_7933) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, aux_sym_7646.E.aux_sym_7683.eq_of_matrix_ring_hom_lem_17, coeff_map] at q
  exact q
