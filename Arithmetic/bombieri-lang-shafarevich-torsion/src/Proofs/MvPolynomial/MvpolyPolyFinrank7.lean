import Proofs.NumberField.NumberFieldMvpolyMatrix68
import Proofs.NumberField.NumberFieldMvpolyPoly2
set_option autoImplicit false

namespace AuxNs3482.C
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333 aux_sym_9152 Height
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_decl_372 aux_sym_349 aux_eq_lem_7967)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem aux_lem_4710 {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (auxDef_6344 a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.aux_sym_373 (a := 4)).mul h))).aux_sym_224
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem aux_lem_804 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_388 a p) (l : a ≤ b) : aux_sym_388 b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem of_mvpoly_lem_189 {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : aux_sym_388 g p) :
    aux_sym_388 g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (coeff_sum_eq_of_mvpoly_lem_19 i p).trans_le h.2⟩
theorem aux_sym_8438 (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 Ω).injective
theorem gen {P : AuxNs3009 (Option γ)} (h : auxDef_1846 g P) (c : γ → aux_sym_7787) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra aux_sym_7787 Ω] {a : Ω}
    (t : ¬IsAlgebraic aux_sym_7787 a) : ∃ μ, aux_sym_388 (auxDef_6344 g g) μ ∧ aux_decl_292 c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra aux_sym_7787 Ω'] (b : Ω'), Polynomial.aeval b (aux_decl_292 c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap aux_sym_7787 Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap aux_sym_7787 Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, aux_sym_2778, y2, h_step_28263⟩ := h
  have := aux_sym_8438 Ω
  obtain ⟨μ, R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := AuxNs3482.aux_decl_128 _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap aux_sym_7787 Ω (c j)) aux_sym_2778 y2
  refine ⟨μ, aux_lem_804 r1 (Nat.sub_le _ _), fun z => r2 ((poly_alg_hom_eq_lem_31 a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := aux_sym_8438 Ω'
  rw [h_step_28263, h_step_28263]
  exact aux_sym_8663 Ω' _ (fun z => n ((poly_alg_hom_eq_lem_31 b).trans z)) fun r m => (poly_alg_hom_eq_lem_31 b).symm.trans (by
    rw [show aux_decl_292 c r = 0 from by_contra fun z => t ⟨_, z, (poly_alg_hom_eq_lem_31 a).trans (aux_sym_1252 r m).2⟩, map_zero])
theorem aeval_ne_zero_of_mvpoly_lem_15 (d : aux_sym_4686) {μ : MvPolynomial γ ℤ} (h : aux_sym_388 g μ) : auxDef_1846 (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : aux_sym_360 (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, of_mvpoly_lem_189 Sum.inr_injective h, fun Ω _ c => mvpoly_aeval_eq_lem_134 c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem aux_lem_29336 {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, aux_sym_388 g r) :
    auxDef_1846 g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => of_mvpoly_lem_189 Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [mvpolyAevalDef_79, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem aux_sym_191 (d : aux_sym_4686) {P : AuxNs3009 γ} (h : auxDef_1846 g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : AuxNs3009 γ, auxDef_1846 (2 * auxDef_6344 g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, aux_sym_2778, y2, h_step_28263⟩ := h
  obtain ⟨μ, R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := AuxNs3482.aux_decl_128 _ ι κ F g g Y c aux_sym_2778 y2
  have a := d.and (aeval_ne_zero_of_mvpoly_lem_15 d (aux_lem_804 r1 (Nat.sub_le _ _))) (aux_lem_29336 fun r m => (aux_sym_1252 r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (aux_sym_1252 r m).2⟩, fun Ω _ _ _ c' u p => n ((h_step_28263 F c).2 ((aux_sym_8663 Ω c' u.1 u.2).1 ((h_step_28263 Ω c').1 p)))⟩
theorem aux_decl_152 (K : aux_sym_349) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * aux_decl_372 ![1, (x : aux_sym_7787)] := by
  rw [show ![1, (x : aux_sym_7787)] = fun i => ((![1, x] i : K.F) : aux_sym_7787) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), aux_eq_lem_7967,
    mul_div_cancel₀ _ (aux_sym_10004.aux_sym_295 K.F).ne']
theorem aux_le_lem_6080 (n : ℕ) : aux_decl_372 ![1, (n : aux_sym_7787)] ≤ n + 1 := by
  have := finrank_le_lem_69 (K := (aux_sym_349.gen ![0]).F) n
  rw [aux_decl_152] at this
  exact le_of_mul_le_mul_left this (aux_sym_10004.aux_sym_295 _)
theorem sum_le_of_mvpoly_option_lem [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : aux_sym_388 g μ) {c : γ → aux_sym_7787} (n : aux_decl_292 c μ ≠ 0) {a : aux_sym_7787}
    (h : (aux_decl_292 c μ).eval a = 0) : aux_decl_372 ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, aux_decl_372 ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : aux_sym_349) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F aux_sym_7787 a' ∧ c = algebraMap K.F aux_sym_7787 ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, aux_sym_349.aux_sym_6336 _ none⟩, fun j => ⟨_, aux_sym_349.aux_sym_6336 _ (some j)⟩, rfl, rfl⟩
  rw [← eq_of_ring_hom_lem_261] at n h
  have := aux_sym_196 b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F aux_sym_7787).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [aux_decl_152] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (aux_sym_10004.aux_sym_295 _)

theorem aux_sym_369 : auxDef_388 := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc aux_sym_7787), ¬IsAlgebraic aux_sym_7787 t :=
    ⟨algebraMap (RatFunc aux_sym_7787) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, aux_sym_1112, aux_sym_9946⟩ := gen d c ht
  have e := aux_lem_4710 (Le.aux_decl_256 (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize auxDef_6344 g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := aux_decl_769 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.aux_decl_256 (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(aux_decl_292 c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (mvpoly_le_lem_210.trans (m1.1.trans (aux_decl_769 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots aux_sym_1112).2
      (by_contra fun z => ht (al _ t ((aux_sym_9946 aux_sym_7787 a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, aux_decl_372 ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((sum_le_of_mvpoly_option_lem m1 aux_sym_1112 ((Polynomial.mem_roots aux_sym_1112).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end AuxNs3482.C
