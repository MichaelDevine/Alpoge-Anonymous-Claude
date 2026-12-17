import Proofs.MvPolynomial.MvpolyPolyIdeal51
import Proofs.Valuation.ValuationMatrixLocalRingLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs5354
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs6496 aux_sym_6671.H.AuxNs991
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
variable {σ κ K L F R : Type} [Field K] [Field L] [Field F] [CommRing R]

def aux_sym_9687 (α : R →+* L) (β : R →+* F) : Subring (L × F) where
  carrier := {z | ∃ d f, β d ≠ 0 ∧ α d * z.1 = α f ∧ β d * z.2 = β f}
  mul_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', f * f', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', d' * f + d * f', by rw [map_mul]; exact mul_ne_zero a a',
    by simp only [map_mul, map_add, ← b, ← b', Prod.fst_add]; ring, by simp only [map_mul, map_add, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨1, 0, by simp⟩
  neg_mem' := fun ⟨d, f, a, b, c⟩ => ⟨d, -f, a, by simp [b], by simp [c]⟩
theorem ring_hom_eq_lem_4 [IsAlgClosed F] (α : R →+* L) (β : R →+* F) (h : ∀ f, α f = 0 → β f = 0) {w : κ → L} {w' : κ → F}
    (m : ∀ k, (w k, w' k) ∈ aux_sym_9687 α β) : ∃ φ : aux_decl_700 w →+* F, ∀ k, val φ (w k) = w' k := by
  have key : ∀ f : MvPolynomial κ ℤ, (aeval w f, aeval w' f) ∈ aux_sym_9687 α β := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨1, a, by simp⟩
    | add f g a b => simpa using add_mem a b
    | mul_X f k a => simpa using mul_mem a (m k)
  obtain ⟨φ, e⟩ := AuxNs4558.ext _ (aux_decl_700 w) F ((aux_sym_1037 w).codRestrict _ (aux_sym_8037 _ (aux_mem_lem_689 w))) (aux_sym_1037 w') (fun a =>
    aux_sym_9078.aux_sym_6091.aux_sym_5800.of_ring_hom_lem_123 (i := (aux_decl_700 w).subtype) Subtype.val_injective (aux_iff_lem_1957.1 a.2)) fun f hf => by
      obtain ⟨d, g, a, b, c⟩ := key f
      rw [show aeval w f = 0 from congrArg Subtype.val hf, mul_zero] at b
      exact (mul_eq_zero.1 (c.trans (h g b.symm))).resolve_left a
  exact ⟨φ, fun k => by
    rw [aux_lem_9595 φ (aux_mem_lem_689 w k), ← aeval_X (R := ℤ) w' k]
    exact (congrArg φ (Subtype.ext (aeval_X (R := ℤ) w k).symm)).trans (RingHom.congr_fun e (X k))⟩
theorem aux_sym_94 (j : R →+* L) (hj : Function.Injective j) (q : R →+* F) (W : ValuationSubring F) (hq : ∀ x, q x ∈ W) :
    ∃ O : ValuationSubring L, ∀ x, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ W.valuation (q x) < 1) := by
  let β := (IsLocalRing.residue W).comp (q.codRestrict W hq)
  have hβ : ∀ x, β x = 0 ↔ W.valuation (q x) < 1 := fun x => (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let A := (aux_sym_9687 j β).map (RingHom.fst _ _)
  have hA : ∀ x, j x ∈ A := fun x => ⟨(j x, β x), ⟨1, x, by simp⟩, rfl⟩
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) ⟨⟨⟨{a | (a.1, 0) ∈ aux_sym_9687 j β}, fun a b => by
    simpa using (aux_sym_9687 j β).add_mem a b⟩, zero_mem (aux_sym_9687 j β)⟩, fun ⟨_, z, a, rfl⟩ _ b => by simpa [Prod.mul_def] using (aux_sym_9687 j β).mul_mem a b⟩ (by
      rw [Ne, Ideal.eq_top_iff_one]
      rintro ⟨d, f, a, b, c⟩
      exact a (hj ((mul_one _).symm.trans b) ▸ c.symm.trans (mul_zero _)))
  refine ⟨O, fun x => ⟨h1 (hA x), fun h => ?_, fun h => O.mem_nonunits_iff.1 (h2 ⟨⟨_, hA x⟩, ⟨1, x, by simp [(hβ x).2 h]⟩, rfl⟩)⟩⟩
  by_contra hn
  rw [← hβ] at hn
  have h0 : j x ≠ 0 := fun e => hn (by rw [hj (e.trans (map_zero j).symm), map_zero])
  rcases O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h) with e | e
  exacts [h0 e, e (h1 ⟨((j x)⁻¹, (β x)⁻¹), ⟨x, 1, hn, by simp [h0], by simp [hn]⟩, rfl⟩)]
theorem mem_of_ring_hom_lem_35 (i : K →+* L) {t : κ → K} {T : σ → L} (h : ∀ r, i (t r) ∈ aux_decl_700 T) {a : K} (ha : a ∈ aux_decl_700 t) : i a ∈ aux_decl_700 T :=
  aux_iff_lem_131.2 fun O hO => aux_iff_lem_131.1 ha (O.comap i) fun r => aux_iff_lem_131.1 (h r) O hO
theorem aux_mem_lem_2315 {T : σ → L} {a : L} {E : ℕ} (aux_sym_5432 : 0 < E) (h : a ^ E ∈ aux_decl_700 T) : a ∈ aux_decl_700 T := aux_iff_lem_131.2 fun O hO =>
  (O.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' aux_sym_5432.ne').1
    (map_pow O.valuation a E ▸ (O.valuation_le_one_iff _).2 (aux_iff_lem_131.1 h O hO)))
theorem alg_hom_lem_107 [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : κ → L) : IsLocallyConstant fun (g : L ≃ₐ[K] L) k => g (x k) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (Filter.eventually_all.2 fun k => (aux_sym_6671.N.aux_sym_904 (x k)).eventually_eq g).mono fun _ => _root_.funext

variable [CharZero K] [IsAlgClosed K]
theorem aux_sym_7565 {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (j : K →+* ℂ) (k : Fin n → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L),
      IsTranscendenceBasis ℚ T ∧ (∀ a, J (i a) = j a) ∧ (∀ r, i (t r) = T (.inl 0) ^ k r * T (.inr r)) ∧
      ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0 := by
  obtain ⟨L, _, _, _, τ, hτ⟩ := aux_lem_15288 K 1
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have tr := transcendental_iff.1 (hτ.1.transcendental 0)
  have e : ∀ r, algebraMap K L (t r) = τ 0 ^ k r * (algebraMap K L (t r) / τ 0 ^ k r) := fun r =>
    (mul_div_cancel₀ _ (pow_ne_zero _ (hτ.1.ne_zero 0))).symm
  have b := ht.sumElim_comp hτ
  obtain ⟨z, hz⟩ := (aux_sym_9078.F.aux_lem_3728 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 (1 + n)
  obtain ⟨J, -⟩ := aux_sym_240 b ((hz.restrictScalars (R := ℚ) (algebraMap ℚ _).injective).comp _ finSumFinEquiv.injective)
  have := ht.isAlgebraic_field
  have aux_sym_1123 : Countable (AuxNs187 t) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range t).le_aleph0) le_rfl))
  have aux_sym_9065 : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 t) K).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  let f := J.comp (algebraMap K L)
  obtain ⟨s, hs⟩ := (aux_sym_9078.F.aux_lem_3728 f.fieldRange f.rangeRestrictFieldEquiv.symm.injective.countable).1
    (j.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  refine ⟨L, _, ‹_›, ‹_›, algebraMap K L, s.toRingHom.comp J, Sum.elim τ fun r => algebraMap K L (t r) / τ 0 ^ k r, aux_sym_4025 b ?_,
    fun a => (hs (f.rangeRestrictFieldEquiv a)).trans (congrArg j (f.rangeRestrictFieldEquiv.symm_apply_apply a)), e, tr⟩
  rintro (r | r)
  exacts [aux_sym_1568 _ (Sum.inl r), Set.mem_of_eq_of_mem (e r) (mul_mem (pow_mem (aux_sym_1568 _ (Sum.inl 0)) _) (aux_sym_1568 _ (Sum.inr r)))]
theorem mvpoly_poly_eq_zero_lem_7 [Fintype σ] {T : σ → K} (hT : IsTranscendenceBasis ℚ T) {x : K} {Z : ℕ} (x0 : x ≠ 0) (h : aux_sym_1830 T x Z) (d : aux_sym_377 T x ≤ Z) :
    ∃ (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ) (N : ℕ), Q.eval₂ (aux_sym_1037 T) x = 0 ∧ ν.degree = (Q.coeff 0).totalDegree ∧
      N = ((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν).natAbs ∧ 0 < N ∧ N ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) := by
  have := hT.isAlgebraic_field
  obtain ⟨Q, -, -, aux_sym_4257, aux_sym_9620⟩ := AuxNs366.aux_lem_226 σ K T hT x h.1
  obtain ⟨a, b⟩ := aux_sym_2249.aux_decl_233 σ _ _ _ (aux_sym_9620 _ _ (aux_le_lem_8195 Z) h 0)
  have ne : Q.coeff 0 ≠ 0 := fun e => minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := AuxNs187 T) x) x0
    ((algebraMap (AuxNs187 T) K).injective (by rw [← Polynomial.coeff_map, ← aux_sym_4257, Polynomial.coeff_map, e, map_zero, map_zero]))
  obtain ⟨ν, n1, aux_sym_6544⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 ne) fun s : σ →₀ ℕ => s.sum fun _ e => e
  have dg : ν.degree = (Q.coeff 0).totalDegree := aux_sym_6544.symm
  refine ⟨Q, ν, _, by rw [← Polynomial.eval_map, aux_sym_4257, Polynomial.eval_map_algebraMap, minpoly.aeval], dg, rfl,
    Int.natAbs_pos.2 (mul_ne_zero (Int.natCast_ne_zero.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne')
      (mem_support_iff.1 n1)), ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have le : ∑ i, ν i ≤ Z * Z := (Finsupp.degree_eq_sum ν).symm.trans_le (dg.trans_le (a.trans (Nat.mul_le_mul_right _ d)))
  refine aux_le_lem_10267 ((Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)).trans ((Nat.factorial_le le).trans
    ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)))) ?_
  have := (b ν).trans (show _ ≤ (2 : ℝ) ^ ((Z + 1) * Z) by rw [← pow_succ', ← pow_mul]; exact aux_le_lem_115 (Nat.mul_le_mul_left _ d))
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

end aux_sym_6671.H.AuxNs5354
