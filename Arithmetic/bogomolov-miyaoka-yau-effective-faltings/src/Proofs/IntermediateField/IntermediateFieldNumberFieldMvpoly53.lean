module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation38
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe48
public import Proofs.MvPolynomial.MvpolyPolyAlgHom34

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6323

section MvpolyPolyNs9
variable {σ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_5 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem sum_le_of_mvpoly_finset_lem_10 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

end MvpolyPolyNs9

variable {k : Type} [Field k] [NumberField k]

abbrev auxDef_7758 (k : Type) [Field k] [CharZero k] : AuxNs1828 where
  K := k
  τ := Empty
  y := Empty.elim
  indep := algebraicIndependent_empty_type

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

theorem aux_lem_22119 {g : ℕ} {x : k} (hx : aux_sym_6190 g fun _ : Unit => x) :
    aux_sym_9536 g (auxDef_7758 k).y x :=
  aux_lem_624 (f := fun _ : Unit => (none : Option Empty)) (fun _ _ _ => rfl) hx

theorem finrank_le_lem {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hex : aux_sym_6190 g fun _ : Unit => θ) : finrank ℚ k ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have aux_sym_398 : Polynomial.aeval θ p = 0 := by
    rw [Polynomial.aeval_def, hp, MvPolynomial.eval₂_const_pUnitAlgEquiv, ← MvPolynomial.aeval_def, hz]
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.pUnitAlgEquiv ℤ).injective).2 hH
  have aux_sym_8921 : p.natDegree ≤ g := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hp, MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have h1 := le_totalDegree (mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at h1
    exact absurd (h1.trans hb.1) (by exact_mod_cast not_le.2 hN)
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have aux_sym_2439 : p.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hp0
  have hdvd : minpoly ℚ θ ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rw [Polynomial.aeval_map_algebraMap, aux_sym_398])
  have h1 := IntermediateField.adjoin.finrank hint
  rw [hθ, IntermediateField.finrank_top'] at h1
  rw [h1]
  exact (Polynomial.natDegree_le_of_dvd hdvd aux_sym_2439).trans (Polynomial.natDegree_map_le.trans aux_sym_8921)

theorem aux_lem_31385 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) {g : ℕ} {θ : k}
    (hex : aux_sym_6190 g fun _ : Unit => θ) : ∀ i, aux_sym_9536 (G^[i + 1] g) (auxDef_7758 k).y (θ ^ i) := by
  have hθ : aux_sym_9536 g (auxDef_7758 k).y θ := aux_lem_22119 hex
  intro i
  induction i with
  | zero =>
    have h := (hA (auxDef_7758 k) g θ θ hθ hθ).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at h
    rw [pow_zero, zero_add, Function.iterate_one]
    exact h
  | succ i ih =>
    have h := (hA (auxDef_7758 k) (G^[i + 1] g) (θ ^ i) θ ih (aux_sym_10705 (hG.aux_sym_582 _ _) hθ)).2.1
    rw [pow_succ, Function.iterate_succ_apply' G (i + 1) g]
    exact h

theorem aux_eq_lem_16239 {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (x : k) :
    ∃ a : Fin (finrank ℚ k) → ℚ, x = ∑ j, (a j : k) * θ ^ (j : ℕ) := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hn : (minpoly ℚ θ).natDegree = finrank ℚ k := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hθ, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    have h : x ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := hθ ▸ IntermediateField.mem_top
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  have hf : Polynomial.aeval θ (f %ₘ minpoly ℚ θ) = Polynomial.aeval θ f :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ θ)
  have aux_sym_8921 : (f %ₘ minpoly ℚ θ).natDegree < finrank ℚ k :=
    hn ▸ Polynomial.natDegree_modByMonic_lt f (minpoly.monic hint) (minpoly.ne_one ℚ θ)
  refine ⟨fun j => (f %ₘ minpoly ℚ θ).coeff j, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hf, Polynomial.aeval_eq_sum_range' aux_sym_8921, Finset.sum_range]
  simp [Rat.smul_def]

def auxDef_2563 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[g + 6] g

theorem finrank_sum_le_of_intermediate_field_lem_3 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {g : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : aux_sym_6190 g fun _ : Unit => θ) {x : k}
    (hx : logHeight₁ x ≤ g) : ∃ m : Fin (finrank ℚ k) → ℤ,
      ((2 ^ auxDef_2563 G g).factorial : k) * x = ∑ j, (m j : k) * θ ^ (j : ℕ) ∧
      ∀ j, (m j).natAbs ≤ (2 ^ auxDef_2563 G g).factorial * 2 ^ (auxDef_2563 G g + 1) := by
  classical
  set E := auxDef_7758 k
  set n := finrank ℚ k
  have hn : n ≤ g := finrank_le_lem hθ hex
  set g₂ := G^[g + 5] g
  have hS : auxDef_2563 G g = G g₂ := Function.iterate_succ_apply' G (g + 5) g
  rw [hS]
  have aux_sym_5406 : ∀ j : Fin n, aux_sym_9536 g₂ E.y (θ ^ (j : ℕ)) := fun j =>
    aux_sym_10705 (hG.aux_sym_3857 (by have := j.isLt; omega) le_rfl) (aux_lem_31385 hG hT.1.1 hex j)
  have h7 : 7 * (g + 1) * (n + 1) ≤ g₂ := by
    have h2 : g + 1 ≤ G^[2] g := by have := hG.aux_le_lem_9459 2 g; omega
    have h3 : 7 * (g + 1) ≤ G^[2 + 1] g := hG.aux_sym_351 (by have := hG.aux_le_lem_4309 g; omega) h2
    have h4 : 7 * (g + 1) * (n + 1) ≤ G^[2 + 1 + 1] g := hG.aux_sym_351 h3 (hG.up (i := 2) (by omega) (by omega))
    exact hG.up h4 (by omega)
  have hxs : aux_sym_9536 g₂ E.y x :=
    aux_sym_10705 h7 (aux_lem_22119 (finrank_of_number_field_lem_4 hx))
  have h_step_600 : E.AuxStruct302 g₂ (Empty.elim : Empty → k) :=
    ⟨by simp [E, auxDef_7758], by simp, fun l => l.elim⟩
  have h_step_35200 : E.AuxStruct302 g₂ (fun j : Fin n => θ ^ (j : ℕ)) :=
    ⟨by simp [E, auxDef_7758], by simpa using hn.trans (hG.aux_sym_582 _ _), aux_sym_5406⟩
  obtain ⟨a, ha⟩ := aux_eq_lem_16239 hθ x
  have h_step_26873 : x ∈ Submodule.span (gen (Empty.elim : Empty → k)) (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
    rw [ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : (a j : k) * θ ^ (j : ℕ) =
        (⟨(a j : k), SubfieldClass.ratCast_mem _ _⟩ : gen (Empty.elim : Empty → k)) • θ ^ (j : ℕ) := rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc, hsum⟩ := hT.1.2.2.2.2.2.1 E g₂ Empty (Fin n) Empty.elim (fun j => θ ^ (j : ℕ)) x h_step_600 h_step_35200
    hxs h_step_26873
  have hq : ∀ j, ∃ q : ℚ, c j = (q : k) := fun j => by
    have h := (hc j).1
    simp only [gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
      Set.mem_range] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  haveI : Unique (Option Empty) := ⟨⟨none⟩, fun o => by cases o with | none => rfl | some e => exact e.elim⟩
  have hm : ∀ j, ∃ m : ℤ, ((2 ^ G g₂).factorial : ℚ) * q j = m ∧
      m.natAbs ≤ (2 ^ G g₂).factorial * 2 ^ (G g₂ + 1) := fun j => by
    refine aux_le_lem_2407 (σ := Option Empty) (K := k) ?_
    have h : (fun o : Option Empty => o.elim (c j) E.y) = fun _ => ((q j : ℚ) : k) := by
      funext o
      cases o with
      | none => exact hq j
      | some e => exact e.elim
    rw [← h]
    exact (hc j).2
  choose m hm1 aux_sym_3668 using hm
  refine ⟨m, ?_, aux_sym_3668⟩
  have hsum' : x = ∑ j : Fin n, (c j : k) * θ ^ (j : ℕ) := hsum
  rw [hsum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq j, ← mul_assoc]
  congr 1
  have h := congrArg (fun t : ℚ => (t : k)) (hm1 j)
  push_cast at h
  exact h

theorem aux_le_lem_8643 {r g : ℕ} (p : MvPolynomial (Fin (r + 1)) k) (hp : p.totalDegree ≤ g) :
    p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ i, α i ≤ g := fun α hα i => by
    refine le_trans ?_ ((le_totalDegree hα).trans hp)
    by_cases hi : α i = 0
    · omega
    · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
  let f : (Fin (r + 1) →₀ ℕ) → (Fin (r + 1) → Fin (g + 1)) := fun α i => ⟨min (α i) g, by omega⟩
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ h => by
          ext i
          have h1 := congrArg (fun t => (t i : ℕ)) h
          simp only [f] at h1
          have := hle α hα i
          have := hle β hβ i
          omega
    _ = (g + 1) ^ (r + 1) := by simp

theorem aeval_lem_72 {r : ℕ} (θ : k) (j : ℕ) (α : Fin (r + 1) →₀ ℕ) (c : ℤ) :
    aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X)
        (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      monomial α ((c : k) * θ ^ j) := by
  have h : (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      C c * X none ^ j * rename some (monomial α 1) := by
    rw [rename_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  rw [h, map_mul, map_mul, aeval_rename, map_pow, aeval_C, aeval_X]
  have h2 : ((fun o : Option (Fin (r + 1)) => o.elim (C θ) X) ∘ some) = (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) := rfl
  rw [h2, aeval_monomial, map_one, one_mul, Option.elim, eq_intCast,
    ← map_intCast (C : k →+* MvPolynomial (Fin (r + 1)) k), ← C_pow, monomial_eq, C_mul]

end AuxNs6323

open AuxNs6323 in
theorem aux_lem_15731 : AuxNs6323 := by
  intro G G' aux_sym_5952 hT g k _ _ θ r hθ hex hr
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  set s := auxDef_2563 G g
  set N := (2 ^ s).factorial
  set M := N * 2 ^ (s + 1)
  set n := finrank ℚ k
  have hn : n ≤ g := finrank_le_lem hθ hex
  have h1 : 2 ^ s ≤ G^[g + 7] g := hG.aux_sym_1341 (i := g + 6) le_rfl
  have h_step_41110 : N ≤ G^[g + 8] g := hG.aux_le_lem_55 h1
  have hlt : s < G^[g + 7] g := by
    rw [show g + 7 = (g + 6) + 1 from rfl, Function.iterate_succ_apply']
    exact hG.aux_sym_117 _
  have h2 : 2 ^ (s + 1) ≤ G^[g + 8] g := hG.aux_sym_1341 (i := g + 7) (by omega)
  have h_step_35219 : M ≤ G^[g + 9] g := hG.aux_sym_351 h_step_41110 h2
  have h_step_36631 : g + (g + 9) ≤ G^[g + 9] g := hG.aux_le_lem_9459 (g + 9) g
  have h_step_56129 : g * M ≤ G^[g + 10] g := hG.aux_sym_351 (i := g + 9) (by omega) h_step_35219
  have h_step_38512 : (g + 1) ^ (r + 1) ≤ G^[g + 10] g := hG.aux_sym_32 (i := g + 9) (by omega) (by omega)
  have h_step_25259 : (g + 1) ^ (r + 1) * (g * M) ≤ G^[g + 11] g := hG.aux_sym_351 h_step_38512 h_step_56129
  have h_step_46925 : g + 99 ≤ G^[99] g := hG.aux_le_lem_9459 99 g
  have h_step_40805 : G^[g + 11] g ≤ G' g := by
    refine (hG.aux_le_lem_5661 (n := g + 11) (by omega)).trans ?_
    simpa using aux_sym_5952.2 g
  have h_step_44179 : g + (g + 11) ≤ G^[g + 11] g := hG.aux_le_lem_9459 (g + 11) g
  have h_step_23302 : g + g ≤ G' g := by omega
  refine ⟨N, Nat.factorial_ne_zero _, fun p hpd hph => ?_⟩
  have h_step_36023 : ∀ α, logHeight₁ (p.coeff α) ≤ g := by
    intro α
    by_cases hα : α ∈ p.support
    · refine le_trans ?_ hph
      exact Finset.single_le_sum (f := fun β => logHeight₁ (p.coeff β)) (fun β _ => zero_le_logHeight₁ _) hα
    · rw [notMem_support_iff.1 hα, logHeight₁_zero]
      positivity
  choose m hm hmb using fun α => finrank_sum_le_of_intermediate_field_lem_3 hG hT hθ hex (h_step_36023 α)
  let q : MvPolynomial (Option (Fin (r + 1))) ℤ :=
    ∑ α ∈ p.support, ∑ j : Fin n, monomial (Finsupp.single none (j : ℕ) + α.mapDomain some) (m α j)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α hα => ?_)
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have h1 := le_totalDegree hα
    have h2 := j.isLt
    simp only [id] at h1 ⊢
    omega
  · show mvpolyCoeffSumDef_22 q ≤ 2 ^ G' g
    calc mvpolyCoeffSumDef_22 q ≤ ∑ α ∈ p.support, ∑ j : Fin n, (m α j).natAbs :=
          (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun α _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
            (Finset.sum_le_sum fun j _ => (aux_lem_17249 _ _).le))
      _ ≤ ∑ _α ∈ p.support, ∑ _j : Fin n, M := Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => hmb α j
      _ = p.support.card * (n * M) := by simp
      _ ≤ (g + 1) ^ (r + 1) * (g * M) := Nat.mul_le_mul (aux_le_lem_8643 p hpd) (Nat.mul_le_mul_right _ hn)
      _ ≤ G' g := h_step_25259.trans h_step_40805
      _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le
  · show aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q = C (N : k) * p
    have hα : ∀ α, ∑ j : Fin n, monomial α ((m α j : k) * θ ^ (j : ℕ)) = monomial α ((N : k) * p.coeff α) :=
      fun α => by rw [hm α, map_sum]
    simp only [q, map_sum, aeval_lem_72, hα]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [C_mul_monomial]

end AuxNs3019.AuxNs3294
