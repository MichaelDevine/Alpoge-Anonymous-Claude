import Proofs.NumberField.NumberFieldMvpolyMatrix33

namespace AuxNs6749

open AuxNs2565 MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem eval_of_mvpoly_ring_hom_lem_8 {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem aux_lem_30828 {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : aux_sym_270 β m G) (hn : m ≤ n) : aux_sym_270 β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem AuxNs558.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : AuxNs558 β G) : AuxNs558 β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine eval_of_mvpoly_ring_hom_lem_8 T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem AuxNs558.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : AuxNs558 β G) : AuxNs558 β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem iff_of_mvpoly_lem_39 {G : MvPolynomial ι R} : AuxNs558 (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem of_mvpoly_lem_327 [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : aux_sym_270 β n G) : aux_sym_270 β' n (rename φ G) := by
  refine ⟨AuxNs558.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem aux_eq_zero_lem_1927 [Fintype ι] (x w : ι → F) (c : R) : AuxNs336 x w (C c) = 0 := by
  simp [AuxNs336]

private theorem eq_of_mvpoly_lem_288 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    AuxNs336 x w (p + q) = AuxNs336 x w p + AuxNs336 x w q := by
  simp [AuxNs336, mul_add, Finset.sum_add_distrib]

private theorem aux_eq_lem_14634 [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    AuxNs336 x w (p * q) = aeval x p * AuxNs336 x w q + aeval x q * AuxNs336 x w p := by
  simp only [AuxNs336, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem mvpoly_eq_lem_154 [Fintype ι] (x w : ι → F) (l : ι) : AuxNs336 x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [AuxNs336, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem eq_of_mvpoly_lem_58 [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    AuxNs336 x w (rename φ G) = AuxNs336 (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, aux_eq_zero_lem_1927, aux_eq_zero_lem_1927]
  | add p q hp hq => rw [map_add, eq_of_mvpoly_lem_288, eq_of_mvpoly_lem_288, hp, hq]
  | mul_X p l hp => simp [aux_eq_lem_14634, mvpoly_eq_lem_154, hp, aeval_rename]

theorem aeval_eq_of_mvpoly_lem_107 (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (aux_sym_124 z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [aux_sym_124]
  | add p q hp hq => simpa [aux_sym_124] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold aux_sym_124 at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem eq_of_mvpoly_lem_266 [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    AuxNs336 x w (aux_sym_124 z G) = AuxNs336 (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [aux_sym_124, aeval_C, MvPolynomial.algebraMap_apply, aux_eq_zero_lem_1927, aux_eq_zero_lem_1927]
  | add p q hp hq =>
    unfold aux_sym_124 at hp hq ⊢
    rw [map_add, eq_of_mvpoly_lem_288, eq_of_mvpoly_lem_288, hp, hq]
  | mul_X p l hp =>
    have e := aeval_eq_of_mvpoly_lem_107 z x p
    unfold aux_sym_124 at hp e ⊢
    rw [map_mul, aux_eq_lem_14634, aux_eq_lem_14634, hp, e, mvpoly_eq_lem_154, aeval_X]
    cases l <;> simp [aux_eq_zero_lem_1927, mvpoly_eq_lem_154]

theorem mvpoly_le_lem_204 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (aux_sym_124 z G).totalDegree ≤ G.totalDegree := by
  rw [aux_sym_124, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem AuxNs558.aux_sym_124 {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : AuxNs558 aux_sym_55 G) :
    AuxNs558 Prod.fst (aux_sym_124 z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [AuxNs6749.aux_sym_124, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine eval_of_mvpoly_ring_hom_lem_8 T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (aux_sym_55 (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, aux_sym_55, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (aux_sym_55 (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, aux_sym_55, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end AuxNs6749
