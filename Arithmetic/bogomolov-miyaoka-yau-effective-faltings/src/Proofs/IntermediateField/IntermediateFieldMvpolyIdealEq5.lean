import Proofs.MvPolynomial.MvpolyAeval3

namespace AuxNs4536

namespace AuxNs5287

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aux_iff_lem_855 {y : Fin (r + 1) → E} : mvpolyAevalDef_109 ρ ∅ y ↔ AuxNs434 ρ y := by
  simp [mvpolyAevalDef_109]

private theorem aux_lem_26019 (hρ : AuxNs3019.AuxNs3294.AuxNs70 ρ) {y : Fin (r + 1) → E} (hy : AuxNs434 ρ y)
    {u : E} (hu : u ≠ 0) : AuxNs434 ρ (u • y) := by
  refine ⟨smul_ne_zero hu hy.1, fun i => ?_⟩
  obtain ⟨e, he⟩ := hρ i
  rw [aeval_eq_of_mvpoly_lem_114 he, hy.2 i, mul_zero]

private theorem aux_iff_lem_451 (hρ : AuxNs3019.AuxNs3294.AuxNs70 ρ) {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ}
    (hp : p.IsHomogeneous e) (c : Fin (r + 1)) :
    (∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y c = 1 → aeval y p = 0) ↔
      ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y (p * X c) = 0 := by
  constructor
  · intro h y hy
    rw [map_mul, aeval_X]
    by_cases hc : y c = 0
    · rw [hc, mul_zero]
    · have h1 := h _ (aux_lem_26019 hρ hy (inv_ne_zero hc)) (by simp [hc])
      rw [aeval_eq_of_mvpoly_lem_114 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))] at h1
      rw [h1, zero_mul]
  · intro h y hy hc
    simpa [hc] using h y hy

private theorem aeval_iff_of_mvpoly_lem_17 (hirr : mvpolyAevalDef_12 ρ ∅ E) {p c : MvPolynomial (Fin (r + 1)) k} {a b : ℕ}
    (hp : p.IsHomogeneous a) (hc : c.IsHomogeneous b)
    (aux_sym_8036 : ∃ y : Fin (r + 1) → E, AuxNs434 ρ y ∧ aeval y c ≠ 0) :
    (∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y (p * c) = 0) ↔
      ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y p = 0 := by
  constructor
  · intro h
    rcases hirr.2 p c a b hp hc fun y hy => h y (aux_iff_lem_855.1 hy) with h' | h'
    · exact fun y hy => h' y (aux_iff_lem_855.2 hy)
    · obtain ⟨y, hy, h_step_52055⟩ := aux_sym_8036
      exact absurd (h' y (aux_iff_lem_855.2 hy)) h_step_52055
  · intro h y hy
    rw [map_mul, h y hy, zero_mul]

private def mvpolyIdealAevalDef (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (E : Type) [Field E] [Algebra k E]
    (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y o = 1 → aeval y a = 0}
  add_mem' ha hb y hy h1 := by rw [map_add, ha y hy h1, hb y hy h1, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c a ha y hy h1 := by rw [smul_eq_mul, map_mul, ha y hy h1, mul_zero]

private theorem aeval_iff_of_mvpoly_lem {o : Fin (r + 1)} {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ mvpolyIdealAevalDef ρ E o ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y o = 1 → aeval y a = 0 :=
  Iff.rfl

theorem aux_lem_9777 (hρ : AuxNs3019.AuxNs3294.AuxNs70 ρ) (hirr : mvpolyAevalDef_12 ρ ∅ E) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ξ o = 1 ∧
      (∀ i, aeval ξ (ρ i) = 0) ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
      ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
        (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y b = 1 → aeval y a = 0) := by
  classical
  obtain ⟨aux_sym_3129, hy0⟩ := hirr.1
  replace hy0 : AuxNs434 ρ aux_sym_3129 := aux_iff_lem_855.1 hy0
  obtain ⟨o, ho⟩ : ∃ o, aux_sym_3129 o ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0.1 (funext h)
  have hy1 : AuxNs434 ρ ((aux_sym_3129 o)⁻¹ • aux_sym_3129) := aux_lem_26019 hρ hy0 (inv_ne_zero ho)
  have h_step_24626 : ((aux_sym_3129 o)⁻¹ • aux_sym_3129) o = 1 := by simp [ho]
  have h_step_51372 : ∃ y : Fin (r + 1) → E, AuxNs434 ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 :=
    ⟨_, hy1, by simp [h_step_24626]⟩
  have h_step_22564 : ∀ (a a' : MvPolynomial (Fin (r + 1)) k) (e : ℕ), a'.IsHomogeneous e →
      (∀ x : Fin (r + 1) → E, x o = 1 → aeval x a' = aeval x a) →
      (a ∈ mvpolyIdealAevalDef ρ E o ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y a' = 0) := by
    intro a a' e he hx
    rw [aeval_iff_of_mvpoly_lem, ← aeval_iff_of_mvpoly_lem_17 hirr he (isHomogeneous_X k o) h_step_51372, ← aux_iff_lem_451 hρ he o]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hx y h1]
  haveI : (mvpolyIdealAevalDef ρ E o).IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := aeval_iff_of_mvpoly_lem.1 h _ hy1 h_step_24626
      rw [map_one] at this
      exact one_ne_zero this
    · obtain ⟨a', ha', hxa⟩ := AuxNs3019.AuxNs3294.mvpoly_aeval_eq_lem_117 a o _ le_rfl
      obtain ⟨b', hb', hxb⟩ := AuxNs3019.AuxNs3294.mvpoly_aeval_eq_lem_117 b o _ le_rfl
      rw [h_step_22564 a a' _ ha' fun x h => hxa E x h, h_step_22564 b b' _ hb' fun x h => hxb E x h]
      have hab' := (h_step_22564 (a * b) (a' * b') _ (ha'.mul hb') fun x h => by
        rw [map_mul, map_mul, hxa E x h, hxb E x h]).1 hab
      rcases hirr.2 a' b' _ _ ha' hb' fun y hy => hab' y (aux_iff_lem_855.1 hy) with h | h
      · exact Or.inl fun y hy => h y (aux_iff_lem_855.2 hy)
      · exact Or.inr fun y hy => h y (aux_iff_lem_855.2 hy)
  let Q := MvPolynomial (Fin (r + 1)) k ⧸ mvpolyIdealAevalDef ρ E o
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] FractionRing Q :=
    (IsScalarTower.toAlgHom k Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ k _)
  have hf : ∀ p, aeval (fun l => f (X l)) p = f p := fun p => (DFunLike.congr_fun (aeval_unique f) p).symm
  have aux_sym_706 : ∀ p, f p = 0 ↔ p ∈ mvpolyIdealAevalDef ρ E o := by
    intro p
    simp only [f, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q (FractionRing Q))]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨FractionRing Q, inferInstance, inferInstance, o, fun l => f (X l), ?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_one f, ← map_sub, aux_sym_706]
    exact fun y _ h1 => by simp [h1]
  · intro i
    rw [hf, aux_sym_706]
    exact fun y hy _ => hy.2 i
  · rw [eq_top_iff]
    intro z _
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Q) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    have key : ∀ p, algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) ∈
        IntermediateField.adjoin k (Set.range fun l => f (X l)) := by
      intro p
      have : algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) = f p := rfl
      rw [this, ← hf p]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    exact div_mem (key p) (key q)
  · intro b hb a
    obtain ⟨a', ha', hxa⟩ := AuxNs3019.AuxNs3294.mvpoly_aeval_eq_lem_117 a b _ le_rfl
    have h_step_42629 : ∃ y : Fin (r + 1) → E, AuxNs434 ρ y ∧ aeval y (X b : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hb ((aux_sym_706 _).2 fun y hy _ => hcon y hy)
    have h1 : aeval (fun l => f (X l) / f (X b)) a = (f (X b))⁻¹ ^ a.totalDegree * f a' := by
      rw [← hxa (FractionRing Q) _ (div_self hb), ← hf a']
      have : (fun l => f (X l) / f (X b)) = (f (X b))⁻¹ • fun l => f (X l) := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aeval_eq_of_mvpoly_lem_114 ha']
    rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hb)), aux_sym_706, h_step_22564 a' a' _ ha' fun _ _ => rfl,
      ← aeval_iff_of_mvpoly_lem_17 hirr ha' (isHomogeneous_X k b) h_step_42629, ← aux_iff_lem_451 hρ ha' b]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hxa E y h1]

theorem aeval_iff_of_mvpoly_lem_18 (hρ : AuxNs3019.AuxNs3294.AuxNs70 ρ) (hirr : mvpolyAevalDef_12 ρ ∅ E)
    {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (h_step_52872 : ξ o = 1)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y b = 1 → aeval y a = 0))
    {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ} (hq : q.IsHomogeneous m) :
    aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y q = 0 := by
  have ho := hξ o (by rw [h_step_52872]; exact one_ne_zero)
  have h_step_26704 : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_step_52872, div_one]
  have aux_sym_8036 : ∃ y : Fin (r + 1) → E, AuxNs434 ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (ho 1).2 fun y hy h1 => by
      have := hcon y hy
      simp [h1] at this
    simp at h1
  have hq' := ho q
  rw [h_step_26704] at hq'
  rw [hq', aux_iff_lem_451 hρ hq o, aeval_iff_of_mvpoly_lem_17 hirr hq (isHomogeneous_X k o) aux_sym_8036]

end AuxNs5287

end AuxNs4536
