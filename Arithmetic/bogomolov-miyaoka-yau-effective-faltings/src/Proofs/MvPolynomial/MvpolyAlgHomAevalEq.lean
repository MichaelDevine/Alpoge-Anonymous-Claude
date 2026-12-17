module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs638
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3590

variable (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem aeval_of_mvpoly_lem_99 {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem mvpoly_aeval_exists_lem_3 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : AuxNs2546 S.E ξ y) {P Q :
    S.G.AuxStruct13 Ω}
    {p q : S.G.AuxStruct13 S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.AuxNs346 fun l => aeval ξ (a
        l))
    (hQ : Q.AuxNs346 fun l => aeval ξ (b l)) (hp : p.AuxNs346 fun l => aeval y (a l)) (hq : q.AuxNs346 fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).AuxNs346 (fun l => aeval ξ (c l)) ∧ (p - q).AuxNs346 fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have aux_sym_398 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [aeval_of_mvpoly_lem_99]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [aux_sym_398]; exact hj
  have h_step_12211 : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← aux_sym_398]; exact h_step_12211)
    simp only [← aux_sym_398] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← aux_sym_398] at h
    exact h

theorem mvpoly_aeval_exists_lem_6 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : AuxNs2546 S.E ξ y) {P :
    S.G.AuxStruct13 Ω}
    {p : S.G.AuxStruct13 S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.AuxNs346 fun l => aeval ξ (a l))
    (hp : p.AuxNs346 fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).AuxNs346 (fun l => aeval ξ (c l)) ∧ (n • p).AuxNs346 fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := mvpoly_aeval_exists_lem_3 S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := mvpoly_aeval_exists_lem_3 S hs hz hc hz' hc'
    obtain ⟨e, he, aux_sym_7719⟩ := mvpoly_aeval_exists_lem_3 S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at aux_sym_7719

theorem alg_hom_eq_lem_78 {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.AuxStruct13
    Ω).AuxNs346 x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 S.E)
  have h0 : (0 : S.G.AuxStruct13 Ω).AuxNs346 fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, h_step_54074⟩ := hx.aux_lem_11091 h0
  have h_step_49727 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun h_step_54074 o
  have h_step_34659 : e o ≠ 0 := fun h => hu (by rw [← h_step_49727, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun h_step_54074 l
  rw [map_div₀, hl, h_step_49727]
  field_simp

theorem aux_eq_zero_lem_2082 {η : S.G.AuxStruct13 Ω} (h : (0 : S.G.AuxStruct13 Ω).AuxNs3351 S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, h_step_49168⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous η
  obtain ⟨-, c, -, h_step_28244⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 Ω)
  have hc0 : c o ≠ 0 := AuxStruct13.AuxNs3351.aux_sym_356 h h_step_28244 h_step_49168 (by rw [hx.2.1]; exact one_ne_zero)
  have h_step_53041 : (0 : S.G.AuxStruct13 Ω).AuxNs346 ((c o)⁻¹ • c) := h_step_28244.smul (inv_ne_zero hc0)
  have h_step_34080 : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := alg_hom_eq_lem_78 S h_step_53041 h_step_34080
  have aux_sym_2720 := (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_53041 h_step_49168 h_step_34080 hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := aux_sym_2720 (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at h_step_49168
  exact h_step_49168.ext h_step_53041

theorem aux_mem_lem_1525 : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 (0 : S.G.AuxStruct13 Ω) := by
  have h := S.eq_of_alg_hom_lem_17 (Algebra.ofId S.E Ω) (0 : S.G.AuxStruct13 S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem aux_lem_7691 [CharZero Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.AuxNs346 ξ) (hIn : S.ω.auxDef_5983 o ξ) {n : ℕ} (hn : n ≠ 0) (h_step_38524 : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
  have aux_sym_1515 : ∀ a, S.ω.aux_sym_42 a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.aux_sym_198 S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.aux_sym_198 S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [h_step_38524, map_zero] at h2
    rw [← S.G.aux_lem_11449 S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.aux_sym_198 S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) aux_sym_1515 l

end AuxNs3019.AuxNs3294.AuxNs638
