import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace9
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.D.aux_sym_10825
open MvPolynomial Matrix aux_sym_4033 aux_sym_7646.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem aux_sym_8322 [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem aux_sym_10007 (v : GL (Fin q) A) (H : Fin q → aux_sym_123 N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (aux_sym_123 N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem aux_sym_192 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → aux_sym_123 N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((aux_sym_6682 N A _).2.2.2.2.2.1 B f).1]
theorem aux_decl_78 (f : A →+* B) (x : finsetDef_141 N d → A) : map f (aux_decl_791 x) = aux_decl_791 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem aux_decl_138 (x : finsetDef_141 N d → A) (β : Fin N →₀ ℕ) : (aux_decl_791 x).coeff β = if h : β ∈ finsetDef_141 N d then x ⟨β, h⟩ else 0 := by
  rw [aux_decl_791, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : finsetDef_141 N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem aux_sym_92 {β : Fin N →₀ ℕ} : β ∈ finsetDef_141 N d ↔ β.degree = d := by simp [finsetDef_141, Finsupp.degree_eq_sum]
theorem hom (x : finsetDef_141 N d → A) : (aux_decl_791 x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (aux_sym_92.1 α.2)
theorem aux_sym_4243 {F : aux_sym_123 N A} (h : F.IsHomogeneous d) : aux_decl_791 (fun α : finsetDef_141 N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [aux_decl_138]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt aux_sym_92.2 k)).symm]

def aux_sym_2267 (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsetDef_141 N d → A) (j : Fin q) : aux_sym_123 N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (aux_decl_791 fun α => z (.inr (j', α)))
attribute [local irreducible] finsetDef_141 aux_decl_791 subst in
theorem aux_sym_2198 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (aux_sym_10448 : auxDef_14201) (aux_sym_9404 : matrixIdealRingHomDef_3) (aux_sym_8738 : auxDef_6631) (N c d q : ℕ) (U : Fin q → aux_sym_123 N (MvPolynomial (Fin q × finsetDef_141 N d) ℚ)) (hU : ∀ j, U j = aux_decl_791 fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × finsetDef_141 N d) ℚ) (a : Fin q × finsetDef_141 N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsetDef_141 N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → aux_sym_123 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, aux_sym_347 U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ auxDef_3249 c O (aux_sym_347 U y)) ∧ ∀ γ, (∀ j, aux_sym_347 U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (aux_sym_347 U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → auxDef_3249 c O (aux_sym_347 U y) → auxDef_3249 c O (aux_sym_347 U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := aux_sym_8738 N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → aux_sym_123 N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × finsetDef_141 N d) ℚ), ∀ j, F j = aux_sym_2267 X j := ⟨_, fun _ => rfl⟩
  simp only [aux_sym_2267] at hF
  refine ⟨E.t, fun l => aux_sym_2921 U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, aux_sym_347 U y j = aux_decl_791 fun α => y (j, α) := fun y j => by
    rw [aux_sym_347, aux_sym_10091, hU, aux_decl_78]; exact congrArg aux_decl_791 (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, aux_sym_347 U (fun i : Fin q × finsetDef_141 N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (aux_sym_347 U y j') := fun y γ j => by
    rw [f]
    refine (aux_decl_78 (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : finsetDef_141 N d => (F j).coeff α.1).symm.trans ?_
    rw [aux_sym_4243 (by rw [hF]; exact .sum _ _ _ fun j' _ => ((aux_sym_6682 N _ _).2.2.1 _ d (hom _)).C_mul _), hF, aux_sym_192 aux_sym_6682]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, aux_decl_78]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg aux_decl_791 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (aux_sym_4243 (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (aux_sym_6682 N K _).1, f, f] at k
    simpa [aux_decl_138] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, aux_decl_138] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (aux_sym_2921 U) = aux_sym_2921 (aux_sym_347 U y) from ringHom_ext (fun r => by simp) fun i => by simp [aux_sym_2921, aux_sym_10091, coeff_map]) (E.φ l))))
    rw [f, aux_decl_138]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu aux_sym_6589 ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (aux_sym_10448 N c O _ _ G _ u ((aux_sym_10007 v _).trans ((aux_sym_9404 N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, aux_sym_10091, aux_sym_192 aux_sym_6682]
    exact Finset.sum_congr rfl fun j' _ => by rw [← aux_sym_6589, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem aux_decl_721 (tb : submoduleCoeffDef_2) (aux_sym_10448 : auxDef_14201) (aux_sym_9404 : matrixIdealRingHomDef_3) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : aux_sym_6570 s N K} (h : aux_sym_7646.AuxNs6688 c d O F) : aux_sym_7646.AuxNs6688 c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, aux_sym_6351 d (C a * F) β = C a * aux_sym_6351 d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (aux_sym_10448 N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (aux_sym_9404 N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show aux_decl_537 I (C a * F) = a • aux_decl_537 I F from Matrix.ext fun x y => by
      simp only [aux_decl_537, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem aux_sym_2417 (f : A →+* B) (x : finsetSumDef_19 s N d → A) : map f (sumDef_192 x) = sumDef_192 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def aux_sym_6147 (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ finsetSumDef_19 s N d → A) : aux_sym_6570 s N A :=
  C (z (.inl (.inr (0, 0)))) * aux_sym_6299 (Matrix.of fun i j => z (.inl (.inl (i, j)))) (sumDef_192 fun α => z (.inr α))
attribute [local irreducible] finsetSumDef_19 sumDef_192 aux_sym_6299
theorem aux_sym_5466 (ms : derivationMvpolyMatrixDef_5) (tb : submoduleCoeffDef_2) (aux_sym_10448 : auxDef_14201) (aux_sym_9404 : matrixIdealRingHomDef_3) (aux_sym_8265 : auxDef_4491) (s N c d : ℕ) :
    ∃ (a : finsetSumDef_19 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ finsetSumDef_19 s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : finsetSumDef_19 s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, sumDef_192 (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * aux_sym_6299 (Matrix.of fun i j => γ (.inl (i, j))) (sumDef_192 y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          aux_sym_7646.AuxNs6688 c d O (sumDef_192 y) → aux_sym_7646.AuxNs6688 c d O (sumDef_192 fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : aux_sym_6570 s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ finsetSumDef_19 s N d) ℚ), F = aux_sym_6147 X := ⟨_, rfl⟩
  rw [aux_sym_6147] at hF
  have mu : auxDef_4469 d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, sumDef_192 (fun i : finsetSumDef_19 s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * aux_sym_6299 (Matrix.of fun i j => γ (.inl (i, j))) (sumDef_192 y) := fun γ => by
    refine (aux_sym_2417 (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : finsetSumDef_19 s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, aux_sym_2417]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg sumDef_192 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu aux_sym_6589 h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← aux_sym_6589, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact aux_decl_721 tb aux_sym_10448 aux_sym_9404 O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (aux_sym_8265 s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end aux_sym_7646.D.aux_sym_10825
