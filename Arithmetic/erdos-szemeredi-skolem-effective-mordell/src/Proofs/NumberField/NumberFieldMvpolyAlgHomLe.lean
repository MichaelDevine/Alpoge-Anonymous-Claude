module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

private theorem coeff_le_of_mvpoly_lem_32 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_mem_of_mvpoly_lem_16 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast coeff_le_of_mvpoly_lem_32 hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem aux_lem_33159 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem mvpoly_lem_199 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_mem_of_mvpoly_lem_16 hH _
  · intro H hH H' h_step_47210 h_step_18563
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => aux_lem_33159 hH h i) fun h => aux_lem_33159 h_step_47210 h i)
      have h := congrFun h_step_18563 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem aeval_eq_lem_55 {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F] [Algebra k F]
    (P : V.AuxStruct13 F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, AuxNs1037 P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    AuxNs1037 P.pt (MvPolynomial.aeval τ H) ∧
      P.aux_sym_42 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.aux_sym_42 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ alg_hom_lem_211 _ _, ?_⟩
    rw [h, P.aux_lem_450]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.aux_lem_4782 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(aux_sym_5398 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.aux_lem_10141 hp.1 (hτ j), hp.2]
    exact ⟨(aux_sym_5398 P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def auxDef_6671 {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem aux_ne_lem_53 {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    auxDef_6671 U ≠ ⊤ := by
  intro h
  have : x ∈ (auxDef_6671 U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem aux_lem_12518 (hU : AuxNs965) {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}
    (𝒜 : V.AuxStruct20 q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.AuxNs84) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, AuxNs5534 P.pt f) ∧ (∀ a, P.pt ∉ (D a).aux_decl_382) ∧
          ∀ e ∈ E, ¬ aux_sym_6190 e (P.aux_sym_42 ∘ 𝒜.τ) := by
  obtain ⟨h_step_25878, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, aux_sym_388 e H}
  have h_step_39743 : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => mvpoly_lem_199 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have aux_sym_8036 : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have h_step_14641 : Ψ.Finite := Φ.finite_toSet.union (h_step_39743.image _)
  have h_step_20187 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact aux_sym_8036 H hH h
  obtain ⟨Z₀, h_step_50784, h_step_12218⟩ := h_step_25878 Ψ h_step_14641 h_step_20187
  choose aux_sym_4529 h_step_44884 h_step_7534 using fun a => hsupp (D a)
  let h_step_15626 : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => auxDef_6671 (𝒜.U i).1
    | .inr (.inr a) => aux_sym_4529 a
  have aux_sym_3246 : ∀ j, h_step_15626 j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact h_step_50784
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact aux_ne_lem_53 hx
    · exact h_step_44884 a
  obtain ⟨Z, aux_sym_5944, h_step_43784⟩ := hunion _ h_step_15626 aux_sym_3246
  refine ⟨Z, aux_sym_5944, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (h_step_15626 j : Set V.X) := fun j h => hP (h_step_43784 j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have h_step_14927 : ∀ f ∈ Ψ, AuxNs5534 P.pt f := h_step_12218 P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => h_step_14927 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (h_step_7534 a h), ?_⟩
  rintro e he ⟨H, h_step_8519, h_step_53716, aux_sym_6647⟩
  have hτ : ∀ l, AuxNs1037 P.pt (𝒜.τ l) := fun l =>
    ((𝒜.aux_sym_9165 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have aux_sym_1515 := (aeval_eq_lem_55 P 𝒜.τ hτ H).2
  have hunit := h_step_14927 _ (Or.inr ⟨H, ⟨h_step_8519, e, he, h_step_53716⟩, rfl⟩)
  exact (P.aux_sym_6882.2 hunit) (aux_sym_1515.trans aux_sym_6647)

end aux_sym_5167.AuxNs416.AuxNs973
