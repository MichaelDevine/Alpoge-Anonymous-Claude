import Proofs.General.AuxLemmas639

noncomputable section

open Polynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5216.DerivationKaehlerNs

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem kaehler_aeval_mem_of_poly_lem_2 (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) (x : K) (f : A[X]) :
    KaehlerDifferential.D k K (aeval x f) - aeval x (derivative f) • KaehlerDifferential.D k K x ∈ N := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    convert N.add_mem hf hg using 1
    simp only [map_add, add_smul]
    abel
  | monomial n c =>
    have key : KaehlerDifferential.D k K (aeval x (monomial n c)) -
        aeval x (derivative (monomial n c)) • KaehlerDifferential.D k K x =
          x ^ n • KaehlerDifferential.D k K (algebraMap A K c) := by
      rw [derivative_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [map_mul, map_natCast]
      module
    rw [key]
    exact N.smul_mem _ (hA _ c.2)

theorem kaehler_mem_of_submodule_lem {S : Set K} (N : Submodule K Ω[K⁄k])
    (hS : ∀ s ∈ S, KaehlerDifferential.D k K s ∈ N) :
    ∀ a ∈ Algebra.adjoin k S, KaehlerDifferential.D k K a ∈ N := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz]
    exact N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hx)

theorem kaehler_mem_of_submodule_subalgebra_lem [CharZero k] (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) {x : K} (hx : IsAlgebraic A x) :
    KaehlerDifferential.D k K x ∈ N := by
  have : CharZero K := (algebraMap k K).charZero_iff (algebraMap k K).injective |>.mp inferInstance
  have : CharZero A := (algebraMap A K).charZero_iff Subtype.val_injective |>.mpr inferInstance
  classical
  have hex : ∃ n, ∃ f : A[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf, hfx⟩ := hx
    exact ⟨_, f, hf, hfx, rfl⟩
  obtain ⟨f, aux_sym_706, hfx, aux_sym_875⟩ := Nat.find_spec hex
  have aux_sym_8921 : f.natDegree ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h
    rw [aeval_C] at hfx
    exact aux_sym_706 (by rw [(FaithfulSMul.algebraMap_eq_zero_iff A K).mp hfx, C_0])
  have hd : aeval x (derivative f) ≠ 0 := by
    intro h
    have h1 := Nat.find_min' hex ⟨derivative f, derivative_ne_zero.mpr aux_sym_8921, h, rfl⟩
    have h2 := natDegree_derivative_lt aux_sym_8921
    omega
  have hmem := kaehler_aeval_mem_of_poly_lem_2 A N hA x f
  rw [hfx, map_zero, zero_sub, neg_mem_iff] at hmem
  exact (N.smul_mem_iff hd).mp hmem

theorem aux_lem_24588 [CharZero k] :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ τ : ι → K,
      LinearIndependent K (fun i => KaehlerDifferential.D k K (τ i)) → AlgebraicIndependent k τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard τ aux_sym_8385
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact algebraicIndependent_empty_type
  classical
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i]
  refine ⟨ih _ (hcard ▸ Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp))
    {j // j ≠ i} rfl _ (aux_sym_8385.comp _ Subtype.val_injective), fun halg => ?_⟩
  refine (linearIndependent_iff_notMem_span.mp aux_sym_8385 i) (kaehler_mem_of_submodule_subalgebra_lem _ _ ?_ halg)
  refine kaehler_mem_of_submodule_lem _ ?_
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.subset_span ⟨j, by simpa using hj, rfl⟩

theorem aux_lem_12993 [CharZero k] {p : ℕ} (τ : Fin p → K)
    (h : wedgeD_2 k p τ ≠ 0) : AlgebraicIndependent k τ := by
  refine aux_lem_24588 _ (Fin p) rfl τ ?_
  by_contra aux_sym_8385
  exact h (AlternatingMap.map_linearDependent (exteriorPower.ιMulti K p) _ aux_sym_8385)

def derivationMatrixLinearMapDef_3 {p : ℕ} (D : Fin p → Derivation k K K) : ⋀[K]^p (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin p → K) [⋀^Fin p]→ₗ[K] K).compLinearMap
      (LinearMap.pi fun a => (D a).liftKaehlerDifferential))

theorem matrix_det_eq_of_derivation_lem_12 {p : ℕ} (D : Fin p → Derivation k K K) (z : Fin p → K) :
    derivationMatrixLinearMapDef_3 D (wedgeD_2 k p z) = (Matrix.of fun a i => D a (z i)).det := by
  rw [derivationMatrixLinearMapDef_3, wedgeD_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply, ← Matrix.det_transpose]
  congr 1
  ext i a
  simp [Derivation.liftKaehlerDifferential_comp_D]

def linearMapDef_3 {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K) : PluriFormInternal k K p m →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => derivationMatrixLinearMapDef_3 D)

theorem prod_eq_of_derivation_lem_11 {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K)
    (w : Fin m → ⋀[K]^p (Ω[K⁄k])) :
    linearMapDef_3 m D (PiTensorProduct.tprod K w) = ∏ e, derivationMatrixLinearMapDef_3 D (w e) := by
  simp [linearMapDef_3]

end DerivationKaehlerNs

theorem aux_lem_31142 : auxDef_196 := by
  intro k K _ _ _ _ p
  refine ⟨fun τ h => DerivationKaehlerNs.aux_lem_12993 τ h,
    fun m D => ⟨DerivationKaehlerNs.linearMapDef_3 m D, fun z => ?_⟩⟩
  simp [DerivationKaehlerNs.prod_eq_of_derivation_lem_11, DerivationKaehlerNs.matrix_det_eq_of_derivation_lem_12]

end aux_sym_5167.AuxNs5216
