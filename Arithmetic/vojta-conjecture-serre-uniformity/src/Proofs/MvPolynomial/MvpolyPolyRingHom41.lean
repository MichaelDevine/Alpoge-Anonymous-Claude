module
public import Proofs.Derivation.DerivationMvpolyMatrixDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

variable {K τ : Type} [Field K] [Fintype τ]

private def aux_decl_31 (τ : Type) (g : ℕ) : Set (MvPolynomial (Option τ) ℤ) :=
  {H | H ≠ 0 ∧ aux_sym_388 g H}

private def mvpolyDef_48 (g : ℕ) (H : MvPolynomial (Option τ) ℤ) : (Option τ → Fin (g + 1)) → ℤ :=
  fun m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))

private theorem coeff_le_of_mvpoly_lem_32 {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : aux_sym_388 g H)
    (d : Option τ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem coeff_eq_zero_lem_38 {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : aux_sym_388 g H)
    {d : Option τ →₀ ℕ} {i : Option τ} (hi : g < d i) : H.coeff d = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_le_of_lt hH.1 (lt_of_lt_of_le hi this)

private theorem aux_lem_31215 (g : ℕ) : Set.InjOn (mvpolyDef_48 (τ := τ) g) (aux_decl_31 τ g) := by
  intro H hH H' h_step_47210 h
  ext d
  by_cases hd : ∀ i, d i ≤ g
  · have hd' : d = Finsupp.equivFunOnFinite.symm fun i =>
        ((⟨d i, Nat.lt_succ_of_le (hd i)⟩ : Fin (g + 1)) : ℕ) := by
      ext i
      simp
    rw [hd']
    exact congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  · push_neg at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_eq_zero_lem_38 hH.2 hi, coeff_eq_zero_lem_38 h_step_47210.2 hi]

private theorem aux_le_lem_4057 (g : ℕ) : (aux_decl_31 τ g).Finite ∧
    (aux_decl_31 τ g).ncard ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) := by
  classical
  set box : Finset ((Option τ → Fin (g + 1)) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g) with aux_sym_903
  have hmaps : Set.MapsTo (mvpolyDef_48 g) (aux_decl_31 τ g) (box : Set _) := by
    intro H hH
    rw [Finset.mem_coe, aux_sym_903, Fintype.mem_piFinset]
    intro m
    have hc := coeff_le_of_mvpoly_lem_32 hH.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc' : ((mvpolyDef_48 g H m).natAbs : ℤ) ≤ 2 ^ g := by exact_mod_cast hc
    rw [Finset.mem_Icc]
    rw [← Int.abs_eq_natAbs] at hc'
    exact abs_le.mp hc'
  have hinj := aux_lem_31215 (τ := τ) g
  have hcard : box.card = (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) := by
    rw [aux_sym_903, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Int.card_Icc]
    congr 1
    have : (2 ^ g + 1 - -(2 ^ g : ℤ)) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_finite_image ((box.finite_toSet).subset hmaps.image_subset) hinj, ?_⟩
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (box.finite_toSet)

private def auxDef_1783 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem option_aeval_of_mvpoly_lem_9 (y : τ → K) (f : K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim f y) H = (auxDef_1783 y H).eval f := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [auxDef_1783]
  | add p q hp hq =>
    simp only [map_add, auxDef_1783, Polynomial.map_add, Polynomial.eval_add] at *
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, auxDef_1783, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some i => simp [optionEquivLeft_X_some]

private theorem ne_zero_of_mvpoly_option_lem_9 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : auxDef_1783 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) := by
    intro p q hpq
    have hp : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) p) = aeval y (MvPolynomial.map (algebraMap ℤ ℚ) q) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap]
      exact hpq
    exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (hy hp)
  have aux_sym_8036 : optionEquivLeft ℤ τ H ≠ 0 := by
    rwa [ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨k, hk⟩ := Polynomial.ext_iff.not.mp aux_sym_8036 |> not_forall.mp
  intro h0
  apply hk
  have h1 := congrArg (fun p => Polynomial.coeff p k) h0
  simp only [auxDef_1783, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  rw [Polynomial.coeff_zero]
  exact hinj (by simpa using h1)

private theorem poly_le_of_mvpoly_option_lem_5 (y : τ → K) {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : aux_sym_388 g H) :
    (auxDef_1783 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans <| by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hH.1

private theorem aux_le_lem_100 (g n : ℕ) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g ≤ 2 ^ (g + 2) ^ (n + 3) := by
  have h1 : 2 ^ (g + 1) + 1 ≤ 2 ^ (g + 2) := by
    have := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)]
    omega
  have hg : g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
  obtain ⟨A, hA⟩ : ∃ A, A = (g + 1) ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (g + 2) ^ (n + 1) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ (by omega)
  have hAB : A ≤ B := hA ▸ hB ▸ Nat.pow_le_pow_left (by omega) _
  have aux_sym_4200 : (g + 2) * A + g ≤ (g + 2) ^ (n + 3) := by
    have e : (g + 2) ^ (n + 3) = (g + 2) * (g + 2) * B := by
      rw [hB, show n + 3 = 2 + (n + 1) by omega, pow_add]; ring
    rw [e]
    have h2 : (g + 2) * (g + 2) * A ≤ (g + 2) * (g + 2) * B := Nat.mul_le_mul_left _ hAB
    have h3 : (g + 2) * (g + 2) * A = (g + 2) * A + (g + 1) * (g + 2) * A := by ring
    clear hA hB e
    have h4 : g ≤ (g + 1) * (g + 2) * A := le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hA1)
    omega
  rw [← hA]
  calc (2 ^ (g + 1) + 1) ^ A * g ≤ (2 ^ (g + 2)) ^ A * 2 ^ g := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) hg
    _ = 2 ^ ((g + 2) * A + g) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (g + 2) ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) aux_sym_4200

theorem aux_lem_32136 : AuxNs5494.auxDef_3752 := by
  intro K τ _ _ _ g y hy
  classical
  obtain ⟨hfin, hcard⟩ := aux_le_lem_4057 (τ := τ) g
  set S : Finset K := hfin.toFinset.biUnion fun H => (auxDef_1783 y H).roots.toFinset with hS
  have hsub : {f | aux_sym_9536 g y f} ⊆ (S : Set K) := by
    rintro f ⟨H, h_step_8519, h_step_53716, h_step_13707⟩
    rw [Finset.mem_coe, hS, Finset.mem_biUnion]
    refine ⟨H, hfin.mem_toFinset.mpr ⟨h_step_8519, h_step_53716⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (ne_zero_of_mvpoly_option_lem_9 hy h_step_8519), Polynomial.IsRoot, ← option_aeval_of_mvpoly_lem_9]
    exact h_step_13707
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc S.card ≤ ∑ H ∈ hfin.toFinset, (auxDef_1783 y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ hfin.toFinset, g := by
      apply Finset.sum_le_sum
      intro H hH
      have h_step_47210 := hfin.mem_toFinset.mp hH
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (poly_le_of_mvpoly_option_lem_5 y h_step_47210.2))
    _ = hfin.toFinset.card * g := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) * g := by
      apply Nat.mul_le_mul_right
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
    _ ≤ 2 ^ (g + 2) ^ (card τ + 3) := aux_le_lem_100 g (card τ)

end aux_sym_5167.AuxNs5494
