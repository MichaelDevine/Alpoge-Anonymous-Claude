module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : aux_sym_388 g Q) : aux_sym_388 g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_lem_27466 h hb, hz⟩

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (1 : K) := by
  classical
  have aux_sym_8036 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right aux_sym_8036.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair aux_sym_8036, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def aux_sym_3627 (𝒜 : V.AuxStruct20 q s) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  intermediate_field_fld_3 := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.aux_sym_9916.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def aux_sym_3062 (𝒜 : V.AuxStruct20 q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem eq_of_derivation_lem_157 (𝒜 : V.AuxStruct20 q s) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (aux_sym_3627 𝒜 aux_sym_1508).x ∘ aux_sym_3062 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem of_derivation_lem_131 {𝒜 : V.AuxStruct20 q s} {g g' : ℕ} (h : 𝒜.AuxNs32 g) (hg : g + 1 ≤ g')
    (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : auxDef_4018 g' (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => aux_sym_413 g'⟩
  · change s + 1 ≤ g'
    omega
  · change aux_sym_9536 g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact aux_lem_12297 _ (by omega)
    · exact aux_lem_3156 (by omega) (ht 0 j)

theorem of_derivation_lem_126 (𝒜 : V.AuxStruct20 q s) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) : aux_sym_8946.auxDef_5423 (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) := by
  intro i j
  exact aux_sym_2511 i j

end aux_sym_5167.AuxNs416.AuxNs5360
