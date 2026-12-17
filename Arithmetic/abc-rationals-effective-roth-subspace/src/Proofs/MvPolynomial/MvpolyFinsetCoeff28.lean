import Proofs.WittVector.WittMvpolyMatrix62
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def auxDef_13888 (α : aux_sym_87 fun _ : Fin N => m + 1) : aux_sym_87 fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def finsuppDef_39 (α : aux_sym_87 fun _ : Fin N => m + 1) : aux_sym_87 fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (auxDef_3658 m j₁ j₂ w)

variable {m j₁ j₂}

private theorem aux_eq_lem_2210 (α : aux_sym_87 fun _ : Fin N => m + 1) (w : aux_sym_384 fun _ : Fin 2 => m + 1) :
    finsuppDef_39 m j₁ j₂ α w = α (auxDef_3658 m j₁ j₂ w) := rfl

private theorem aux_eq_lem_10606 (α β : aux_sym_87 fun _ : Fin N => m + 1) :
    finsuppDef_39 m j₁ j₂ (α + β) = finsuppDef_39 m j₁ j₂ α + finsuppDef_39 m j₁ j₂ β := by
  ext w
  simp only [aux_eq_lem_2210, Finsupp.coe_add, Pi.add_apply]

private theorem aux_eq_zero_lem_1761 : finsuppDef_39 m j₁ j₂ (0 : aux_sym_87 fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [aux_eq_lem_2210, Finsupp.coe_zero, Pi.zero_apply]

private theorem aux_eq_lem_11900 (α β : aux_sym_87 fun _ : Fin N => m + 1) :
    auxDef_13888 m j₁ j₂ (α + β) = auxDef_13888 m j₁ j₂ α + auxDef_13888 m j₁ j₂ β := by
  unfold auxDef_13888
  exact Finsupp.filter_add

private theorem aux_eq_zero_lem_799 : auxDef_13888 m j₁ j₂ (0 : aux_sym_87 fun _ : Fin N => m + 1) = 0 := by
  unfold auxDef_13888
  exact Finsupp.filter_zero _

private theorem aux_eq_lem_1980 (v : aux_sym_384 fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    auxDef_3658 m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [auxDef_3658, h]) rfl)

private theorem aux_eq_lem_8653 (v : aux_sym_384 fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    auxDef_3658 m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [auxDef_3658, h]) rfl)

private theorem aux_eq_lem_10296 (w : aux_sym_384 fun _ : Fin 2 => m + 1) :
    (auxDef_3658 m j₁ j₂ w).1.1 = j₁ ∨ (auxDef_3658 m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [auxDef_3658]
  · right; simp [auxDef_3658]

private theorem aux_injective_lem_193 (h12 : j₁ ≠ j₂) : Function.Injective (auxDef_3658 m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem finsupp_eq_lem_35 (h12 : j₁ ≠ j₂) (v : aux_sym_384 fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    finsuppDef_39 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [aux_eq_lem_2210]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [aux_eq_lem_1980 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have aux_sym_8036 : auxDef_3658 m j₁ j₂ w ≠ v := fun e =>
      hw (aux_injective_lem_193 h12 (e.trans (aux_eq_lem_1980 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm aux_sym_8036)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem finsupp_eq_lem_20 (h12 : j₁ ≠ j₂) (v : aux_sym_384 fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    finsuppDef_39 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [aux_eq_lem_2210]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [aux_eq_lem_8653 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have aux_sym_8036 : auxDef_3658 m j₁ j₂ w ≠ v := fun e =>
      hw (aux_injective_lem_193 h12 (e.trans (aux_eq_lem_8653 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm aux_sym_8036)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem finsupp_eq_zero_lem_2 (v : aux_sym_384 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    finsuppDef_39 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have aux_sym_8036 : auxDef_3658 m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact aux_eq_lem_10296 w)
  simp [aux_eq_lem_2210, Finsupp.single_apply, aux_sym_8036, Ne.symm aux_sym_8036]

private theorem finsupp_eq_zero_lem_6 (v : aux_sym_384 fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    auxDef_13888 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold auxDef_13888
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem finsupp_eq_lem_69 (v : aux_sym_384 fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    auxDef_13888 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold auxDef_13888
  exact Finsupp.filter_single_of_pos _ h

private theorem aux_eq_lem_15415 (h12 : j₁ ≠ j₂) {α β : aux_sym_87 fun _ : Fin N => m +
    1}
    (hi : finsuppDef_39 m j₁ j₂ α = finsuppDef_39 m j₁ j₂ β) (ho : auxDef_13888 m j₁ j₂ α = auxDef_13888 m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (auxDef_3658 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (auxDef_3658 m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [aux_eq_lem_1980 v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (auxDef_3658 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (auxDef_3658 m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [aux_eq_lem_8653 v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [auxDef_13888, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem aux_eq_lem_459 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem aux_eq_lem_12622 {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section mvpolyDef_181
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem aux_eq_lem_14419 (v : aux_sym_384 fun _ : Fin N => m + 1) :
    mvpolyAlgHomAevalDef_35 m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [mvpolyAlgHomAevalDef_35, aeval_X]

private theorem finsupp_lem_8 (h12 : j₁ ≠ j₂) (v : aux_sym_384 fun _ : Fin N => m + 1) (k : ℕ) :
    mvpolyAlgHomAevalDef_35 m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (finsuppDef_39 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (auxDef_13888 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, aux_eq_lem_14419]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, finsupp_eq_lem_35 h12 v h1, finsupp_eq_zero_lem_6 v (Or.inl h1),
      aux_eq_lem_459, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, finsupp_eq_lem_20 h12 v h2, finsupp_eq_zero_lem_6 v (Or.inr h2),
        aux_eq_lem_459, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, finsupp_eq_zero_lem_2 v (not_or.mpr ⟨h1, h2⟩), finsupp_eq_lem_69 v
        (not_or.mpr ⟨h1, h2⟩),
        aux_eq_lem_459, map_one, one_mul, X_pow_eq_monomial]

private theorem aux_lem_12983 (h12 : j₁ ≠ j₂) (α : aux_sym_87 fun _ : Fin N => m + 1) :
    mvpolyAlgHomAevalDef_35 m j₁ j₂ K (monomial α 1) =
      C (monomial (finsuppDef_39 m j₁ j₂ α) 1) * monomial (auxDef_13888 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [aux_eq_zero_lem_1761, aux_eq_zero_lem_799, aux_eq_lem_459, map_one, mul_one]
  | add α β hα hβ =>
    simp only [aux_eq_lem_10606, aux_eq_lem_11900, aux_eq_lem_12622, map_mul, hα, hβ]
    ring
  | single v k => exact finsupp_lem_8 h12 v k

private theorem aux_lem_26803 (h12 : j₁ ≠ j₂) (α : aux_sym_87 fun _ : Fin N => m + 1) (c : K) :
    mvpolyAlgHomAevalDef_35 m j₁ j₂ K (monomial α c) =
      C (monomial (finsuppDef_39 m j₁ j₂ α) c) * monomial (auxDef_13888 m j₁ j₂ α) 1 := by
  have e : (monomial α c : AuxStruct4 K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : mvpolyAlgHomAevalDef_35 m j₁ j₂ K (C c) = C (C c) := by
    simp only [mvpolyAlgHomAevalDef_35, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, aux_lem_12983 h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem coeff_sum_eq_lem_38 (h12 : j₁ ≠ j₂) (b : aux_sym_87 fun _ : Fin N => m + 1) (P : AuxStruct4 K fun _ :
    Fin N => m + 1) :
    coeffDef_38 m j₁ j₂ K b P = ∑ α ∈ P.support,
      if auxDef_13888 m j₁ j₂ α = b then monomial (finsuppDef_39 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coeffDef_38
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aux_lem_26803 h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end mvpolyDef_181

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem finsupp_eq_lem_63 (w : aux_sym_384 fun _ : Fin 2 => m + 1) (k : ℕ) :
    aux_sym_377 p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [aux_sym_377, aux_sym_3308, Finsupp.weight_single]

private theorem aux_eq_lem_5569 (h12 : j₁ ≠ j₂) (α : aux_sym_87 fun _ : Fin N => m + 1) :
    aux_sym_377 p (1 : Fin N → ℝ) α = aux_sym_377 p (1 : Fin 2 → ℝ) (finsuppDef_39 m j₁ j₂ α) +
      (auxDef_7581 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [aux_sym_377, auxDef_7581, aux_eq_zero_lem_1761]
  | add α β hα hβ =>
    simp only [aux_sym_377, auxDef_7581, aux_eq_lem_10606, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : aux_sym_377 p (1 : Fin 2 → ℝ) (finsuppDef_39 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [finsupp_eq_lem_35 h12 v h1]
        exact finsupp_eq_lem_63 _ k
      rw [hi]
      simp [aux_sym_377, auxDef_7581, auxDef_6999, aux_sym_3308, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : aux_sym_377 p (1 : Fin 2 → ℝ) (finsuppDef_39 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [finsupp_eq_lem_20 h12 v h2]
          exact finsupp_eq_lem_63 _ k
        rw [hi]
        simp [aux_sym_377, auxDef_7581, auxDef_6999, aux_sym_3308, Finsupp.weight_single, h2] <;> ring
      · rw [finsupp_eq_zero_lem_2 v (not_or.mpr ⟨h1, h2⟩)]
        simp [aux_sym_377, auxDef_7581, auxDef_6999, aux_sym_3308, Finsupp.weight_single, h1, h2] <;> ring

private theorem aux_eq_lem_4623 (α : aux_sym_87 fun _ : Fin N => m + 1) :
    auxDef_7581 m j₁ j₂ p (auxDef_13888 m j₁ j₂ α) = auxDef_7581 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [aux_eq_zero_lem_799]
  | add α β hα hβ =>
    simp only [auxDef_7581, aux_eq_lem_11900, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [finsupp_eq_zero_lem_6 v h]
      simp [auxDef_7581, auxDef_6999, Finsupp.weight_single, h]
    · rw [finsupp_eq_lem_69 v h]
end Weights

theorem aux_lem_29388 : primeDef_132 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [coeff_sum_eq_lem_38 h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold submoduleDef_85
      rw [monomial_mem_restrictSupport]
      left
      have aux_sym_8921 : aux_sym_377 p (1 : Fin N → ℝ) α = γ := by
        unfold submoduleDef_85 at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [aux_eq_lem_5569 h12 α, ← aux_eq_lem_4623, hb] at aux_sym_8921
      show aux_sym_377 p (1 : Fin 2 → ℝ) (finsuppDef_39 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, aux_sym_2099⟩ := P.support.exists_min_image (auxDef_7581 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨auxDef_13888 m j₁ j₂ α₀, fun v aux_sym_6589 => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold auxDef_13888 at aux_sym_6589
      rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
      exact not_or.mp aux_sym_6589.2
    · rw [aux_eq_lem_4623]
      exact aux_sym_2099 a ha
    · have e := congrArg (fun q : AuxStruct4 K fun _ : Fin 2 => m + 1 => q.coeff (finsuppDef_39 m j₁ j₂ α₀)) h0
      rw [coeff_sum_eq_lem_38 h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ aux_sym_8036
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact aux_sym_8036 (aux_eq_lem_15415 h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end aux_sym_4781.AuxNs4098
