import Proofs.NumberField.NumberFieldMvpolyFinrank78
import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def aux_decl_280 (Ω : Matrix ν ν ℂ) (A : Option ν → auxDef_5114 ν) : ℂ :=
  (of fun i j => matrixComplexOptionDef_12 Ω (A i) j).det

def AuxNs56 (n : ℕ) (a a' : auxDef_5114 ν) : Prop := ∃ l, a - a' = aux_decl_185 n l

noncomputable def matrixComplexDef_99 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive AuxNs57 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : AuxNs57 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      AuxNs57 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : AuxNs57 Ω (matrixComplexDef_99 i Ω)

structure AuxNs4456 (ν : Type) where
  map : auxDef_5114 ν ≃ auxDef_5114 ν
  phase : auxDef_5114 ν → ℂ
  fld_2461 : ∀ n a a', AuxNs56 n (map a) (map a') ↔ AuxNs56 n a a'
  map_zero : AuxNs56 2 (map 0) 0
  aux_sym_9126 : ∀ a, ‖phase a‖ = 1
  aux_sym_757 : ∀ M l, Even M → phase (aux_decl_185 M l) ^ (4 * M) = 1

def AuxNs4456.aux_sym_9908 (γ : AuxNs4456 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, matrixComplexDef_110 Ω a = c * γ.phase a * matrixComplexDef_110 Ω' (γ.map a)) ∧ ∀ A, aux_decl_280 Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * aux_decl_280 Ω' fun i => γ.map (A i)) ^ 4

def AuxNs4456.AuxNs90 (γ : AuxNs4456 ν) : Prop :=
  (∀ Ω, AuxNs628 Ω → ∃ Ω', AuxNs628 Ω' ∧ γ.aux_sym_9908 Ω Ω') ∧ ∀ Ω', AuxNs628 Ω' →
    ∃ Ω, AuxNs628 Ω ∧ γ.aux_sym_9908 Ω Ω'

def AuxNs734 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def aux_decl_145 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure AuxNs5445 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  aux_sym_5808 : ∀ Ω ∈ F, AuxNs628 Ω
  reduce : ∀ Ω, AuxNs628 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen AuxNs57 Ω Ω'
  fld_801 : ∀ Ω ∈ F, AuxNs734 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, AuxNs628 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : auxDef_246 ν N, 1 / 2 ≤ ‖matrixComplexDef_110 Ω (auxDef_9866 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → auxDef_246 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖aux_decl_280 Ω fun i =>
      a + auxDef_9866 (I i)‖) ∧
      ∃ q, AuxNs56 4 q 0 ∧ ∀ a, AuxNs56 2 a q → ‖matrixComplexDef_110 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  complex_fld_17 : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : auxDef_246 ν N, HasDerivAt (fun t : ℂ => matrixComplexDef_110 (Ω + t • Z) (auxDef_9866 b))
      (c * matrixComplexDef_110 Ω (auxDef_9866 b)) 0) → Z = 0

end

def matrixComplexDef_175 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), AuxNs628 Ω → ∀ a,
  matrixComplexOptionDef_12 Ω a none = matrixComplexDef_110 Ω a ∧
  ∀ m j, matrixComplexOptionDef_12 Ω (a + aux_sym_1429 m) j = complexExpDef_7 (auxDef_850 a (aux_sym_1429 m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * matrixComplexOptionDef_12 Ω a j

def matrixComplexDef_11 : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), AuxNs628 Ω → Relation.ReflTransGen AuxNs57 Ω Ω' →
  ∃ γ : AuxNs4456 (Fin g), γ.AuxNs90 ∧ γ.aux_sym_9908 Ω Ω'

def matrixComplexDef_169 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), AuxNs628 Ω → ∀ q, ∃ a, AuxNs56 2 a q ∧
  matrixComplexDef_110 Ω a ≠ 0

def AuxNs353 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), AuxNs5445 (N g) (R g) F

def auxDef_6611 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → AuxNs734 (1 / R) Ω →
  ∀ a j, ‖matrixComplexOptionDef_12 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def auxDef_10608 : Prop := ∀ (g M : ℕ) (b : auxDef_246 (Fin g) M) (j : Option (Fin g)),
  AuxNs2315.AuxNs5558 {ξ | AuxNs628 (aux_decl_145 M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * matrixComplexOptionDef_12 (aux_decl_145 M ξ) (auxDef_9866 b) j

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem eq_of_complex_lem_1064 (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    aux_decl_145 M (ξ + t • v) = aux_decl_145 M ξ + t • aux_decl_145 M v := by
  ext i j
  simp only [aux_decl_145, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem of_complex_lem_542 (ξ : Sym2 (Fin g) → ℂ) : (aux_decl_145 M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [aux_decl_145, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def complexDef_26 (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := aux_decl_145 M
  map_add' ξ v := by simpa using eq_of_complex_lem_1064 ξ v 1
  map_smul' t v := by
    have h0 : aux_decl_145 M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [aux_decl_145]
    simpa [h0] using eq_of_complex_lem_1064 (M := M) 0 v t

private theorem complex_iff_lem_31 :
    AuxNs628 (aux_decl_145 M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (aux_decl_145 M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨of_complex_lem_542 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((of_complex_lem_542 ξ).map _)

private theorem complex_sum_eq_lem_32 (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (aux_decl_145 M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (aux_decl_145 M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (aux_decl_145 M fun j => ξ j + t).map Complex.im = (aux_decl_145 M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [aux_decl_145, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem aux_eq_zero_lem_1204 (hM : M ≠ 0) (h : aux_decl_145 M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [aux_decl_145, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [aux_decl_145, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem eq_of_matrix_complex_lem_190 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, aux_decl_145 M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [aux_decl_145, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem complex_lem_76 : IsOpen {ξ : Sym2 (Fin g) → ℂ | AuxNs628 (aux_decl_145 M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (aux_decl_145 M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => aux_decl_145 M z.1 :=
      (complexDef_26 g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (aux_decl_145 M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (complex_iff_lem_31.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine complex_iff_lem_31.2 fun x hx => ?_
  have aux_sym_6612 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left aux_sym_6612).1 ((mul_pos_iff_of_pos_left aux_sym_6612).1 h3)

theorem complex_lem_195 :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | AuxNs628 (aux_decl_145 M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => complex_iff_lem_31.2 fun x hx => ?_
  have e : (aux_decl_145 M (a • ξ + b • η)).map Complex.im =
      a • (aux_decl_145 M ξ).map Complex.im + b • (aux_decl_145 M η).map Complex.im := by
    have e1 : aux_decl_145 M (a • ξ + b • η) = (a : ℂ) • aux_decl_145 M ξ + (b : ℂ) • aux_decl_145 M η := by
      have := (complexDef_26 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (complex_iff_lem_31.1 hξ x hx) (complex_iff_lem_31.1 hη x hx) ha hb hab

theorem complex_compact_mem_of_matrix_lem (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | aux_decl_145 M ξ ∈ K} := by
  exact ((complexDef_26 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => aux_eq_zero_lem_1204 hM h)).isCompact_preimage hK

theorem of_complex_lem_55 (h : AuxNs628 (aux_decl_145 M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    AuxNs628 (aux_decl_145 M fun j => ξ j + t) := by
  refine complex_iff_lem_31.2 fun x hx => ?_
  rw [complex_sum_eq_lem_32]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (complex_iff_lem_31.1 h x hx) (by positivity)

theorem AuxNs734.aux_sym_178 {ε : ℝ} (hε : 0 < ε) (h : AuxNs734 ε (aux_decl_145 M ξ)) :
    AuxNs628 (aux_decl_145 M ξ) := by
  refine complex_iff_lem_31.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem AuxNs734.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : AuxNs734 (2 / R) (aux_decl_145 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : AuxNs734 (1 / R) (aux_decl_145 M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [complex_sum_eq_lem_32, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

abbrev optionDef_55 (g N M : ℕ) : Type :=
  auxDef_246 (Fin g) M ⊕ auxDef_246 (Fin g) M ⊕ (Option (Fin g) → auxDef_246 (Fin g) N) × auxDef_246
    (Fin g) M

variable {g : ℕ}

noncomputable def AuxNs4456.auxDef_10582 (γ : AuxNs4456 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : auxDef_5114 (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * matrixComplexOptionDef_12 Ω (γ.map a) j

noncomputable def aux_sym_104 (N M : ℕ) (a : auxDef_5114 (Fin g)) (χ : auxDef_246 (Fin g) 2 →
    auxDef_246 (Fin g) M)
    (ρ : auxDef_5114 (Fin g) → Option (Fin g) → ℂ) : optionDef_55 g N M → ℂ
  | .inl b => ρ (auxDef_9866 b) none ^ auxDef_8194 g
  | .inr (.inl b) =>
    (∏ c, ρ (auxDef_9866 (χ c)) none) ^ 4 * ρ
      (auxDef_9866 b) none ^ ((g + 2) * aux_sym_2368 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * ρ
      (a + auxDef_9866 (I i)) j).det) ^ aux_sym_2368 g * ρ (auxDef_9866 b) none

def AuxNs1392 {M : ℕ} (χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M) : Prop :=
  ∀ q : auxDef_5114 (Fin g), AuxNs56 4 q 0 → ∃ c, AuxNs56 2 (auxDef_9866 (χ c)) q

end AuxNs4304

end
