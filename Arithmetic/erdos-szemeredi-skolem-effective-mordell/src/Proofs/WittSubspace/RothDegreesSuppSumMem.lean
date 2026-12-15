module
public import Proofs.PolynomialRings.RothMvpolyPolyPrime
public import Proofs.WittSubspace.WittSubspaceStructureNs2StructurePolyWeightedHomog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} {K : Type} [CommRing K]

theorem supp_sum_mem_lem_24 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem witt_subspace_le_lem_460 {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : CombinatoricsGraphNs4 dep} (ha : deg_ne_lem p ν a = 0) : deg_ne_lem p ω a ≤ deg_ne_lem p ω' a := by
  rw [supp_sum_mem_lem_24] at ha
  rw [supp_sum_mem_lem_24, supp_sum_mem_lem_24]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (witt_subspace_le_lem_354 (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v core_arithmetic_eq_lem_15176) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (witt_subspace_le_lem_354 (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (witt_subspace_le_lem_354 (p := p) v).le) hav.le

theorem witt_subspace_le_lem_878 (c : ℝ) (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p (fun l => c * ω l) a = c * deg_ne_lem p ω a := by
  rw [supp_sum_mem_lem_24, supp_sum_mem_lem_24, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem witt_subspace_mem_lem_206 {ω : ι → ℝ} {v : ConvexMeasureNs106 dep} {γ : ℝ} (h : ω v.1.1 * val_iff_lem_160 p v ≤ γ) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, deg_ne_lem, Finsupp.weight_single, one_smul]
    exact h

theorem witt_subspace_mem_lem_430 {ω : ι → ℝ} {v : ConvexMeasureNs106 dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * val_iff_lem_160 p v) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, deg_ne_lem, Finsupp.weight_single, one_smul]
    exact h

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540}
    (hg : ∀ v, g v ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (ω v.1.1 * val_iff_lem_160 p v)) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : aeval g Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' γ := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (a : CombinatoricsGraphNs4 dep) (s : Finset (ConvexMeasureNs106 dep)),
      ∏ v ∈ s, g v ^ a v ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' 0)) 0
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (supp_iff_lem_50.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (supp_iff_lem_50.1 (mvpoly_poly_tot_deg_le_lem_206 a a.support) b hb).trans
    ((supp_sum_mem_lem_24 ω a).symm.trans_le (supp_iff_lem_50.1 hQ a ha))

theorem witt_subspace_mem_lem_70 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540}
    (hg : ∀ v, g v ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K ω' (ω v.1.1 * val_iff_lem_160 p v)) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ) : aeval g Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K ω' γ := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (a : CombinatoricsGraphNs4 dep) (s : Finset (ConvexMeasureNs106 dep)),
      ∏ v ∈ s, g v ^ a v ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using abs_mem_lem_22 (Submodule.zero_mem (IsSubmoduleAbsLePred4 p h_step_hyp_6540 K ω' 0)) 0
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_158 (abs_mem_lem_22 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (supp_iff_lem_72.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (supp_iff_lem_72.1 hQ a ha).trans
    ((supp_sum_mem_lem_24 ω a).trans_le (supp_iff_lem_72.1 (mvpoly_poly_tot_deg_le_lem_206 a a.support) b hb))

theorem witt_subspace_eq_lem_680 {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : CombinatoricsGraphNs4 fun _ : Option (Fin 3) => n) :
    deg_ne_lem p ω a = ω none * ((absDef_436 p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((absDef_436 p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((absDef_436 p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((absDef_436 p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [sum_eq_lem_1924, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def wittSubspaceDef_186 (d R : ℕ) : PolynomialRingsStruct234 R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def wittSubspaceDef_900 (R : ℕ) : PolynomialRingsStruct234 R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem witt_subspace_eq_lem_390 {R : ℕ} {l : PolynomialRingsStruct234 R} (h : (wittSubspaceDef_900 R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [wittSubspaceDef_900, if_neg hc] at h
  norm_num at h

theorem weighted_homog_prop_of_mvpoly_poly_lem_58 {R c e : ℕ} (w : PolynomialRingsStruct234 R → ℕ)
    (hxy : ∀ i, w (mvpolyPolyDef_292 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (mvpolyPolyDef_292 R) F) e := by
  classical
  have hinj : Function.Injective (mvpolyPolyDef_292 R) := fun i j h => by
    simp only [mvpolyPolyDef_292, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (mvpolyPolyDef_292 R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem weighted_homog_prop_of_mvpoly_poly_lem_54 {R c e : ℕ} (w : PolynomialRingsStruct234 R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (mvpolyPolyDef_292 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (mvpolyPolyAbsDef_42 F R (Sum.inl 0)) e := by
  have h0 : mvpolyPolyAbsDef_42 F R (Sum.inl 0) = X (Sum.inl 2) - rename (mvpolyPolyDef_292 R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (PolynomialRingsStruct234 R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (weighted_homog_prop_of_mvpoly_poly_lem_58 w hxy hF)

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_56 {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct234 R => n}
    (ha : a ∈ ((mvpolyPolyDef_1302 p n R F (Sum.inl 0)).coeff j).support) :
    deg_ne_lem p (fun l => (wittSubspaceDef_186 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      deg_ne_lem p (fun l => (wittSubspaceDef_900 R l : ℝ)) a = 0 := by
  have hx : ∀ i, wittSubspaceDef_186 d R (mvpolyPolyDef_292 R i) = 1 := by
    intro i
    fin_cases i <;> simp [wittSubspaceDef_186, mvpolyPolyDef_292]
  have hx0 : ∀ i, wittSubspaceDef_900 R (mvpolyPolyDef_292 R i) = 0 := by
    intro i
    fin_cases i <;> simp [wittSubspaceDef_900, mvpolyPolyDef_292]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := witt_subspace_eq_lem_3418 p (PolynomialRingsStruct234 R) (wittSubspaceDef_186 d R) n d j (mvpolyPolyAbsDef_42 F R (Sum.inl 0))
    (weighted_homog_prop_of_mvpoly_poly_lem_54 (wittSubspaceDef_186 d R) (by simp [wittSubspaceDef_186]) hx hF) hj
  have h2 := witt_subspace_eq_lem_3418 p (PolynomialRingsStruct234 R) (wittSubspaceDef_900 R) n 0 j (mvpolyPolyAbsDef_42 F R (Sum.inl 0))
    (weighted_homog_prop_of_mvpoly_poly_lem_54 (wittSubspaceDef_900 R) (by simp [wittSubspaceDef_900]) hx0 hF0) hj
  refine ⟨supp_iff_lem_32.1 h1 a ha, ?_⟩
  have := supp_iff_lem_32.1 h2 a ha
  simpa using this

end Relation

theorem witt_subspace_eq_lem_2390 : IsMvpolyPolyPrimeLePred38 := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF val_fld_4140 hM h_step_hyp_2630 h_step_hyp_46440 h_step_hyp_49116 hQ
  obtain ⟨h_eq_hyp_3718, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, ideal_iff_lem_88⟩ := Submodule.mem_inf.1 h_eq_hyp_3718
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ : polynomialRingsDef_650 d none = d ∧ polynomialRingsDef_650 d (some 0) = 1 ∧ polynomialRingsDef_650 d (some 1) = 1 ∧
      polynomialRingsDef_650 d (some 2) = d := by simp [polynomialRingsDef_650]
  obtain ⟨hm0, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ : polynomialRingsDef_300 none = 1 ∧ polynomialRingsDef_300 (some 0) = 0 ∧ polynomialRingsDef_300 (some 1) = 0 ∧
      polynomialRingsDef_300 (some 2) = 1 := by simp [polynomialRingsDef_300]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : polynomialRingsDef_978 none = 1 ∧ polynomialRingsDef_978 (some 0) = 0 ∧ polynomialRingsDef_978 (some 1) = 0 ∧
      polynomialRingsDef_978 (some 2) = 0 := by simp [polynomialRingsDef_978]
  have hr0 : (wittSubspaceDef_186 d R (Sum.inl 0) : ℝ) = 1 := by simp [wittSubspaceDef_186]
  have hr1 : (wittSubspaceDef_186 d R (Sum.inl 1) : ℝ) = 1 := by simp [wittSubspaceDef_186]
  have norm_le_lem_480 : (wittSubspaceDef_186 d R (Sum.inl 2) : ℝ) = d := by simp [wittSubspaceDef_186]
  have h_prod_mem_hyp_4 : ∀ l, (0 : ℝ) ≤ wittSubspaceDef_900 R l := fun l => Nat.cast_nonneg _
  have hx0 : mvpolyPolyPrimeDef_30 R 0 = Sum.inl 0 := rfl
  have hx1 : mvpolyPolyPrimeDef_30 R 1 = Sum.inl 1 := rfl
  have hx2 : mvpolyPolyPrimeDef_30 R 2 = Sum.inl 2 := rfl
  have h_step_hyp_18768 : ∀ a ∈ Q.support, ∃ MatrixLinearNs1736 MatrixLinearNs2180 T1 MatrixLinearNs352 : ℝ, 0 ≤ MatrixLinearNs1736 ∧ 0 ≤ MatrixLinearNs2180 ∧ 0 ≤ T1 ∧ 0 ≤ MatrixLinearNs352 ∧
      E = d * MatrixLinearNs1736 + MatrixLinearNs2180 + T1 + d * MatrixLinearNs352 ∧ (t : ℝ) ≤ MatrixLinearNs1736 + MatrixLinearNs352 ∧ MatrixLinearNs1736 < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, deg_ne_lem p ω a = ω none * MatrixLinearNs1736 + ω (some 0) * MatrixLinearNs2180 + ω (some 1) * T1 + ω (some 2) * MatrixLinearNs352 := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => witt_subspace_eq_lem_680 (p := p) ω a
    have h1 := supp_iff_lem_32.1 hE a ha
    have h2 := supp_iff_lem_72.1 ideal_iff_lem_88 a ha
    have h3 := supp_iff_lem_40.1 hg a ha
    rw [hT, hw0, hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358] at h1
    rw [hT, hm0, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct234 R => n),
      a ∈ ((mvpolyPolyDef_1302 p n R F (Sum.inl 0)).coeff j).support →
      deg_ne_lem p (fun l => (wittSubspaceDef_186 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        deg_ne_lem p (fun l => (wittSubspaceDef_900 R l : ℝ)) a = 0 :=
    fun j hj a ha => witt_subspace_eq_zero_of_mvpoly_poly_lem_56 hF hj ha
  rw [mvpolyPolyDef_790]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine witt_subspace_mem_of_mvpoly_poly_lem_32 (ω := polynomialRingsDef_650 d) ?_ (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine supp_iff_lem_50.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := witt_subspace_le_lem_460 (ω := 1) (ω' := fun l => (wittSubspaceDef_186 d R l : ℝ)) h_prod_mem_hyp_4
        (fun l hl => by
          rcases witt_subspace_eq_lem_390 hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [norm_le_lem_480]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = polynomialRingsDef_650 d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine witt_subspace_mem_lem_206 (mul_le_mul_of_nonneg_right ?_ (witt_subspace_le_lem_354 _).le)
      show (1 : ℝ) ≤ polynomialRingsDef_650 d (some i)
      have a2 : (1 : ℝ) ≤ polynomialRingsDef_650 d (some 2) := by rw [h_le_hyp_7358]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact core_arithmetic_exists_lem_718.ge | exact a2
  ·
    refine witt_subspace_mem_of_mvpoly_poly_lem_32 (ω := fun l => (1 + s) * lam * polynomialRingsDef_650 d l - lam * ((1 + s) * d - M) * polynomialRingsDef_300 l +
      lam * ((1 + s) * d - M) * polynomialRingsDef_978 l) ?_ (supp_iff_lem_50.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine supp_iff_lem_50.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := witt_subspace_le_lem_460 (ω := τ) (ω' := fun l => (1 + s) * lam * (wittSubspaceDef_186 d R l : ℝ)) h_prod_mem_hyp_4
          (fun l hl => by
            rcases witt_subspace_eq_lem_390 hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact h_step_hyp_2630
            · rw [hr1, mul_one]; exact h_step_hyp_46440
            · rw [norm_le_lem_480]; nlinarith) h2
        rw [witt_subspace_le_lem_878, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * polynomialRingsDef_650 d none - lam * ((1 + s) * d - M) * polynomialRingsDef_300 none +
            lam * ((1 + s) * d - M) * polynomialRingsDef_978 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine witt_subspace_mem_lem_206 (mul_le_mul_of_nonneg_right ?_ (witt_subspace_le_lem_354 _).le)
        show τ (mvpolyPolyPrimeDef_30 R i) ≤ (1 + s) * lam * polynomialRingsDef_650 d (some i) - lam * ((1 + s) * d - M) * polynomialRingsDef_300 (some i) +
            lam * ((1 + s) * d - M) * polynomialRingsDef_978 (some i)
        have matrix_linear_eq_lem_4104 : τ (mvpolyPolyPrimeDef_30 R 0) ≤ (1 + s) * lam * polynomialRingsDef_650 d (some 0) - lam * ((1 + s) * d - M) * polynomialRingsDef_300 (some 0) +
            lam * ((1 + s) * d - M) * polynomialRingsDef_978 (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have mvpoly_poly_eq_lem_1986 : τ (mvpolyPolyPrimeDef_30 R 1) ≤ (1 + s) * lam * polynomialRingsDef_650 d (some 1) - lam * ((1 + s) * d - M) * polynomialRingsDef_300 (some 1) +
            lam * ((1 + s) * d - M) * polynomialRingsDef_978 (some 1) := by rw [hx1, core_arithmetic_exists_lem_718, matrix_linear_eq_zero_lem_508, hg2]; linarith
        have polynomial_rings_eq_lem_4406 : τ (mvpolyPolyPrimeDef_30 R 2) ≤ (1 + s) * lam * polynomialRingsDef_650 d (some 2) - lam * ((1 + s) * d - M) * polynomialRingsDef_300 (some 2) +
            lam * ((1 + s) * d - M) * polynomialRingsDef_978 (some 2) := by rw [hx2, h_le_hyp_7358, prop_fld_212, hg3]; linarith
        fin_cases i <;> first | exact matrix_linear_eq_lem_4104 | exact mvpoly_poly_eq_lem_1986 | exact polynomial_rings_eq_lem_4406
    · obtain ⟨MatrixLinearNs1736, MatrixLinearNs2180, T1, MatrixLinearNs352, h_eq_hyp_5220, val_fld_2864, val_fld_5822, val_fld_6406, h_zmod_eq_hyp_14, ht, h1, hT⟩ := h_step_hyp_18768 a ha
      rw [hT]
      simp only [hw0, hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358, hm0, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg val_fld_4140 (by linarith)
      have norm_le_lem_26 : 0 ≤ MatrixLinearNs352 - ((t : ℝ) - 1) := by linarith
      subst h_zmod_eq_hyp_14
      nlinarith [mul_nonneg hc norm_le_lem_26]
  ·
    refine witt_subspace_mem_lem_70 (ω := fun l => polynomialRingsDef_300 l - polynomialRingsDef_978 l) ?_ (supp_iff_lem_72.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine supp_iff_lem_72.2 fun a _ => ?_
        show (polynomialRingsDef_300 none - polynomialRingsDef_978 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact witt_subspace_le_lem_98 (fun l => by unfold matrixLinearDef_618; split_ifs <;> norm_num) a
      · refine witt_subspace_mem_lem_430 (mul_le_mul_of_nonneg_right ?_ (witt_subspace_le_lem_354 _).le)
        show polynomialRingsDef_300 (some i) - polynomialRingsDef_978 (some i) ≤ matrixLinearDef_618 R (mvpolyPolyPrimeDef_30 R i)
        have c0 : polynomialRingsDef_300 (some 0) - polynomialRingsDef_978 (some 0) ≤ matrixLinearDef_618 R (mvpolyPolyPrimeDef_30 R 0) := by rw [hx0, hm1, hg1]; simp [matrixLinearDef_618]
        have c1 : polynomialRingsDef_300 (some 1) - polynomialRingsDef_978 (some 1) ≤ matrixLinearDef_618 R (mvpolyPolyPrimeDef_30 R 1) := by rw [hx1, matrix_linear_eq_zero_lem_508, hg2]; simp [matrixLinearDef_618]
        have c2 : polynomialRingsDef_300 (some 2) - polynomialRingsDef_978 (some 2) ≤ matrixLinearDef_618 R (mvpolyPolyPrimeDef_30 R 2) := by rw [hx2, prop_fld_212, hg3]; simp [matrixLinearDef_618]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨MatrixLinearNs1736, MatrixLinearNs2180, T1, MatrixLinearNs352, h_eq_hyp_5220, val_fld_2864, val_fld_5822, val_fld_6406, h_zmod_eq_hyp_14, ht, h1, hT⟩ := h_step_hyp_18768 a ha
      rw [hT]
      simp only [hm0, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212, hg0, hg1, hg2, hg3]
      linarith

end Arithmetic2.Roth
