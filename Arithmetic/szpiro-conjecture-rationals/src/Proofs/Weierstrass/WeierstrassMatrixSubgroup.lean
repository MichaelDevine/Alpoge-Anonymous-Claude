module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def AuxNs2986 (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma AuxNs2986.add {F G : ℍ → ℂ} (hF : AuxNs2986 F) (hG : AuxNs2986 G) :
    AuxNs2986 (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma AuxNs2986.aux_sym_200 {F : ℍ → ℂ} (c : ℂ) (hF : AuxNs2986 F) :
    AuxNs2986 (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma AuxNs2986.aux_sym_39 {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, AuxNs2986 (F i)) : AuxNs2986 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma AuxNs2986.aux_sym_132 {F : ℍ → ℂ} (hF : AuxNs2986 F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma AuxNs2986.aux_sym_213 {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : AuxNs2986 F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma AuxNs2986.ext {F G : ℍ → ℂ} (hF : AuxNs2986 F) (hG : AuxNs2986 G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.aux_sym_132 τ).unique (by simpa [h] using hG.aux_sym_132 τ)

private lemma AuxNs2986.coeff_sum_lem {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, AuxNs2986 (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine AuxNs2986.aux_sym_213 (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (AuxNs2986.aux_sym_39 s fun i hi ↦ (hF i hi).aux_sym_200 (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).aux_sym_132 τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma aux_lem_11115 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : AuxNs2986 f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma aux_sym_8798 {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : AuxNs4803 f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (zmodComplexSumDef_8 a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((aux_lem_11115 f).aux_sym_132 τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold zmodComplexSumDef_8
  congr 1
  funext n
  split_ifs <;> simp

private lemma aux_eq_lem_8443 (c k : ℕ) : aux_sym_9510 c ^ k = aux_sym_9510 (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [aux_sym_9510]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [aux_sym_9510, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma matrix_lem_57 (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma complex_eq_of_matrix_lem_95 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma matrix_eq_lem_169 (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma matrix_eq_lem_329 (c : ℕ) :
    (aux_sym_9510 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma aux_mem_lem_1505 (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (aux_sym_9510 (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (aux_sym_9510 (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := matrix_eq_lem_169
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrix_lem_57, hγ,
      matrix_eq_lem_329, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma aux_mem_lem_1785 (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (aux_sym_9510 (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := matrix_eq_lem_169 (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrix_lem_57, hγ,
      matrix_eq_lem_329, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma matrix_eq_of_complex_lem_24 (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma matrix_eq_of_complex_lem_15 (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma subgroup_lem_3 (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma complex_lem_326 {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    AuxNs2986 ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (aux_sym_9510 (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := aux_mem_lem_1505 h m k i hh
    refine (matrix_eq_of_complex_lem_15 _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, complex_eq_of_matrix_lem_95 f _ _ γ hγ hconj]
  · have hc := subgroup_lem_3 (h ^ 3 * m) ((i : ℚ) / h) (aux_sym_9510 (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma complex_lem_101 {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma matrix_zmod_eq_lem_19 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : AuxNs4803 f a) (x : ZMod h) :
    zmodComplexSumDef_8 a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (aux_sym_8798 hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, matrix_eq_of_complex_lem_15]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (aux_lem_11115 f).aux_sym_132 ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, complex_lem_101, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma aux_eq_lem_4153 {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma of_zmod_lem_44 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : AuxNs4803 f a) (x : ZMod h) (k : ℕ) :
    AuxNs2986 (zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have aux_sym_8602 : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [aux_eq_lem_4153 m aux_sym_8602, aux_eq_lem_8443, matrix_zmod_eq_lem_19 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine AuxNs2986.aux_sym_200 _ (AuxNs2986.aux_sym_39 _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, matrix_eq_of_complex_lem_24, ← SlashAction.slash_mul]
  exact AuxNs2986.aux_sym_200 _ (complex_lem_326 aux_sym_8602 hm f k j.val)

private lemma eq_of_zmod_lem_325 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : AuxNs4803 f a) (x : ZMod h) :
    zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ h) = zmodComplexSumDef_8 a h x := by
  obtain ⟨m, rfl⟩ := hh
  have aux_sym_8602 : h ≠ 0 := NeZero.ne h
  rw [aux_eq_lem_4153 m aux_sym_8602, aux_eq_lem_8443, matrix_zmod_eq_lem_19 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, matrix_eq_of_complex_lem_24, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := aux_mem_lem_1785 h m j.val aux_sym_8602
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, complex_eq_of_matrix_lem_95 f _ _ γ hγ hconj]

private lemma eq_zero_of_weierstrass_prime_lem (h_step_52168 : primeDef_56) (hsq : primeDef_33)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : weierstrassPrimeDef_23 W a)
    (hL : primeDef_160 a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, h_step_50981⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = aux_sym_1277 W p * a n := fun n ↦ by
      rw [h_step_50981 p n hp]; simp [aux_sym_3242, hΔ]
    by_cases he : aux_sym_1277 W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (aux_sym_1277 W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = aux_sym_1277 W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [h_step_50981 p n hp]; simp [aux_sym_3242, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (h_step_52168 a M p (aux_sym_1277 W p) hp hL hrel)

private lemma eq_of_weierstrass_prime_lem_6 (h_step_52168 : primeDef_56) (hdvd : primeDef_177)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : weierstrassPrimeDef_23 W a)
    (hL : primeDef_160 a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = aux_sym_1277 W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, aux_sym_4153, h_step_50981⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have h_step_5770 : l ∣ M := hdvd M l f a (aux_sym_1277 W l) hl hf (by rw [aux_sym_4153]; exact one_ne_zero)
      fun n ↦ by rw [h_step_50981 l n hl]; simp [aux_sym_3242, hΔ]
    rw [h_step_50981 l n hl]; simp [aux_sym_3242, hΔ, h_step_5770]
  · have h_step_5770 : ¬ l ∣ M := h_step_52168 a M l (aux_sym_1277 W l) hl hL
      fun n ↦ by rw [h_step_50981 l n hl]; simp [aux_sym_3242, hΔ]
    rw [h_step_50981 l n hl]; simp [aux_sym_3242, hΔ, h_step_5770]

private lemma eq_of_prime_complex_lem {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (aux_sym_989 : b 0 = 0) (aux_sym_6653 : d 0 = 0) (aux_sym_6233 : ∀ n, b (p * n) = 0) (aux_sym_4142 : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [aux_sym_989, aux_sym_6653]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [aux_sym_6233, aux_sym_4142]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have aux_sym_2101 : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl aux_sym_2101 m, hd l hl aux_sym_2101 m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def zmodComplexSumDef_5 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ k.val)

private lemma zmod_sum_eq_lem_9 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, zmodComplexSumDef_5 a M h x y = zmodComplexSumDef_8 a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [zmodComplexSumDef_5, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma of_zmod_lem_155 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : AuxNs4803 f a) (x : ZMod h) (j : ℕ) :
    zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ j) =
      zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, eq_of_zmod_lem_325 hM hh hf]

private lemma zmod_lem_75 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : AuxNs4803 f a) (x y : ZMod h) :
    zmodComplexSumDef_5 a M h x y ∣[(2 : ℤ)] aux_sym_9510 (M / h) =
      ZMod.stdAddChar y • zmodComplexSumDef_5 a M h x y := by
  have aux_sym_1515 (k : ZMod h) : (zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ k.val)) ∣[(2 : ℤ)]
      aux_sym_9510 (M / h) = zmodComplexSumDef_8 a h x ∣[(2 : ℤ)] (aux_sym_9510 (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, of_zmod_lem_155 hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [zmodComplexSumDef_5, SlashAction.sum_slash, ModularForm.SL_smul_slash, aux_sym_1515, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma aux_sym_6528 {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma aux_sym_9161 {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma eq_zero_of_zmod_prime_lem {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    zmodComplexSumDef_8 a (p ^ α) x = 0 := by
  funext τ
  simp only [zmodComplexSumDef_8, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ aux_sym_6528 hp hpn)
    simp [ha m]
  · rfl

private lemma zmod_complex_eq_lem_17 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : AuxNs4803 f a) : ∑ x : ZMod h, zmodComplexSumDef_8 a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ aux_sym_8798 hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (aux_lem_11115 f).aux_sym_132 τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma eq_of_complex_lem_420 {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem aux_lem_13599 : auxDef_13827 := by
  intro h_step_2537 h_step_22629 h_step_52168 hsq hdvd h_step_53992 h_step_50900 W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have h_step_44009 : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have h_step_41104 : p ∣ M := dvd_trans hpq h_step_44009
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := eq_zero_of_weierstrass_prime_lem h_step_52168 hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := of_zmod_lem_44 hM hh hf
  have h_step_12408 (x : ZMod (p ^ α)) : AuxNs2986 (zmodComplexSumDef_8 a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : AuxNs2986 (zmodComplexSumDef_5 a M (p ^ α) x y) :=
    AuxNs2986.aux_sym_39 _ fun k _ ↦ (hR x k.val).aux_sym_200 _
  obtain ⟨hsupp, -⟩ := h_step_2537 a M (p ^ α) hM hh ⟨f, hf⟩
  have h_step_50788 (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (zmodComplexSumDef_5 a M (p ^ α) x y)).coeff n = 0 := by
    rw [zmodComplexSumDef_5, AuxNs2986.coeff_sum_lem _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (zmodComplexSumDef_5 a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := AuxNs2986.coeff_sum_lem Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      zmodComplexSumDef_5 a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [aux_sym_1911, zmodComplexSumDef_5, mul_assoc]
  have h_step_73 (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ h_step_50788 _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff n =
      (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (eq_of_prime_complex_lem (M := M) hp (fun l ↦ aux_sym_1277 W l)
      (b := fun n ↦ (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff 1 * a n)
      (h_step_73 t 0 (aux_sym_9161 hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ h_step_73 t _ (aux_sym_9161 hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl aux_sym_2101 n ↦ h_step_22629 a M (p ^ α) l (aux_sym_1277 W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (eq_of_weierstrass_prime_lem_6 h_step_52168 hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [eq_of_weierstrass_prime_lem_6 h_step_52168 hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (aux_sym_1911 a M (p ^ α) t)).coeff 1
  have h_step_2030 (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      zmodComplexSumDef_5 a M (p ^ α) x y = c (y * x) • zmodComplexSumDef_8 a (p ^ α) x := by
    refine AuxNs2986.ext (hS _ _) ((h_step_12408 _).aux_sym_200 _) fun n ↦ ?_
    rw [AuxNs2986.aux_sym_213 ((h_step_12408 _).aux_sym_200 (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (aux_sym_8798 hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ h_step_50788 _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [h_step_50788 _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have h_step_1233 (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      zmodComplexSumDef_8 a (p ^ α) x ∣[(2 : ℤ)] aux_sym_9510 (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • zmodComplexSumDef_8 a (p ^ α) x := by
    have h1 := zmod_lem_75 hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [h_step_2030 x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : zmodComplexSumDef_8 a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := AuxNs2986.aux_sym_213 (h_step_12408 1) (fun τ ↦ aux_sym_8798 hf 1 τ) 1
    rw [AuxNs2986.aux_sym_213 (h_step_12408 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := zmod_sum_eq_lem_9 a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using h_step_2030 1 y : zmodComplexSumDef_5 a M (p ^ α) 1 y =
      c y • zmodComplexSumDef_8 a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • zmodComplexSumDef_8 a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, aux_sym_9449⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using h_step_1233 1 t0 aux_sym_9449⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ aux_sym_6528 hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      zmodComplexSumDef_8 a (p ^ α) x ∣[(2 : ℤ)] (aux_sym_9510 (M / p ^ α) ^ (p ^ α / p)) =
        zmodComplexSumDef_8 a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [eq_of_complex_lem_420 (h_step_1233 u t0 aux_sym_9449), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [eq_zero_of_zmod_prime_lem hp hap hx]
  have aux_sym_5406 : aux_sym_9510 (M / p ^ α) ^ (p ^ α / p) = aux_sym_9510 (M / p) := by
    rw [aux_eq_lem_8443]
    congr 1
    obtain ⟨m, hm⟩ := h_step_44009
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] aux_sym_9510 (M / p) = f := by
    rw [← zmod_complex_eq_lem_17 (h := p ^ α) hf, ← aux_sym_5406, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← h_step_50900 (M / p) p hp, Nat.mul_div_cancel' h_step_41104]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp h_step_41104 (h_step_53992 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM h_step_41104) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end AuxNs3019
