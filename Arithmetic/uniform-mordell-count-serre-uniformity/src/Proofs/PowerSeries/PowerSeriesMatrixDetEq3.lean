module
public import Proofs.NumberField.NumberFieldMatrixDet50
public import Proofs.Polynomial.PolyPowerSeriesRingHomLe
public import Proofs.Matrix.MatrixDetZmodNeZero3
public import Proofs.NumberField.NumberFieldFinrankLog40

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace AuxNs1783

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem eq_of_zmod_complex_lem_4 (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    aux_sym_9481 ρ (g * h) φ = aux_sym_9481 ρ g (aux_sym_9481 ρ h φ) := by
  funext x
  simp only [aux_sym_9481, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem eq_of_zmod_complex_lem_11 (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ 1 φ = φ := by
  funext x
  simp only [aux_sym_9481, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem sum_eq_of_zmod_complex_lem {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, aux_sym_9481 ρ g (φ i) := by
  funext x
  simp only [aux_sym_9481, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem eq_of_zmod_complex_lem_10 (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    aux_sym_9481 ρ g (fun y => φ y * c) = fun x => aux_sym_9481 ρ g φ x * c := by
  funext x
  simp only [aux_sym_9481, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def aux_sym_71 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * matrixZmodComplexDef_15 ρ R (aux_sym_9481 ρ h φ) x
  map_add' φ ψ := by
    simp only [matrixZmodComplexDef_15, aux_sym_9481, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [matrixZmodComplexDef_15, aux_sym_9481, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def zmodComplexFinsetDef (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  aux_sym_71 ρ l R h fun w => if z = w then 1 else 0

theorem sum_eq_of_complex_lem_19 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_71 ρ l R h φ = ∑ z, zmodComplexFinsetDef ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (aux_sym_71 ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem mem_of_subring_zmod_lem (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    zmodComplexFinsetDef ρ l R h z ∈ A := by
  simp only [zmodComplexFinsetDef, aux_sym_71, LinearMap.coe_mk, AddHom.coe_mk, matrixZmodComplexDef_15, aux_sym_9481,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def aux_sym_9116 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem aux_eq_lem_12045 (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem eq_of_matrix_zmod_lem_26 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    aux_sym_9116 (aux_sym_9116 J h) h⁻¹ = J := by
  simp only [aux_sym_9116, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [aux_eq_lem_12045, Matrix.one_mul, Matrix.mul_one]

theorem mem_of_matrix_zmod_lem_3 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ matrixZmodFinsetDef_7 J) :
    h⁻¹ * g * h ∈ matrixZmodFinsetDef_7 (aux_sym_9116 J h) := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have aux_sym_5336 : (h⁻¹ * g * h).1 * aux_sym_9116 J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [aux_eq_lem_12045, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have aux_sym_5555 : aux_sym_9116 J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [aux_eq_lem_12045, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [aux_sym_5336, aux_sym_5555, hg])
  · exact Or.inr (by rw [aux_sym_5336, aux_sym_5555, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem mem_of_matrix_zmod_lem_11 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) : -g ∈ matrixZmodFinsetDef_7 J := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem of_matrix_zmod_lem_9 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : matrixZmodFinsetDef_5 J R) (h : SL(2, ZMod p)) :
    matrixZmodFinsetDef_5 (aux_sym_9116 J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact mem_of_matrix_zmod_lem_3 h (hR.1 hg)
  · have hc := mem_of_matrix_zmod_lem_3 h⁻¹ hg'
    rw [eq_of_matrix_zmod_lem_26, inv_inv] at hc
    rcases hR.2.1 _ hc with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, by group⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨_, h1, ?_⟩)
      simp only [mul_neg, neg_mul, neg_inj]
      group
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨g₂, hg₂, e⟩ := Finset.mem_image.1 hneg
    have : g₂ = -g := by
      have e' := congrArg (fun x => h * x * h⁻¹) e
      simp only [mul_neg, neg_mul] at e'
      simpa [mul_assoc] using e'
    exact hR.2.2 g hg (this ▸ hg₂)

theorem of_matrix_zmod_lem_11 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) (h : SL(2, ZMod p)) :
    AuxNs6298 (aux_sym_9116 J h) := by
  have ht : (aux_sym_9116 J h).trace = J.trace := by
    rw [aux_sym_9116, Matrix.trace_mul_cycle, aux_eq_lem_12045, Matrix.one_mul]
  have hd : (aux_sym_9116 J h).det = J.det := by
    rw [aux_sym_9116, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ aux_sym_5952.1, fun a => hd ▸ aux_sym_5952.2 a⟩

theorem aux_ne_lem_10 (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have h_step_44196 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at h_step_44196
  simp only [Matrix.one_apply_eq] at h_step_44196
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h_step_44196
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem exists_of_matrix_zmod_lem_3 (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, matrixZmodFinsetDef_5 J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(matrixZmodFinsetDef_7 J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have aux_sym_8036 : e g ≠ e (-g) := fun h => aux_ne_lem_10 hp g (e.injective h)
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨mem_of_matrix_zmod_lem_11 hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem eq_of_matrix_zmod_lem_34 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : matrixZmodFinsetDef_5 J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : aux_sym_9481 ρ (-1) φ = φ) :
    matrixZmodComplexDef_8 ρ J φ = matrixZmodComplexDef_15 ρ R φ + matrixZmodComplexDef_15 ρ R φ := by
  classical
  have hN : matrixZmodFinsetDef_7 J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact mem_of_matrix_zmod_lem_11 (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [matrixZmodComplexDef_8, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, eq_of_zmod_complex_lem_4, hφ]

theorem eq_of_zmod_complex_lem_7 (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    matrixZmodComplexDef_15 ρ R (aux_sym_9481 ρ h φ) = aux_sym_9481 ρ h (matrixZmodComplexDef_15 ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [matrixZmodComplexDef_15, matrixZmodComplexDef_15, sum_eq_of_zmod_complex_lem, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← eq_of_zmod_complex_lem_4, ← eq_of_zmod_complex_lem_4]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (aux_sym_6589 : IsNonarchimedean v)

theorem zmod_complex_mem_lem_4 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ AuxNs1766.aux_decl_438 aux_sym_6589 := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have aux_sym_5406 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using aux_sym_5406)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem mem_of_zmod_complex_lem (hW : matrixZmodComplexDef_7 ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (h_step_40064 : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ AuxNs1766.aux_decl_438 aux_sym_6589 := by
  have hc : aux_sym_540 p ≤ AuxNs1766.aux_decl_438 aux_sym_6589 :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (zmod_complex_mem_lem_4 aux_sym_6589 hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := h_step_40064 _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def subringComplexDef_8 (A : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hP _) (hQ _)
  one_mem' i := by
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' {P Q} hP hQ i := by
    rw [map_add]
    exact A.add_mem (hP i) (hQ i)
  zero_mem' i := by
    rw [map_zero]
    exact A.zero_mem
  neg_mem' {P} hP i := by
    rw [map_neg]
    exact A.neg_mem (hP i)

theorem coeff_sum_mem_of_power_series_lem (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ subringComplexDef_8 A := by
    refine (subringComplexDef_8 A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (subringComplexDef_8 A).pow_mem hmem n i

theorem coeff_eq_zero_of_power_series_complex_lem (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem sum_eq_of_complex_lem_49 {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem eq_of_complex_lem_722 (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem eq_of_complex_lem_82 (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem eq_of_zmod_complex_lem (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_71 ρ l R 1 (aux_sym_9481 ρ h φ) = aux_sym_71 ρ l R h φ := by
  simp only [aux_sym_71, LinearMap.coe_mk, AddHom.coe_mk, eq_of_zmod_complex_lem_11]

omit [Fact p.Prime] in
theorem subgroup_mem_lem : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem sum_eq_of_complex_lem_22 {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh subgroup_mem_lem, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh subgroup_mem_lem]

end AuxNs1783

open AuxNs1783 in
theorem aux_lem_28909 : AuxNs1783 := by
  intro h_step_9608 h_step_14757 h_step_35080 h_step_3114 h_step_13420 h_step_32530 p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW aux_sym_5952 hj hw hwp hsum
  have h_step_44895 : 20 ≤ p := by
    have h := AuxNs3019.AuxNs6203.aux_le_lem_5736 hp
    have h_step_41701 : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast h_step_41701
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have h_step_43522 := h_step_9608 p n s (2 * m) κ ρ h_step_44895 hT hS hW
  have hfix : ∀ τ', aux_sym_9481 ρ (-1) (aux_sym_4133 κ s τ') = aux_sym_4133 κ s τ' := by
    intro τ'
    funext x
    have h := h_step_43522.1 (-1 : SL(2, ℤ)) τ' x
    rw [eq_of_complex_lem_82 _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have aux_sym_5060 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [aux_sym_5060] at h
    exact h.symm
  obtain ⟨R, hR⟩ := exists_of_matrix_zmod_lem_3 hp2 J
  have h_step_6520 : ∀ x, matrixZmodComplexDef_15 ρ R (aux_sym_4133 κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (eq_of_matrix_zmod_lem_34 ρ hR _ (hfix τ)) x
    have h2 : matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x = 0 := by
      have e : aux_sym_4133 (p := p) κ s τ = fun y => aux_sym_5297 κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [matrixZmodComplexDef_8, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, matrixZmodComplexDef_8, Finset.sum_apply]
      simp only [eq_of_zmod_complex_lem_10, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, aux_sym_6589, h_step_18507, hζ, h_step_9721, h_step_40064, S, h_step_15706, h_step_50300⟩ := h_step_13420 F φ j w p (p ^ 7) hwp hw
  have h_step_32397 := mem_of_zmod_complex_lem ρ aux_sym_6589 hW hζ h_step_40064
  have h_step_47016 := fun h : SL(2, ZMod p) =>
    h_step_3114 p n s (2 * m) κ ρ (aux_sym_9116 J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (of_matrix_zmod_lem_11 aux_sym_5952 h).1 (det_ne_zero_of_matrix_zmod_lem_3 (of_matrix_zmod_lem_11 aux_sym_5952 h)).1
      (det_ne_zero_of_matrix_zmod_lem_3 (of_matrix_zmod_lem_11 aux_sym_5952 h)).2
      (of_matrix_zmod_lem_9 hR h) aux_sym_6589 hζ h_step_40064
  choose h_step_54936 h_step_35218 using fun h x => (h_step_47016 h).1 x
  have h_step_49805 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, aux_sym_2961, h_step_50655⟩ := h_step_32530 L v (Fin 3 → ZMod p) (Finset.univ.image h_step_54936) aux_sym_6589
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (h_step_35218 h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (h_step_47016 h).2
      exact ⟨x, by rwa [show h_step_54936 h x = a from Subtype.ext ((h_step_35218 h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image h_step_54936).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans h_step_49805) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) h_step_15706, h_step_50300⟩
  choose f hf1 hf2 h_step_39363 h_step_56128 using h_step_14757 p n s (2 * m) κ ρ h_step_44895 hT hS hW
  set h_step_748 : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with h_step_25284
  have h_step_22731 : ∀ x, h_step_748 x ∈ AuxNs1766.aux_decl_438 aux_sym_6589 := fun x => ⟨l x, rfl, aux_sym_2961 x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, zmodComplexFinsetDef ρ h_step_748 R h z • f z
  have h_step_23430 : ∀ h τ', V h τ' = aux_sym_71 ρ h_step_748 R h (aux_sym_4133 κ s τ') := by
    intro h τ'
    rw [sum_eq_of_complex_lem_19]
    simp [V, hf1]
  have h_step_14951 : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, zmodComplexFinsetDef ρ h_step_748 R 1 z * (fun τ'' => aux_sym_4133 κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, sum_eq_of_complex_lem_49]
    funext τ'
    rw [h_step_23430]
    simp only [h_step_43522.1 γ τ']
    rw [← sum_eq_of_complex_lem_19, eq_of_zmod_complex_lem]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_33581 : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast h_step_33581 ((V 1).pow 6)
  have h_step_37178 : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [h_step_37178, ← h_step_33581, eq_of_complex_lem_722, h_step_14951, ModularForm.coe_pow]
  have h_step_4172 : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, zmodComplexFinsetDef ρ h_step_748 R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh subgroup_mem_lem, sum_eq_of_complex_lem_22]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ AuxNs1766.aux_decl_438 aux_sym_6589 := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [h_step_4172]
    obtain ⟨a, ha, hva⟩ := coeff_sum_mem_of_power_series_lem _ _ _
      (mem_of_subring_zmod_lem ρ _ h_step_748 R _ h_step_22731 h_step_32397) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [h_step_4172]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, zmodComplexFinsetDef ρ h_step_748 R h z • qExpansion p (f z) with hP
    have h_step_51743 : ∀ i, P.coeff i = ∑ z, zmodComplexFinsetDef ρ h_step_748 R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [h_step_51743]
      simp [h_step_39363 _ _ hi]
    have h_step_50477 : P.coeff ((n + s * p) / 24) = ((∑ x, l x * h_step_54936 h x : L) : ℂ) := by
      rw [h_step_51743]
      simp only [h_step_56128]
      change ∑ z, zmodComplexFinsetDef ρ h_step_748 R h z * zmodSumDef_3 n κ z = _
      rw [← sum_eq_of_complex_lem_19]
      simp only [aux_sym_71, LinearMap.coe_mk, AddHom.coe_mk, eq_of_zmod_complex_lem_7]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(h_step_35218 h x).1]
    obtain ⟨aux_sym_10106, aux_sym_8976⟩ := coeff_eq_zero_of_power_series_complex_lem P _ 6 hP0
    have hunit : v (∑ x, l x * h_step_54936 h x) = 1 := h_step_50655 _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * h_step_54936 h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, aux_sym_8976⟩
    rw [aux_sym_10106, h_step_50477]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have aux_sym_8036 := (h_step_35080 p m G L v τ μ ⟨φ j, h_step_18507 j⟩ 1 (by omega) aux_sym_6589 hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact h_step_9721 _ rfl) hlead
  apply aux_sym_8036
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [h_step_37178]
    rfl
  rw [e1, h_step_23430]
  simp [aux_sym_71, eq_of_zmod_complex_lem_11, h_step_6520]

end aux_sym_5167.AuxNs105.aux_sym_66
