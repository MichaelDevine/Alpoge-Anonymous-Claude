module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixSumZmod
public import Proofs.CombinatoricsGraph.CorollariesValuesSumLe1286
public import Proofs.MatrixLinear.MatrixLinearNs12DetNeZero
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart19

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace MatrixLinearIntegralNs

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem matrix_linear_eq_of_zmod_lem_26 (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    matrixZmodDef_28 ρ (g * h) φ = matrixZmodDef_28 ρ g (matrixZmodDef_28 ρ h φ) := by
  funext x
  simp only [matrixZmodDef_28, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem matrix_zmod_eq_lem_62 (φ : (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ 1 φ = φ := by
  funext x
  simp only [matrixZmodDef_28, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem sum_mem_of_matrix_prime_lem {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, matrixZmodDef_28 ρ g (φ i) := by
  funext x
  simp only [matrixZmodDef_28, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem core_arithmetic_eq_of_matrix_prime_lem_24 (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    matrixZmodDef_28 ρ g (fun y => φ y * c) = fun x => matrixZmodDef_28 ρ g φ x * c := by
  funext x
  simp only [matrixZmodDef_28, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def derivDef_2 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * zmodMatrixZmodDef_14 ρ R (matrixZmodDef_28 ρ h φ) x
  map_add' φ ψ := by
    simp only [zmodMatrixZmodDef_14, matrixZmodDef_28, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [zmodMatrixZmodDef_14, matrixZmodDef_28, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def zmodDef_140 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  derivDef_2 ρ l R h fun w => if z = w then 1 else 0

theorem matrix_linear_prop_of_sum_lem_22 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : derivDef_2 ρ l R h φ = ∑ z, zmodDef_140 ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (derivDef_2 ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem matrix_linear_mem_of_zmod_lem_24 (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    zmodDef_140 ρ l R h z ∈ A := by
  simp only [zmodDef_140, derivDef_2, LinearMap.coe_mk, AddHom.coe_mk, zmodMatrixZmodDef_14, matrixZmodDef_28,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def matrixDef_796 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem matrix_linear_eq_lem_10236 (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem matrix_linear_eq_of_matrix_zmod_lem_8 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    matrixDef_796 (matrixDef_796 J h) h⁻¹ = J := by
  simp only [matrixDef_796, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [matrix_linear_eq_lem_10236, Matrix.one_mul, Matrix.mul_one]

theorem matrix_linear_mem_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ matrixZmodMatrixDef_20 J) :
    h⁻¹ * g * h ∈ matrixZmodMatrixDef_20 (matrixDef_796 J h) := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have linear_recurrence_eq_lem_486 : (h⁻¹ * g * h).1 * matrixDef_796 J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [matrix_linear_eq_lem_10236, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have linear_recurrence_eq_lem_500 : matrixDef_796 J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [matrix_linear_eq_lem_10236, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, hg])
  · exact Or.inr (by rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem combinatorics_graph_mem_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) : -g ∈ matrixZmodMatrixDef_20 J := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem matrix_linear_eq_of_matrix_zmod_lem_32 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : IsMatrixZmodMatrixMemPred J R) (h : SL(2, ZMod p)) :
    IsMatrixZmodMatrixMemPred (matrixDef_796 J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact matrix_linear_mem_of_matrix_zmod_lem h (hR.1 hg)
  · have hc := matrix_linear_mem_of_matrix_zmod_lem h⁻¹ hg'
    rw [matrix_linear_eq_of_matrix_zmod_lem_8, inv_inv] at hc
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

theorem matrix_linear_prop_of_matrix_zmod_lem_6 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (h : SL(2, ZMod p)) :
    MatrixLinearNs2686 (matrixDef_796 J h) := by
  have ht : (matrixDef_796 J h).trace = J.trace := by
    rw [matrixDef_796, Matrix.trace_mul_cycle, matrix_linear_eq_lem_10236, Matrix.one_mul]
  have hd : (matrixDef_796 J h).det = J.det := by
    rw [matrixDef_796, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ matrix_eq_zero_lem_168.1, fun a => hd ▸ matrix_eq_zero_lem_168.2 a⟩

theorem zmod_ne_lem (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have h_step_hyp_49946 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at h_step_hyp_49946
  simp only [Matrix.one_apply_eq] at h_step_hyp_49946
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h_step_hyp_49946
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem matrix_linear_exists_of_matrix_zmod_lem_4 (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, IsMatrixZmodMatrixMemPred J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(matrixZmodMatrixDef_20 J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have coeff_ne_zero_of_val_lem : e g ≠ e (-g) := fun h => zmod_ne_lem hp g (e.injective h)
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨combinatorics_graph_mem_of_matrix_zmod_lem hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem matrix_linear_eq_of_matrix_zmod_lem_16 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : IsMatrixZmodMatrixMemPred J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : matrixZmodDef_28 ρ (-1) φ = φ) :
    zmodMatrixZmodDef_8 ρ J φ = zmodMatrixZmodDef_14 ρ R φ + zmodMatrixZmodDef_14 ρ R φ := by
  classical
  have hN : matrixZmodMatrixDef_20 J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact combinatorics_graph_mem_of_matrix_zmod_lem (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [zmodMatrixZmodDef_8, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, matrix_linear_eq_of_zmod_lem_26, hφ]

theorem matrix_linear_eq_of_zmod_lem_138 (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    zmodMatrixZmodDef_14 ρ R (matrixZmodDef_28 ρ h φ) = matrixZmodDef_28 ρ h (zmodMatrixZmodDef_14 ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [zmodMatrixZmodDef_14, zmodMatrixZmodDef_14, sum_mem_of_matrix_prime_lem, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← matrix_linear_eq_of_zmod_lem_26, ← matrix_linear_eq_of_zmod_lem_26]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)

theorem zmod_mem_lem_42 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ CombinatoricsGraphValuesNs4.valPrimeDef core_arithmetic_eq_lem_15176 := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using deriv_coeff_nat_deg_le_lem_6)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem matrix_linear_mem_of_zmod_lem_20 (hW : IsMatrixZmodMatrixExistsPred2 ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (h_step_hyp_45388 : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ CombinatoricsGraphValuesNs4.valPrimeDef core_arithmetic_eq_lem_15176 := by
  have hc : matrixZmodPrimeDef p ≤ CombinatoricsGraphValuesNs4.valPrimeDef core_arithmetic_eq_lem_15176 :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (zmod_mem_lem_42 core_arithmetic_eq_lem_15176 hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := h_step_hyp_45388 _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def mvpolyPolyDef_872 (A : Subring ℂ) : Subring (PowerSeries ℂ) where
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

theorem coeff_sum_mem_lem_98 (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ mvpolyPolyDef_872 A := by
    refine (mvpolyPolyDef_872 A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (mvpolyPolyDef_872 A).pow_mem hmem n i

theorem coeff_eq_zero_lem_120 (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem sum_dvd_lem_12 {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem core_arithmetic_dvd_lem_110 (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem matrix_linear_dvd_lem_10 (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem matrix_linear_eq_of_zmod_lem_8 (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : derivDef_2 ρ l R 1 (matrixZmodDef_28 ρ h φ) = derivDef_2 ρ l R h φ := by
  simp only [derivDef_2, LinearMap.coe_mk, AddHom.coe_mk, matrix_zmod_eq_lem_62]

omit [Fact p.Prime] in
theorem core_arithmetic_mem_lem_48 : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem sum_eq_lem_674 {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh core_arithmetic_mem_lem_48, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh core_arithmetic_mem_lem_48]

end MatrixLinearIntegralNs

open MatrixLinearIntegralNs in
theorem matrix_linear_le_lem_2170 : MatrixLinearIntegralNs := by
  intro h_step_hyp_10942 h_step_hyp_16752 h_eq_hyp_6096 h_step_hyp_3542 h_step_hyp_15192 h_step_hyp_36854 p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW matrix_eq_zero_lem_168 hj hw hwp hsum
  have h_le_hyp_12504 : 20 ≤ p := by
    have h := Corollaries.AbelianHeightsNs522.abelian_heights_le_lem_622 hp
    have h_le_hyp_11598 : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast h_le_hyp_11598
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have h_eq_hyp_7594 := h_step_hyp_10942 p n s (2 * m) κ ρ h_le_hyp_12504 hT hS hW
  have hfix : ∀ τ', matrixZmodDef_28 ρ (-1) (contDef_28 κ s τ') = contDef_28 κ s τ' := by
    intro τ'
    funext x
    have h := h_eq_hyp_7594.1 (-1 : SL(2, ℤ)) τ' x
    rw [matrix_linear_dvd_lem_10 _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have mvpoly_poly_coeff_eq_lem_106 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [mvpoly_poly_coeff_eq_lem_106] at h
    exact h.symm
  obtain ⟨R, hR⟩ := matrix_linear_exists_of_matrix_zmod_lem_4 hp2 J
  have h_le_hyp_1738 : ∀ x, zmodMatrixZmodDef_14 ρ R (contDef_28 κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (matrix_linear_eq_of_matrix_zmod_lem_16 ρ hR _ (hfix τ)) x
    have h2 : zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x = 0 := by
      have e : contDef_28 (p := p) κ s τ = fun y => matrixDef_484 κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [zmodMatrixZmodDef_8, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, zmodMatrixZmodDef_8, Finset.sum_apply]
      simp only [core_arithmetic_eq_of_matrix_prime_lem_24, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, core_arithmetic_eq_lem_15176, h_mvpoly_poly_hyp_50, hζ, h_ne_hyp_74, h_step_hyp_45388, S, h_card_le_hyp_104, h_step_hyp_56824⟩ := h_step_hyp_15192 F φ j w p (p ^ 7) hwp hw
  have h_le_hyp_9082 := matrix_linear_mem_of_zmod_lem_20 ρ core_arithmetic_eq_lem_15176 hW hζ h_step_hyp_45388
  have h_step_hyp_53104 := fun h : SL(2, ZMod p) =>
    h_step_hyp_3542 p n s (2 * m) κ ρ (matrixDef_796 J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (matrix_linear_prop_of_matrix_zmod_lem_6 matrix_eq_zero_lem_168 h).1 (det_ne_zero_of_matrix_zmod_lem_4 (matrix_linear_prop_of_matrix_zmod_lem_6 matrix_eq_zero_lem_168 h)).1
      (det_ne_zero_of_matrix_zmod_lem_4 (matrix_linear_prop_of_matrix_zmod_lem_6 matrix_eq_zero_lem_168 h)).2
      (matrix_linear_eq_of_matrix_zmod_lem_32 hR h) core_arithmetic_eq_lem_15176 hζ h_step_hyp_45388
  choose h_step_hyp_62058 h_log_le_hyp_706 using fun h x => (h_step_hyp_53104 h).1 x
  have h_card_hyp_160 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, val_fld_1682, h_le_hyp_14004⟩ := h_step_hyp_36854 L v (Fin 3 → ZMod p) (Finset.univ.image h_step_hyp_62058) core_arithmetic_eq_lem_15176
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (h_log_le_hyp_706 h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (h_step_hyp_53104 h).2
      exact ⟨x, by rwa [show h_step_hyp_62058 h x = a from Subtype.ext ((h_log_le_hyp_706 h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image h_step_hyp_62058).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans h_card_hyp_160) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) h_card_le_hyp_104, h_step_hyp_56824⟩
  choose f hf1 hf2 h_step_hyp_44570 h_step_hyp_63382 using h_step_hyp_16752 p n s (2 * m) κ ρ h_le_hyp_12504 hT hS hW
  set h_step_hyp_906 : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with h_ne_zero_hyp_908
  have h_step_hyp_25724 : ∀ x, h_step_hyp_906 x ∈ CombinatoricsGraphValuesNs4.valPrimeDef core_arithmetic_eq_lem_15176 := fun x => ⟨l x, rfl, val_fld_1682 x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, zmodDef_140 ρ h_step_hyp_906 R h z • f z
  have h_step_hyp_26494 : ∀ h τ', V h τ' = derivDef_2 ρ h_step_hyp_906 R h (contDef_28 κ s τ') := by
    intro h τ'
    rw [matrix_linear_prop_of_sum_lem_22]
    simp [V, hf1]
  have h_step_hyp_16958 : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, zmodDef_140 ρ h_step_hyp_906 R 1 z * (fun τ'' => contDef_28 κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, sum_dvd_lem_12]
    funext τ'
    rw [h_step_hyp_26494]
    simp only [h_eq_hyp_7594.1 γ τ']
    rw [← matrix_linear_prop_of_sum_lem_22, matrix_linear_eq_of_zmod_lem_8]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_le_hyp_9434 : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast h_le_hyp_9434 ((V 1).pow 6)
  have h_le_hyp_10430 : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [h_le_hyp_10430, ← h_le_hyp_9434, core_arithmetic_dvd_lem_110, h_step_hyp_16958, ModularForm.coe_pow]
  have h_mem_hyp_362 : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, zmodDef_140 ρ h_step_hyp_906 R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh core_arithmetic_mem_lem_48, sum_eq_lem_674]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ CombinatoricsGraphValuesNs4.valPrimeDef core_arithmetic_eq_lem_15176 := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [h_mem_hyp_362]
    obtain ⟨a, ha, hva⟩ := coeff_sum_mem_lem_98 _ _ _
      (matrix_linear_mem_of_zmod_lem_24 ρ _ h_step_hyp_906 R _ h_step_hyp_25724 h_le_hyp_9082) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [h_mem_hyp_362]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, zmodDef_140 ρ h_step_hyp_906 R h z • qExpansion p (f z) with hP
    have h_le_hyp_14312 : ∀ i, P.coeff i = ∑ z, zmodDef_140 ρ h_step_hyp_906 R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [h_le_hyp_14312]
      simp [h_step_hyp_44570 _ _ hi]
    have h_prod_le_hyp_18 : P.coeff ((n + s * p) / 24) = ((∑ x, l x * h_step_hyp_62058 h x : L) : ℂ) := by
      rw [h_le_hyp_14312]
      simp only [h_step_hyp_63382]
      change ∑ z, zmodDef_140 ρ h_step_hyp_906 R h z * matrixSumZmodDef_2 n κ z = _
      rw [← matrix_linear_prop_of_sum_lem_22]
      simp only [derivDef_2, LinearMap.coe_mk, AddHom.coe_mk, matrix_linear_eq_of_zmod_lem_138]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(h_log_le_hyp_706 h x).1]
    obtain ⟨core_arithmetic_eq_lem_23628, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := coeff_eq_zero_lem_120 P _ 6 hP0
    have hunit : v (∑ x, l x * h_step_hyp_62058 h x) = 1 := h_le_hyp_14004 _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * h_step_hyp_62058 h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, polynomial_rings_le_of_mvpoly_poly_lem_152⟩
    rw [core_arithmetic_eq_lem_23628, h_prod_le_hyp_18]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have coeff_ne_zero_of_val_lem := (h_eq_hyp_6096 p m G L v τ μ ⟨φ j, h_mvpoly_poly_hyp_50 j⟩ 1 (by omega) core_arithmetic_eq_lem_15176 hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact h_ne_hyp_74 _ rfl) hlead
  apply coeff_ne_zero_of_val_lem
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [h_le_hyp_10430]
    rfl
  rw [e1, h_step_hyp_26494]
  simp [derivDef_2, matrix_zmod_eq_lem_62, h_le_hyp_1738]

end Arithmetic2.Variants.MatrixLinearNs12
