module

public import Proofs.CoreArithmetic.ESumEq756
public import Proofs.MatrixLinear.CorollariesSubmoduleFiniteZmodPart2
public import Proofs.MatrixLinear.CorollariesZmodEq944
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart42
public import Proofs.CoreArithmetic.ECoreArithmeticEqPart19
public import Proofs.CoreArithmetic.EDiscrExists6

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private theorem matrix_det_zmod_eq_lem_10 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem det_zmod_eq_lem_2 (g : SL(2, ℤ)) (hψ : ψ.ArtinGaloisNs846 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := by
  exact hψ.idealIdealDef g

private theorem zmod_eq_lem_778 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem det_exp_prime_eq_lem (hψ : ψ.ArtinGaloisNs846 t) : ψ.matrix_linear_eq_of_matrix_lem_2.ArtinGaloisNs846 t := by
  exact hψ.matrix_linear_eventually_lem_2

private theorem matrix_linear_eq_zero_of_has_sum_lem {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem matrix_linear_eq_of_has_sum_lem_2 {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (matrix_linear_eq_zero_of_has_sum_lem hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem submodule_mem_lem_346 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : PolynomialRingsNs2194 p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine matrix_linear_eq_of_has_sum_lem_2 hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem has_sum_sum_eq_lem_12 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_sum_eq_lem_2 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, PolynomialRingsNs2194 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem sum_eq_lem_720 {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def artinGaloisDef_52 : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem matrix_linear_eq_lem_196 (k l : ℕ) :
    artinGaloisDef_52 (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [artinGaloisDef_52]

private noncomputable def IsSumMemPred2 (S : CoreArithmeticNs30 p → MvPowerSeries (Fin 2) (matrixZmodPrimeDef p))
    (ψ : CoreArithmeticNs30 p) (k l : ℕ) : matrixZmodPrimeDef p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem CoreArithmeticNs3226.det_eq_lem_298 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) :
    ∃ (norm_le_lem_972 : CoreArithmeticNs30 p → ℕ → ℍ → ℂ) (S : CoreArithmeticNs30 p → MvPowerSeries (Fin 2) (matrixZmodPrimeDef p))
      (K r : ℕ) (e : Fin r ≃ {ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × Fin (K + 1)) (n : ℕ)
      (m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p) (R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → CoreArithmeticNs978 A (discrDef_4 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, PolynomialRingsNs2194 p A (norm_le_lem_972 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            matrixZmodPrimeDef p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, norm_le_lem_972 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            combinatoricsGraphDef_222 c ψ m₀ N₀ then 0
          else norm_le_lem_972 ψ ((k : ℤ) - (combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            combinatoricsGraphDef_222 c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.matrix_linear_eq_of_matrix_lem_2)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * norm_le_lem_972 (e i).1.1 (e i).2 τ₁ *
          norm_le_lem_972 (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => norm_le_lem_972 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => norm_le_lem_972 ψ.matrix_linear_eq_of_matrix_lem_2 l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
          R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨norm_le_lem_972, S, hS⟩ := H.det_coeff_eq_lem_2 hp ht hA
  have h_step_hyp_58086 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k,
      PolynomialRingsNs2194 p A (norm_le_lem_972 ψ k) fun j => (IsSumMemPred2 S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have h_step_hyp_52786 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, PolynomialRingsNs2194 p A (fun τ => norm_le_lem_972 ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := det_zmod_eq_lem_2 g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [CoreArithmeticNs30.matrix_linear_eq_lem_13380, zmod_eq_lem_778, CoreArithmeticNs30.matrix_linear_eq_lem_92] at h
    by_cases hk : (k : ℤ) < combinatoricsGraphDef_222 c ψ m₀ N₀ -
        combinatoricsGraphDef_222 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => norm_le_lem_972 ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => norm_le_lem_972 ψ k (g • τ)) = norm_le_lem_972 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (combinatoricsGraphDef_222 c ψ m₀ N₀ -
            combinatoricsGraphDef_222 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have h_step_hyp_33556 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, norm_le_lem_972 ψ k (g • τ) = norm_le_lem_972 ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, CoreArithmeticNs30.matrix_linear_eq_lem_92, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × ℕ → ℍ → ℂ := fun x => norm_le_lem_972 x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    submodule_finite_of_zmod_lem (p := p) f A (fun x g => h_step_hyp_52786 x.1.1 x.1.2 g x.2)
      (fun x g hg τ => h_step_hyp_33556 x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, h_subset_hyp_154, h_step_hyp_9478, h_lin_indep_hyp_110⟩ := exists_linearIndependent ℂ (Set.range f)
  have h_supp_finite_hyp_4 : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (h_subset_hyp_154 x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype h_lin_indep_hyp_110
    exact Set.finite_coe_iff.mp hli.finite
  have h_exists_hyp_324 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => h_subset_hyp_154 ha
  choose idx hidx using h_exists_hyp_324
  set K : ℕ := h_supp_finite_hyp_4.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with h_step_hyp_26958
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (h_supp_finite_hyp_4.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × Fin (K + 1))) ≃
      {ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => norm_le_lem_972 (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} × Fin (K + 1))) → ℕ → matrixZmodPrimeDef p :=
    fun i j => IsSumMemPred2 S (e i).1.1 (e i).2 j
  have hb : ∀ i, PolynomialRingsNs2194 p A (b i) fun j => (β i j : ℂ) :=
    fun i => h_step_hyp_58086 _ (e i).1.2 _
  have h_mem_hyp_2074 : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := h_step_hyp_9478 ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have artin_galois_le_lem_3434 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, (fun l => (IsSumMemPred2 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => submodule_mem_lem_346 hb (h_step_hyp_58086 ψ hψ k) (h_mem_hyp_2074 (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k l,
      IsSumMemPred2 S ψ k l = IsSumMemPred2 S ψ.matrix_linear_eq_of_matrix_lem_2 l k := by
    intro ψ hψ k l
    have h_step_hyp_18654 : ψ.matrix_linear_eq_of_matrix_lem_2.ArtinGaloisNs846 t := det_exp_prime_eq_lem hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.matrix_linear_eq_of_matrix_lem_2)
    have hS' : CoreArithmeticNs978 A (discrDef_4 c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ h_step_hyp_18654).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.core_arithmetic_eq_of_det_lem_12 hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := CoreArithmeticNs978.convex_measure_mem_lem_14 (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold IsSumMemPred2
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ l, (fun k => (IsSumMemPred2 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := artin_galois_le_lem_3434 ψ.matrix_linear_eq_of_matrix_lem_2 (det_exp_prime_eq_lem hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := sum_eq_of_submodule_lem_6 β
    (fun x : {ψ : CoreArithmeticNs30 p // ψ.ArtinGaloisNs846 t} => IsSumMemPred2 S x.1) (fun x k => artin_galois_le_lem_3434 x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : CoreArithmeticNs30 p → Fin _ → Fin _ → matrixZmodPrimeDef p :=
    fun ψ => if h : ψ.ArtinGaloisNs846 t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * IsSumMemPred2 S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have h_lt_hyp_1426 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (IsSumMemPred2 S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : matrixZmodPrimeDef p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have core_arithmetic_le_lem_1142 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_hyp_40668 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = norm_le_lem_972 ψ k τ := by
    intro ψ hψ k τ
    have h1 := (has_sum_sum_eq_lem_12 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (IsSumMemPred2 S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [h_lt_hyp_1426 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((h_step_hyp_58086 ψ hψ k).2 τ))
  have h_step_hyp_38188 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = norm_le_lem_972 ψ.matrix_linear_eq_of_matrix_lem_2 l τ := by
    intro ψ hψ l τ
    have h1 := (has_sum_sum_eq_lem_2 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (IsSumMemPred2 S ψ.matrix_linear_eq_of_matrix_lem_2 l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, h_lt_hyp_1426 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((h_step_hyp_58086 _ (det_exp_prime_eq_lem hψ) l).2 τ))
  have h_step_hyp_61284 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => norm_le_lem_972 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_sum_eq_lem_2 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← h_step_hyp_40668 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have h_step_hyp_30604 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => norm_le_lem_972 ψ.matrix_linear_eq_of_matrix_lem_2 l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_sum_eq_lem_12 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← h_step_hyp_38188 ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have h_step_hyp_47996 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ → R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (artinGaloisDef_52.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * norm_le_lem_972 ψ k τ₂)) (fun k => by
        have h0 := ((h_step_hyp_58086 ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, matrix_linear_eq_lem_196, IsSumMemPred2, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (h_step_hyp_61284 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have core_arithmetic_eq_lem_15176 := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [core_arithmetic_eq_lem_15176]
    ring
  have h_finrank_le_hyp_74 : ∀ ψ : CoreArithmeticNs30 p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (sum_eq_lem_720 fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (sum_eq_lem_720 fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨norm_le_lem_972, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, h_step_hyp_61284 ψ hψ, h_step_hyp_30604 ψ hψ,
    H.core_arithmetic_ne_of_det_lem hψ (h_finrank_le_hyp_74 ψ).1 (h_finrank_le_hyp_74 ψ).2 (h_step_hyp_47996 ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ core_arithmetic_le_lem_1142 _

theorem CoreArithmeticNs3226.sum_prod_eq_of_mvpoly_poly_lem_2 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ)
      (m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p) (R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, PolynomialRingsNs2194 p A (b i) fun k => β i k) ∧
      (∀ (ψ : CoreArithmeticNs30 p) τ₁ τ₂, ψ.ArtinGaloisNs846 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
        R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨norm_le_lem_972, S, K, r, e, n, m, R, hn, h⟩ := H.det_eq_lem_298 hF hp ht hA
  refine ⟨r, fun i => norm_le_lem_972 (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end AbelianHeightsNs304.E
