module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

namespace PolynomialRingsNs1824
variable {Φ : Type} {s m : ℕ}

def polynomialRingsDef_672 : Φ ⊕ primeDef_180 s m → ConvexMeasureNs106 (fun _ : TowerConstants Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def wittSubspaceDef_464 : ConvexMeasureNs106 (fun _ : TowerConstants Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def primeDef_202 (p : ℕ) (v : ConvexMeasureNs106 (fun _ : TowerConstants Φ s => m + 1)) : ℕ := p ^ v.1.2

def mvpolyPolySuppDef_58 {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K) :
    CoreArithmeticNs16 K (fun _ : TowerConstants Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain polynomialRingsDef_672 b +
    Finsupp.single wittSubspaceDef_464 (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b)) (R.coeff b)

theorem witt_subspace_eq_lem_3048 (p : ℕ) [Fact p.Prime] (a : CombinatoricsGraphNs4 (fun _ : TowerConstants Φ s => m + 1)) :
    deg_ne_lem p (1 : TowerConstants Φ s → ℝ) a = (Finsupp.weight (primeDef_202 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, primeDef_202, val_iff_lem_160, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem witt_subspace_eq_lem_762 (p : ℕ) (x : Φ ⊕ primeDef_180 s m) :
    primeDef_202 p (polynomialRingsDef_672 x) = (Sum.elim 1 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [primeDef_202, polynomialRingsDef_672, logDef_18]

theorem witt_subspace_eq_lem_3486 (p : ℕ) (b : Φ ⊕ primeDef_180 s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem witt_subspace_eq_lem_3160 (p : ℕ) (b : Φ ⊕ primeDef_180 s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (primeDef_202 p) (Finsupp.mapDomain polynomialRingsDef_672 b + Finsupp.single wittSubspaceDef_464 n) =
      Finsupp.weight (Sum.elim 1 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • primeDef_202 p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [witt_subspace_eq_lem_762]
  simp [primeDef_202, wittSubspaceDef_464]

theorem witt_subspace_mem_of_mvpoly_poly_lem_78 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K) (hD : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 1 0) (D * p ^ m) R)
    (hk : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 0 (logDef_18 p)) (k * p ^ m) R) :
    mvpolyPolySuppDef_58 (D * p ^ m) R ∈ IsSubmoduleAbsLePred p (fun _ : TowerConstants Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, witt_subspace_eq_lem_3048,
    witt_subspace_eq_lem_3160, witt_subspace_eq_lem_3486]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_272 {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K) (hN : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 1 0) N R)
    (Z : ConvexMeasureNs106 (fun _ : TowerConstants Φ s => m + 1) → S) (y : Φ ⊕ primeDef_180 s m → S) (a : S) (ha : a * Z wittSubspaceDef_464 = 1)
    (hg : ∀ g, y (.inl g) = a * Z (polynomialRingsDef_672 (.inl g))) (hl : ∀ x, y (.inr x) = Z (polynomialRingsDef_672 (.inr x))) :
    a ^ N * aeval Z (mvpolyPolySuppDef_58 N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [mvpolyPolySuppDef_58, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) x) * Z (polynomialRingsDef_672 x) := by
    rintro (g | x) <;> simp [hg, hl]
  have mvpoly_poly_tot_deg_le_lem_206 : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b * b.prod fun x k => Z (polynomialRingsDef_672 x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), mvpoly_poly_tot_deg_le_lem_206]
  have hsplit : a ^ N * Z wittSubspaceDef_464 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b)) *
          Z wittSubspaceDef_464 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z wittSubspaceDef_464 ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b)) *
        b.prod fun x k => Z (polynomialRingsDef_672 x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end PolynomialRingsNs1824

open PolynomialRingsNs1824 in
theorem witt_subspace_eq_lem_2428 : WittMvpolyPolyStruct30 := by
  unfold WittMvpolyPolyStruct30
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ h_step_hyp_57816
  obtain ⟨R₀, hD, hk, hR₀⟩ := h_step_hyp_57816
  refine ⟨mvpolyPolySuppDef_58 (D * p ^ m) R₀, witt_subspace_mem_of_mvpoly_poly_lem_78 p D k R₀ hD hk, ?_⟩
  unfold WittSubspaceNs76.PolynomialRingsNs232
  intro S _ _ T Θ v u c' hdl hW h_le_hyp_4608
  obtain ⟨hfr, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_25648, huniv⟩ := hU
  let τ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittVector p S := WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S)
  have h_exists_hyp_278 : MatrixLinearNs402 I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, h_step_hyp_54714, h_step_hyp_20576⟩ := huniv (WittVector p S) τ T Θ v hdl hW h_le_hyp_4608
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v h_exists_hyp_278 hdl hW h_le_hyp_4608
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, h_step_hyp_20576]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.tower 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.tower 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, h_step_hyp_54714, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [WittSubspaceNs76.tower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [WittSubspaceNs76.tower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, witt_subspace_prop_of_mvpoly_poly_lem_138, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.val_exists_lem κ.frame)).coeff 0 = (v (𝓜.absDef_232 κ.frame)).coeff 0 := by
    rw [h_step_hyp_25648, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := polynomial_rings_eq_of_mvpoly_poly_lem_272 (D * p ^ m) R₀ hD (fun w => (κ.tower 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (wittDef_70 p (u κ.side : WittVector p S)
      (fun i => κ.tower 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.tower 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [wittSubspaceDef_464, WittSubspaceNs76.tower, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, polynomialRingsDef_672, WittSubspaceNs76.tower, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have h_step_hyp_31472 : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.wittSubspaceDef_534 𝓜 l D v u).coeff 0 = (v (𝓜.absDef_232 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [WittSubspaceNs76.wittSubspaceDef_534, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.tower 𝓜 v u w.1.1).coeff w.1.2) (mvpolyPolySuppDef_58 (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, h_step_hyp_31472, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end Arithmetic2.V.CoreArithmeticNs174
