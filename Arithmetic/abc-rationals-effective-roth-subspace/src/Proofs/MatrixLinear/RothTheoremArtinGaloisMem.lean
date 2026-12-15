import Proofs.WittSubspace.RothTheoremWittPrime20
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem artin_galois_mem_lem_1048 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ submoduleAbsDef_16 p dep K ω γ) (h : γ ≤ γ') : P ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hP a ha).le.trans h

private theorem witt_subspace_mem_lem_32 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') : P ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hP a ha).trans h

private def injDef_32 (n : ℕ) (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) : ConvexMeasureNs106 (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem inj_eq_lem_70 (n : ℕ) : Function.Injective (injDef_32 n) := by
  rintro ⟨⟨i, j⟩, core_arithmetic_eq_lem_15176⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem matrix_linear_mem_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
    (hP : P ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) :
    primeDef_38 p n P ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have hs : (primeDef_38 p n P).support = Finset.image
      (Finsupp.mapDomain (injDef_32 n)) P.support :=
    support_rename_of_injective (inj_eq_lem_70 n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (injDef_32 n) b) = deg_ne_lem p (1 : Fin 2 → ℝ) b := by
    simp only [deg_ne_lem, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : ConvexMeasureNs106 (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * val_iff_lem_160 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [IsPolyCoeffNatDegLePred6]
  exact supp_iff_lem_50.1 hP b hb

private theorem witt_subspace_eq_lem_2702 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : IsPolynomialRingsExistsPred102 p dep K (X l) = X (⟨(l, 0), hl⟩ : ConvexMeasureNs106 dep) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (A := K) (⟨(l, 0), hl⟩ : ConvexMeasureNs106 dep))

private theorem matrix_linear_eq_of_mvpoly_poly_lem_424 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) :
    primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) g) =
      IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename Fin.castSucc g) := by
  have core_arithmetic_le_lem_1142 : 0 < n := hn
  have h : (primeDef_38 p n).comp (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, witt_subspace_eq_lem_2702 i core_arithmetic_le_lem_1142, witt_subspace_eq_lem_2702
        (Fin.castSucc i) core_arithmetic_le_lem_1142]
    exact (map_pow (primeDef_38 p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (injDef_32 n) _))
  exact DFunLike.congr_fun h g

private theorem polynomial_rings_eq_lem_1690 {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) (m : ℕ) :
    deg_ne_lem p ω (Finsupp.single v m) = m * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : ConvexMeasureNs106 dep) (c : ℕ) => c • (ω i.1.1 * val_iff_lem_160 p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem matrix_linear_mem_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ submoduleAbsDef_16 p (fun _ : Fin 3 => n)
            (MatrixLinearNs370.AlgClosureLoc6 p) ω (ω l) := by
  have core_arithmetic_le_lem_1142 : 0 < n := hn
  have hb : IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), core_arithmetic_le_lem_1142⟩ : ConvexMeasureNs106 (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [witt_subspace_eq_lem_2702 l core_arithmetic_le_lem_1142]
    exact X_pow_eq_monomial
  refine supp_iff_lem_32.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (polynomial_rings_eq_lem_1690 ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem matrix_linear_mem_of_mvpoly_poly_lem_204 {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) g ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 n)
        (MatrixLinearNs370.AlgClosureLoc6 p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => artin_galois_mem_lem_1048
    (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem matrix_linear_le_of_submodule_lem_62 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem matrix_linear_mem_of_submodule_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (CoreArithmeticNs16 K fun _ : Fin 3 => n)} {a b : ℝ} {N c : CoreArithmeticNs16 K fun _ : Fin 3 => n}
    (hN : N ∈ M * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 a * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 b ≤
      M * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact matrix_linear_le_of_submodule_lem_62 le_rfl (Submodule.mul_le.2 fun x hx y hy => witt_subspace_mem_lem_190 hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem matrix_linear_le_of_prime_lem_40 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : ArtinGaloisNs1088 p Unit (CoreArithmeticNs16 K fun _ : Fin 3 => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => witt_subspace_mem_lem_32 hx ?_)
  exact_mod_cast h

theorem matrix_linear_prop_of_mvpoly_poly_lem_30 (hB : MvpolyPolyTotDegStruct28) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
        {f : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 e)
        (h_eq_hyp_4562 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f ∈ IsIdealSuppAbsExistsPred p c Q)
    (h0 : ∀ I : CombinatoricsGraphNs4 (wittPrimeDef_20 n), deg_ne_lem p 1 I ≤ c →
      ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134 K
          (3 * H) j f) 1,
        primeDef_38 p n
            (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q) - P ∈
          submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
              (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K + e))
    (h_le_hyp_8702 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H) ∈
      null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134 K
          (3 * H) j f) 2 := by
  have h_le_hyp_14672 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_zmod_eq_hyp_14 : ∀ ω : Fin 3 → ℝ, IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H) ∈
      submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact supp_abs_exists_lem_4 (witt_subspace_mem_lem_150 (matrix_linear_mem_of_prime_lem_28 hn ω 0) (matrix_linear_mem_of_prime_lem_28 hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p), a.totalDegree ≤ 4 * H →
      primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) ⊔
          null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134
              K (3 * H) j f) 1) *
          IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    intro a ha
    have hfe : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 δ :=
      witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hf
    have h_mem_hyp_2074 := submodule_abs_exists_lem_22 hQ hfe h_eq_hyp_4562
    set c₀ := IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f)) = c₀ * IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n)
        (MatrixLinearNs370.AlgClosureLoc6 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) f = B at h_mem_hyp_2074 ⊢
    induction h_mem_hyp_2074 using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (primeDef_38 p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (primeDef_38 p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (primeDef_38 p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have deriv_coeff_nat_deg_le_lem_6 : (X 1 : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : primeDef_38 p n (c₀ * (D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q * A)) =
          primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q)
              * C := by
        rw [hC, ← map_mul (primeDef_38 p n), hc₀, deriv_coeff_nat_deg_le_lem_6]
        refine congrArg (primeDef_38 p n) ?_
        simp only [map_mul, map_pow]
        ring
      have h_step_hyp_45570 : C ∈ IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine matrix_linear_mem_of_prime_lem_26
            (witt_subspace_mem_lem_32 (witt_subspace_mem_lem_190 (matrix_linear_mem_of_mvpoly_poly_lem_204 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (primeDef_38 p n
          (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K * D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := matrix_linear_mem_of_submodule_prime_lem hR h_step_hyp_45570
        have h2 : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (K + e) (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p
            (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) * IsSubmoduleAbsLePred p (fun _ : Fin 3 => n)
                (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
          matrix_linear_le_of_submodule_lem_62 (matrix_linear_le_of_prime_lem_40 _ (by omega)) fun x hx => witt_subspace_mem_lem_32 hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact matrix_linear_le_of_submodule_lem_62 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (witt_subspace_mem_lem_32 h_step_hyp_45570 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (MatrixLinearNs370.AlgClosureLoc6 p) f δ H core_arithmetic_eq_zero_lem_46 hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (MatrixLinearNs370.AlgClosureLoc6 p)
            {IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) ⊔
          null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyMvpolyDef_270 p n F) τ (IsMvpolyPolyPropPred64 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134
              K (3 * H) j f) 1) *
          IsSubmoduleAbsLePred p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    intro w a b ha hb hw
    have hE : IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H) =
        primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (a * (X 1 ^ (H - δ) * f))) +
          IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Fin.castSucc w)) ^ (3 * H) *
            primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) b) := by
      have e1 : IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X 0 * X 1) ^ (2 * H) =
          primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_424 hn]
        simp
      have e2 : primeDef_38 p n (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) (X w ^ (3 * H))) =
          IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_424 hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) b, map_mul
          (primeDef_38 p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (matrix_linear_le_of_submodule_lem_62 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (matrix_linear_mem_of_prime_lem_26 (witt_subspace_mem_lem_32 (matrix_linear_mem_of_mvpoly_poly_lem_204 hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine artin_galois_mem_lem_1048 (h_zmod_eq_hyp_14 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine artin_galois_mem_lem_1048 (h_zmod_eq_hyp_14 τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_le_hyp_8702 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 1 0)) ^
          IsMvpolyPolyPropPred134 K (3 * H) 1 0 = IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
          (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 1 1)) ^
          IsMvpolyPolyPropPred134 K (3 * H) 1 1 = IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show IsPolynomialRingsExistsPred102 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end ExplicitBounds.RothTheorem
