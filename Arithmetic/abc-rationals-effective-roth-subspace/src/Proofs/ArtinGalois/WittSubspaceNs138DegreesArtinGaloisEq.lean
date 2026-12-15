import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem artin_galois_eq_lem_7762 (ω : ι → ℝ) (a b : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω (a + b) = deg_ne_lem p ω a + deg_ne_lem p ω b
    := by
  simp [deg_ne_lem, map_add]

private theorem witt_subspace_mem_lem_32 {ω : ι → ℝ} {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x
    ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans h

private theorem artin_galois_mem_lem_258 {ω : ι → ℝ} {x y : ℝ} {P Q : CoreArithmeticNs16 K dep} (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x)
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω y) : P * Q ∈ IsSubmoduleAbsLePred p dep K ω (x + y) := by
  classical
  rw [supp_iff_lem_50] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [artin_galois_eq_lem_7762]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem witt_subspace_mem_lem_580 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  rw [supp_iff_lem_50]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [deg_ne_lem]

private theorem artin_galois_mem_lem_1154 {ω : ι → ℝ} {x : ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ IsSubmoduleAbsLePred p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ IsSubmoduleAbsLePred p dep K ω (k * x) := by
  induction k with
  | zero => simpa using witt_subspace_mem_lem_580 ω
  | succ k ih =>
    rw [pow_succ]
    have h := artin_galois_mem_lem_258 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem artin_galois_mem_lem_400 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω (ω v.1.1 *
    val_iff_lem_160 p v) := by
  rw [supp_iff_lem_50]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem artin_galois_le_lem_3204 (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p (1 : ι → ℝ) a := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, val_iff_lem_160]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem witt_subspace_le_lem_598 (hG : WittSubspaceNs1180 a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = coreArithmeticDef_1626 a x := rfl
    _ ≤ G x := hG.2 x

private theorem artin_galois_le_lem_2576 (hG : WittSubspaceNs1180 a G) {u v z : ℕ} (hu : u ≤ z) (core_arithmetic_eq_lem_15176 : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := witt_subspace_le_lem_598 hG z
  nlinarith [Nat.mul_le_mul hu core_arithmetic_eq_lem_15176]

private theorem combinatorics_graph_le_lem_1586 (hG : WittSubspaceNs1180 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have core_arithmetic_exists_lem_630 : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := witt_subspace_le_lem_598 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (core_arithmetic_exists_lem_630 _ _)

private theorem artin_galois_le_lem_512 (hG : WittSubspaceNs1180 a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_422 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (AlgClosureLoc6 p)} (hc :
    IsMvpolyPolyPropPred66 I c)
    (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] :
    IsMvpolyPolyPropPred66 I fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (AlgClosureLoc6 p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section h_step_hyp_17200
variable {a : ℕ} {G : ℕ → ℕ}

private theorem artin_galois_le_lem_854 (hG : WittSubspaceNs1180 a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = coreArithmeticDef_1626 a x := rfl
    _ ≤ G x := hG.2 x

private theorem abelian_heights_le_lem_4 (hG : WittSubspaceNs1180 a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (combinatorics_graph_le_lem_1586 hG hij le_rfl)

private theorem artin_galois_le_lem_3310 (hG : WittSubspaceNs1180 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (core_arithmetic_eq_lem_15176 : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := artin_galois_le_lem_2576 hG hu core_arithmetic_eq_lem_15176
  rw [Function.iterate_succ_apply']
  omega

private theorem artin_galois_le_lem_1806 (hG : WittSubspaceNs1180 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (core_arithmetic_eq_lem_15176 : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := artin_galois_le_lem_2576 hG hu core_arithmetic_eq_lem_15176
  rw [Function.iterate_succ_apply']
  omega

private theorem mvpoly_poly_le_lem_252 (hG : WittSubspaceNs1180 a G) (i x : ℕ) : x ≤ G^[i] x :=
  combinatorics_graph_le_lem_1586 hG (Nat.zero_le i) le_rfl

end h_step_hyp_17200

section IsArtinGaloisExistsPred90
variable {γ Φ : Type} {s : ℕ}

private theorem artin_galois_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_356 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => artin_galois_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_312 [Fintype γ] [Fintype Φ] {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : CoreArithmeticModelNs g 𝓜 I) (h : g ≤ g') : CoreArithmeticModelNs g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, artin_galois_prop_of_mvpoly_poly_lem_190 h hV.2.2.2.1, artin_galois_prop_of_mvpoly_poly_lem_356 h hV.2.2.2.2.1,
    fun f => artin_galois_prop_of_mvpoly_poly_lem_356 h (hV.2.2.2.2.2.1 f), fun β => artin_galois_prop_of_mvpoly_poly_lem_190 h (hV.2.2.2.2.2.2
        β)⟩

private theorem tot_deg_le_of_mvpoly_poly_lem_180 {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end IsArtinGaloisExistsPred90

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (AlgClosureLoc6 p)}

private def primeDef_154 {ι : Type} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem artin_galois_mem_lem_48 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (primeDef_154 hn l) : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n ι) ∈ IsSubmoduleAbsLePred p
        (fun _ : ι => n) (AlgClosureLoc6 p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := artin_galois_mem_lem_400 (p := p) (K := AlgClosureLoc6 p) (1 : ι → ℝ) (primeDef_154 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, val_iff_lem_160, primeDef_154, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem coeff_eq_of_witt_prime_lem_8 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem artin_galois_prop_lem_1142 {b D k k' : ℕ} {P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ} (hP :
    AbelianHeightsNs520 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : AbelianHeightsNs520 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, core_arithmetic_eq_lem_15176⟩ := hP f
  ⟨R, witt_subspace_mem_lem_32 hR (by exact_mod_cast hk), core_arithmetic_eq_lem_15176⟩

private theorem artin_galois_eq_lem_2836 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem artin_galois_prop_lem_2152 (hn : 0 < n) (hH : IsMvpolyPolyPropPred122 𝓜 I) (hc :
    IsMvpolyPolyPropPred66 I c) {b D
    k : ℕ}
    {P : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ} (hP : AbelianHeightsNs520 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    AbelianHeightsNs520 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (primeDef_154 hn a₁) - X (primeDef_154 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, h_supp_mem_hyp_58⟩ := hP f
  have polynomial_rings_eq_lem_774 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h_le_hyp_134 : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r polynomial_rings_eq_lem_774)
  let Z : Option Φ → WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (ζ ⊕ Option Φ) :=
      fun o => X (primeDef_154 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => artin_galois_mem_lem_48 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := artin_galois_mem_lem_258 hR (artin_galois_mem_lem_258 (artin_galois_mem_lem_1154 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (artin_galois_mem_lem_1154 (hw none) (r * p ^ (n - 1) - i)))
    refine witt_subspace_mem_lem_32 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub h_le_hyp_134]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u matrix_linear_exists_lem_288
    have hinv := (hH _ _ T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 hc S) matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' h_le_hyp_134).symm⟩
    rw [map_mul, map_pow, map_sub, h_supp_mem_hyp_58 S T Θ v u matrix_linear_exists_lem_288, hN, Nat.add_sub_cancel_left]
    simp only [mvpolyPolyDef_66, WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittPrimeDef_16, WittVector.mul_coeff_zero,
        coeff_eq_of_witt_prime_lem_8, Z,
      map_mul, map_pow, map_sub, ideal_eq_lem_354]
    simp only [primeDef_154, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact artin_galois_eq_lem_2836 _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def mvpolyPolyWittDef_4 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (c : γ → WittVector p (AlgClosureLoc6 p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (AlgClosureLoc6 p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem tot_deg_le_of_witt_lem (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (c : γ → WittVector p (AlgClosureLoc6
    p)) (q : ℕ) :
    (mvpolyPolyWittDef_4 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  tot_deg_le_of_mvpoly_poly_lem_180 _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem coeff_eq_of_mvpoly_poly_lem_162 (hn : 0 < n) {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (AlgClosureLoc6 p)) :
    ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) (AlgClosureLoc6 p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T).comp (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) (AlgClosureLoc6 p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (threeSiteGhzOrWittVar p (fun _ : Fin s => n) (AlgClosureLoc6 p) l).coeff 0 = X (primeDef_154 hn l) := by
      simp [threeSiteGhzOrWittVar, hn, primeDef_154]
    rw [hu, ideal_eq_lem_354]
    rfl
  exact DFunLike.congr_fun this h

private theorem witt_coeff_eq_lem_30 (hn : 0 < n) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (c : γ → WittVector
    p (AlgClosureLoc6 p)) {S
    : Type}
    [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p] (T : ArtinGaloisNs1088 p (Fin s) S) :
    ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) (AlgClosureLoc6 p) (mvpolyPolyWittDef_4 𝓜 c (p ^ (n - 1))))
        =
      (mvpolyPolyDef_56
          (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [coeff_eq_of_mvpoly_poly_lem_162 hn, mvpolyPolyWittDef_4]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [mvpolyPolyDef_56, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [mvpolyPolyDef_56, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section WittSubspaceWeightNs6
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s
    Φ Unit}
  {𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (AlgClosureLoc6 p)}

omit [Fact p.Prime] in
private theorem artin_galois_le_lem_204 {J : CombinatoricsGraphNs4 fun _ : Fin s => n}
    {q : (CombinatoricsGraphNs4 fun _ : Fin s => n) × (CombinatoricsGraphNs4 fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : deg_ne_lem p 1 q.1 ≤ deg_ne_lem p 1 J ∧ deg_ne_lem p 1 q.2 ≤ deg_ne_lem p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, artin_galois_eq_lem_7762]
  exact ⟨le_add_of_nonneg_right (artin_galois_le_lem_3204 _), le_add_of_nonneg_left (artin_galois_le_lem_3204 _)⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_54 {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n (Fin
    s))
    (P : Y → WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ) (h : MvPolynomial (Fin s) (AlgClosureLoc6 p)) (h0 : h ≠ 0) (IsPolyCoeffNatDegLePred6
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ IsSubmoduleAbsLePred p _ _ 1 e) (hP : ∀ y, AbelianHeightsNs520 𝓜 𝒞 p n c b D e (P y))
    (zmodDef_48 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] T Θ (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v
        →
      ev (AlgClosureLoc6 p) _ T (IsPolynomialRingsExistsPred102 p (fun _ : Fin s => n) _ h) = ∑ y, ev (AlgClosureLoc6 p) _ T (A y) * ev (AlgClosureLoc6 p) _ v (P
          y)) :
    IsMvpolyPolyTotDegExistsPred4 𝓜 𝒞 p n c b D e := by
  let zmodDef_270 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (zmodDef_270.symm i), fun i => P (zmodDef_270.symm i), h, h0, IsPolyCoeffNatDegLePred6,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v matrix_linear_exists_lem_288
  rw [zmodDef_48 S T Θ v matrix_linear_exists_lem_288]
  exact (Equiv.sum_comp zmodDef_270.symm fun y => ev (AlgClosureLoc6 p) _ T (A y) * ev (AlgClosureLoc6 p) _ v (P y)).symm

end WittSubspaceWeightNs6

theorem artin_galois_eq_lem_5184 : IsWittSubspaceEqPred706 := by
  intro h_step_hyp_19804 a G G' h_step_hyp_55878 hJC h_le_hyp_5780 hST h_step_hyp_12922 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := h_step_hyp_55878.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', h_le_hyp_942⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := artin_galois_le_lem_854 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have core_arithmetic_eq_lem_23628 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h_dvd_hyp_98 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have h_le_hyp_15136 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := witt_subspace_le_lem_598 hG g
    have := abelian_heights_le_lem_4 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := artin_galois_le_lem_3310 hG hg2 h_le_hyp_15136
    have h_eq_hyp_32 := abelian_heights_le_lem_4 hG h (by norm_num : 2 + 1 ≤ 9)
    have := h_step_hyp_55878.2 g
    omega
  intro b p _ hp c hc h_step_hyp_45194
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have polynomial_rings_eq_lem_496 : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := artin_galois_le_lem_2576 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have h_step_hyp_39806 : G (b * g + 2 * g) ≤ G^[2] (g + b) := artin_galois_le_lem_512 hG hg₁
  have h_le_hyp_3524 : D' ≤ G^[2] (g + b) := h_le_hyp_15136.trans (combinatorics_graph_le_lem_1586 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := artin_galois_le_lem_3310 hG h_step_hyp_39806 h_le_hyp_3524
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (mvpoly_poly_le_lem_252 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (h_step_hyp_55878.2 _)
  obtain ⟨P, hPdeg, h_step_hyp_14566, h_step_hyp_55824⟩ := h_step_hyp_19804 γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc h_step_hyp_45194
  have h_le_hyp_9780 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, h_nat_deg_le_hyp_108, P', h_tot_deg_le_hyp_20, val_fld_4070, h_eq_zero_hyp_4⟩ :=
    h_le_hyp_5780 γ Φ s 𝓜 I n (b * g + 2 * g) (artin_galois_prop_of_mvpoly_poly_lem_312 hV h_le_hyp_9780) hn (by omega) p c hc P hPdeg h_step_hyp_14566
  obtain ⟨e₁, he₁, h_step_hyp_41886⟩ := h_step_hyp_12922 s n (G (b * g + 2 * g)) (by omega) hn
  have h_le_hyp_14654 : e₁ ≤ G^[3] (g + b) := he₁.trans (artin_galois_le_lem_512 hG h_step_hyp_39806)
  have hpe : e₁ < p := (hfin _ (abelian_heights_le_lem_4 hG h_le_hyp_14654 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, infPlaceFinPlaceDiscrDef, h_step_hyp_48972, h_step_hyp_40868, h_mem_hyp_3576⟩ := h_step_hyp_41886 p hpe (AlgClosureLoc6 p) N val_fld_4070 h_nat_deg_le_hyp_108
  obtain ⟨Δ, hΔ⟩ := h_le_hyp_942 p c hc
  have h_le_hyp_8822 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := witt_subspace_le_lem_598 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, h_step_hyp_32340⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (artin_galois_prop_of_mvpoly_poly_lem_312 hV h_le_hyp_8822) hn (by
      omega)
  choose! B h_step_hyp_20692 h_step_hyp_39752 using h_step_hyp_32340 p c hc
  have h_step_hyp_10822 : E ≤ G^[4] (g + b) := hE.trans (artin_galois_le_lem_512 hG hg₂)
  have h_nat_deg_le_hyp_114 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let MatrixLinearNs2294 : WittSubspaceNs940.WittMvpolyPolyStruct12 (AlgClosureLoc6 p) n Φ := X (primeDef_154 hn a₁) - X (primeDef_154 hn a₂)
  by_cases hδ : mvpolyPolyWittDef_4 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
    exfalso
    have hu : IsUnit ((mvpolyPolyDef_56
        (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (matrix_linear_exists_lem_288.1.map WittVector.constantCoeff).pow _
    rw [← witt_coeff_eq_lem_30 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine artin_galois_prop_of_mvpoly_poly_lem_54 (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * MatrixLinearNs2294
          ^ (y.2.2 : ℕ))
    (h * mvpolyPolyWittDef_4 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero infPlaceFinPlaceDiscrDef (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add h_step_hyp_48972 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((tot_deg_le_of_witt_lem 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := artin_galois_le_lem_1806 hG h_step_hyp_10822 (hgx 4)
    have core_arithmetic_eq_lem_23628 := artin_galois_le_lem_3310 hG (abelian_heights_le_lem_4 hG h_le_hyp_14654 (by norm_num : 3 ≤ 5)) h5
    exact abelian_heights_le_lem_4 hG core_arithmetic_eq_lem_23628 (by norm_num)
  ·
    intro y
    have hq := artin_galois_le_lem_204 (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (h_mem_hyp_3576 y.1).1)).1 _ P' h_tot_deg_le_hyp_20
    refine witt_subspace_mem_lem_32 (artin_galois_mem_lem_258 (h_mem_hyp_3576 y.1).2 (h_step_hyp_20692 _ hmem y.2.2)) ?_
    have h4 := artin_galois_le_lem_512 hG hg₂
    have h5 := artin_galois_le_lem_3310 hG (abelian_heights_le_lem_4 hG h_le_hyp_14654 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (abelian_heights_le_lem_4 hG h5 (by norm_num))
  ·
    intro y
    have hq := artin_galois_le_lem_204 (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (h_mem_hyp_3576 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P h_step_hyp_55824
    have h2 := artin_galois_prop_lem_2152 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans h_nat_deg_le_hyp_114)
    refine artin_galois_prop_lem_1142 h2 (hfin _ ?_)
    have h3 := artin_galois_le_lem_3310 hG (abelian_heights_le_lem_4 hG hg₁ (by norm_num : 1 ≤ 2)) h_le_hyp_3524
    have h4 := artin_galois_le_lem_3310 hG h3 (hgx 3)
    exact abelian_heights_le_lem_4 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
    have h_ne_zero_hyp_1552 : Θ.coeff 0 = ev (AlgClosureLoc6 p) _ v MatrixLinearNs2294 := by
      have hd := (hΘ (WittVector p S) _ T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 hc S) matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2).1
      rw [← hd, map_sub, ideal_eq_lem_354, ideal_eq_lem_354]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, witt_coeff_eq_lem_30 hn 𝓜 c T, h_step_hyp_40868, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (h_mem_hyp_3576 i).1).2.2 N P P' h_eq_zero_hyp_4 S T Θ v matrix_linear_exists_lem_288, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := artin_galois_le_lem_204 (p := p) q.2
    have h_step_hyp_31994 := h_step_hyp_39752 _ ((hΔ _ (hq.2.trans (h_mem_hyp_3576 i).1)).1 _ P' h_tot_deg_le_hyp_20) S T Θ v matrix_linear_exists_lem_288
    calc _ = ev (AlgClosureLoc6 p) _ T (A i) * ev (AlgClosureLoc6 p) _ v (Δ q.1.1 P) *
          ((mvpolyPolyDef_56
              (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (AlgClosureLoc6 p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [h_step_hyp_31994, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, h_ne_zero_hyp_1552]
          ring

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
