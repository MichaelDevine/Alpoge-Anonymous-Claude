import Proofs.WittSubspace.WittSubspaceNs696Prime104
import Proofs.ArtinGalois.WittSubspaceFieldNsWittMatrix28
import Proofs.WittSubspace.WittSubspaceNs696DegreesSuppSumMem
import Proofs.WittSubspace.WittSubspaceNs696WittSumMem622
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section core_arithmetic_eq_lem_6186
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem supp_sum_mem_lem_24 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem submodule_le_lem_252 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem witt_subspace_mem_lem_468 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hγ

theorem sum_prod_mem_lem_50 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (e : σ → ℕ)
    (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K ω (β v)) : ∏ v ∈ s,
        f v ^ e v ∈ IsSubmoduleAbsLePred p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submodule_le_lem_252 (p := p) (K := K) (dep := dep) ω
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem witt_subspace_mem_of_coeff_lem_2 {ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K W γ) : ev K dep z Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_468 ?_ (sum_prod_mem_lem_50 ω a.support _ a
    (fun v => W v.1.1 * val_iff_lem_160 p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← supp_sum_mem_lem_24]
  exact supp_iff_lem_50.1 hQ a ha

theorem witt_subspace_mem_of_supp_coeff_lem {ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_468 ?_ (sum_prod_mem_lem_50 ω a.support _ a
    (fun v => W v.1.1 * val_iff_lem_160 p v) fun v core_arithmetic_eq_lem_15176 => hz v.1.1 (hS a ha v core_arithmetic_eq_lem_15176) v.1.2 v.2))
  rw [← supp_sum_mem_lem_24]
  exact supp_iff_lem_50.1 hQ a ha

theorem witt_subspace_eq_of_supp_lem_28 (ω : ι → ℝ) (W : ℝ) (a : CombinatoricsGraphNs4 dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    deg_ne_lem p ω a = W * deg_ne_lem p 1 a := by
  rw [supp_sum_mem_lem_24, supp_sum_mem_lem_24, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176, Pi.one_apply]; ring

theorem artin_galois_mem_lem_1048 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).le

end core_arithmetic_eq_lem_6186

section matrix_linear_le_lem_2140
variable (N q d t u : ℕ)

theorem witt_subspace_le_lem_120 : coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t = d * ((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t + coreArithmeticDef_2268 N q d t) := by
  unfold coreArithmeticDef_430 coreArithmeticDef_1994; ring

theorem witt_subspace_le_lem_528 {d : ℕ} (hd : 1 ≤ d) : 1 ≤ coreArithmeticDef_430 N q d t := by
  unfold coreArithmeticDef_430
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((coreArithmeticDef_1244 N q t + 1) * N * (kappa9 N q t + kappa8 N q)))

theorem witt_subspace_le_lem_318 : 4 + 4 * d * N ≤ coreArithmeticDef_2268 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have hN : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold coreArithmeticDef_2268 kappa11
  nlinarith [Nat.zero_le ((4 * coreArithmeticDef_1244 N q t + 4) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1))]

theorem witt_subspace_le_lem_1140 : coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + 1 ≤ artinGaloisDef_1394 N q d t := by
  unfold artinGaloisDef_1394
  set S := coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + coreArithmeticDef_1526 N q t + coreArithmeticDef_166 N q t + 4
  calc coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem witt_subspace_le_lem_1020 : (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤ polynomialRingsDef_92 N q d t u := by
  have key : ∀ S : ℕ, coreArithmeticDef_1244 N q t + 1 ≤ S → coreArithmeticDef_1994 N q d t ≤ S → (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold polynomialRingsDef_92
  exact key _ (by omega) (by omega)

theorem witt_subspace_le_lem_570 : 1 ≤ polynomialRingsDef_92 N q d t u := by
  unfold polynomialRingsDef_92
  exact Nat.one_le_pow _ _ (by omega)

theorem witt_subspace_eq_lem_2122 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    IsAbsLePred74 N q d t u h' 0 / d = (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + kappa11 N q d t + 1) * coreArithmeticDef_2268 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [IsAbsLePred74]
  field_simp
end matrix_linear_le_lem_2140

section h_step_hyp_40444
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_le_lem_122 {M M' M'' : Submodule K (CoreArithmeticNs16 K dep)} (h : M' ≤ M'') : M * M' ≤
    M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem witt_subspace_mem_of_submodule_lem_10 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : ℝ} {F G : CoreArithmeticNs16 K dep}
    (hF : F ∈ M * IsSubmoduleAbsLePred p dep K 1 x)
    (hG : G ∈ IsSubmoduleAbsLePred p dep K 1 y) : G * F ∈ M * IsSubmoduleAbsLePred p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (witt_subspace_mem_lem_190 hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem witt_subspace_mem_of_submodule_lem_8 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : ℝ} (hxy : x ≤ y) {F : CoreArithmeticNs16 K dep}
    (hF : F ∈ M * IsSubmoduleAbsLePred p dep K 1 x) : F ∈ M * IsSubmoduleAbsLePred p dep K 1 y :=
  submodule_le_lem_122 (fun _ h => witt_subspace_mem_lem_468 hxy h) hF

theorem witt_subspace_mem_of_submodule_lem_42 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y F : CoreArithmeticNs16 K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ IsSubmoduleAbsLePred p dep K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c) (hF : F ∈ IsSubmoduleAbsLePred p dep K 1 c')
    (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * IsSubmoduleAbsLePred p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (witt_subspace_mem_lem_190 (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine witt_subspace_mem_lem_468 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx a) (abs_mem_lem_232 hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) =
        T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end h_step_hyp_40444

section objects
variable (p) (N q d t : ℕ)

abbrev WittSubspaceStruct62 : Type := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1

abbrev WittSubspaceStruct168 : Type := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1

def wittDef_68 (l : MatrixLinearNs966 N q d × Fin d) : ConvexMeasureNs106 fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def wittDef_74 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin (N + 1)) (WittSubspaceStruct62 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (WittSubspaceStruct62 p N q d t))
    (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) fun k =>
      ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* WittSubspaceStruct62 p N q d t) (a b) *
        threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.n ρ k b, i)

def wittDef_56 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin (N + 1)) (WittSubspaceStruct168 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (WittSubspaceStruct168 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* WittSubspaceStruct168 p N q d t) (-a b) *
      threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i)

variable {R : Type} [CommRing R]

def wittMatrixDef_36 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1 :=
  ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N)
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N (wittMatrixWittDef_2 p N q d σ B i f)) P)

def wittMatrixDef_24 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) : ArtinGaloisNs1088 p (Fin (N + 1)) (WittSubspaceStruct62 p N q d t) :=
  ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
    (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))).toRingHom (wittDef_56 p N q d t i ρ a)

def coreArithmeticDef_2824 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) :
    WittSubspaceStruct62 p N q d t :=
  ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ) P)).support with deg_ne_lem p 1 I < 1,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_74 p N q d t i ρ a)
        (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ) P)) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem witt_eq_lem_68 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (wittTeichmullerCoeffDef_2 p n y) = wittTeichmullerCoeffDef_2 p n (WittVector.map f y) := by
  simp only [wittTeichmullerCoeffDef_2, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem witt_eq_lem_166 {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittTeichmullerCoeffDef_2 p k y) = WittVector.truncate n (wittTeichmullerCoeffDef_2 p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (WittSubspaceNs882.witt_coeff_iff_lem_8.1 h) 0 hn
  simp only [wittTeichmullerCoeffDef_2, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem witt_teichmuller_coeff_eq_lem_6 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittTeichmullerCoeffDef_2 p n y * y) =
        WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [mul_comm (wittTeichmullerCoeffDef_2 p n y) y, map_pow]
  exact witt_teichmuller_coeff_eq_zero_lem_8 p S n y j hj

theorem witt_eq_lem_88 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : ArtinGaloisNs1088 p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map
        (ev K (fun _ : ι => n) z : CoreArithmeticNs16 K (fun _ : ι => n) →+* S)
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  witt_eq_lem_228 (dep := fun _ : ι => n) (K := K) z l

theorem witt_eq_lem_86 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : ArtinGaloisNs1088 p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* S)
        (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem coeff_eq_lem_960 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 =
        X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem witt_subspace_eq_of_witt_matrix_lem_22 {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1) ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i) =
      threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.n ρ k b, i) - threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) *
        ∑ j, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* WittSubspaceStruct62 p N q d t) (σ i (B (val_fld_3768 ρ) k j)) *
          threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b j, i) := by
  simp only [wittMatrixDef_28, mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, monoDef_8, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section h_step_hyp_49776
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem witt_subspace_prop_of_witt_matrix_lem_12 (hF : IsWittMatrixDetNeZeroPred4) (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (diff_det_eq_of_matrix_lem_6 : (σ i (B (val_fld_3768 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (z : ArtinGaloisNs1088 p (Fin N) S) (x : S),
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) z P) :
    X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ ((coreArithmeticDef_1244 N q t + 1) * W) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1)
        (wittDef_74 p N q d t i ρ a + wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a)
        (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ) P) := by
  classical
  set z := wittDef_74 p N q d t i ρ a + wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ a with hz
  set ε : WittVector p (WittSubspaceStruct62 p N q d t) := threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i) with hε
  set x := wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a with hx
  set MatrixLinearNs540 : Matrix (Fin N) (Fin N) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := (B (val_fld_3768 ρ)).map (σ i) with val_fld_3706
  have hdet' : MatrixLinearNs540.det.coeff 0 ≠ 0 := by
    rw [val_fld_3706, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact diff_det_eq_of_matrix_lem_6
  set w : ArtinGaloisNs1088 p (Fin N) (WittSubspaceStruct62 p N q d t) := fun j => wittTeichmullerCoeffDef_2 p (coreArithmeticDef_1244 N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) := coeff_eq_lem_960 (coreArithmeticDef_1244 N q t) _
  have h1 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => (coreArithmeticDef_1244 N q t + 1)) w P =
      X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ ((coreArithmeticDef_1244 N q t + 1) * W) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P := by
    have e1 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => (coreArithmeticDef_1244 N q t + 1)) w =
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => WittVector.teichmuller p
            (X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ (coreArithmeticDef_1244 N q t + 1)) * x j) := by
      refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun j => ?_
      show WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (wittTeichmullerCoeffDef_2 p (coreArithmeticDef_1244 N q t + 1) ε * ε * x j) =
          WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, witt_teichmuller_coeff_eq_lem_6, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N MatrixLinearNs540 hdet' (WittSubspaceStruct62 p N q d t) w P
  have h_step_hyp_21172 : z 0 = ε := by
    simp [hz, wittDef_74, wittMatrixDef_24, wittDef_56, ArtinGaloisNs1088.map, hε]
  have matrix_linear_eq_lem_8390 : ∀ k : Fin N, WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (z k.succ) =
      WittVector.truncate (coreArithmeticDef_1244 N q t + 1)
      (∑ b, WittVector.map (C : (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittSubspaceStruct62 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittSubspaceStruct62 p N q d t) (σ i (B (val_fld_3768 ρ) k j)) *
          threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittSubspaceStruct62 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittSubspaceStruct62 p N q d t)
            (σ i (B (val_fld_3768 ρ) k j)) * threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b j, i)) =
        ∑ b, WittVector.map (C : (MatrixLinearNs370.AlgClosureLoc6 p) →+* WittSubspaceStruct62 p N q d t) (a b) * threeSiteGhzOrWittVar p _
            (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceStruct62 p N q d t)) (-a b) *
          wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)
              ((.inl (ρ, k, b) : MatrixLinearStruct120 N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [witt_subspace_eq_of_witt_matrix_lem_22, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, wittDef_74, wittMatrixDef_24, wittDef_56, ArtinGaloisNs1088.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, witt_eq_lem_86, witt_eq_lem_88]
  have h3 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => (coreArithmeticDef_1244 N q t + 1))
      (ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => (coreArithmeticDef_1244 N q t + 1)) z :
          (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1) →+* WittSubspaceStruct62 p N q d t)
      (primeDef_104 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N)) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun k => ∑ j, WittVector.map
          (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceStruct62 p N q d t)) (MatrixLinearNs540 k j) * w j) := by
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun k => ?_
    show WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (WittVector.map
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => (coreArithmeticDef_1244 N q t + 1)) z :
            (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1) →+* WittSubspaceStruct62 p N q d t)
      (wittTeichmullerCoeffDef_2 p (coreArithmeticDef_1244 N q t + 1) (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) 0) * threeSiteGhzOrWittVar p _
          (MatrixLinearNs370.AlgClosureLoc6 p) k.succ)) = _
    rw [map_mul, witt_eq_lem_68, map_mul, witt_eq_lem_166 (Nat.succ_pos _)
        (witt_eq_lem_88 (coreArithmeticDef_1244 N q t + 1) z 0),
      witt_eq_lem_88 (coreArithmeticDef_1244 N q t + 1) z k.succ, h_step_hyp_21172, matrix_linear_eq_lem_8390 k, ← map_mul]
    refine congrArg (WittVector.truncate (coreArithmeticDef_1244 N q t + 1)) ?_
    simp only [hw, hx, wittDef_112, val_fld_3706, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [wittMatrixDef_36, witt_eq_lem_238, h3, show wittMatrixWittDef_2 p N q d σ B i (val_fld_3768 ρ) = MatrixLinearNs540⁻¹ from rfl, h2, h1]
end h_step_hyp_49776

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
