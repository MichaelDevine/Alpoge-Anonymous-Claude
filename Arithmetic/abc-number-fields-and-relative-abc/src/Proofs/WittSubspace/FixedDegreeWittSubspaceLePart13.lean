import Proofs.WittSubspace.FixedDegreeWittSubmoduleWittPart2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleLe70

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6 wittSubspaceDef_682)
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs (wittCoeffDef_4 coeff_eq_of_witt_lem_56 witt_eq_of_mvpoly_lem_66 artin_galois_eq_lem_1330 witt_subspace_mem_lem_182)
open Arithmetic2.V.EffectiveForm (Bounded2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
open Arithmetic2.AllDegreesForm

private lemma witt_subspace_le_lem_1046 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have h_le_hyp_14880 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_norm_lt_hyp_22 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have h_le_hyp_11598 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, h_le_hyp_11598, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ h_norm_lt_hyp_22
    _ = (g + 2) ^ 12 := by ring

private lemma witt_subspace_prop_of_sum_prod_lem {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den h_step_hyp_24916 zmodDef_250 IsAbsPropPred30 : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (h_coeff_hyp_8 : den * h_step_hyp_24916 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (coreArithmeticDef_2274 : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : zmodDef_250 = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : IsAbsPropPred30 = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = zmodDef_250 * (cof * x0 ^ A * h_step_hyp_24916) + ∑ f, π f * (cof * x0 ^ A * h_step_hyp_24916 * M * y f * n1 f ^ A * d * v f) ∧
      zmodDef_250 - U * IsAbsPropPred30 =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have h_prod_eq_hyp_14 : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have h_step_hyp_15080 : ∑ f, π f * (cof * x0 ^ A * h_step_hyp_24916 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * h_step_hyp_24916 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have h_sum_hyp_280 : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h_step_hyp_15080, h_sum_hyp_280]
  simp only [mul_assoc] at hsy hsg coreArithmeticDef_2274 hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * h_step_hyp_24916))) * hP - cof * (x0 ^ A * (h_step_hyp_24916 * M)) * hsy +
      q * (cof * (x0 ^ A * (h_step_hyp_24916 * M))) * h2 + q * h_step_hyp_24916 * (∏ f, v f) * coreArithmeticDef_2274 -
      q * (∏ f, b f) * (∏ f, v f) * h_coeff_hyp_8 - q * h_prod_eq_hyp_14
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section matrix_linear_eq_zero_of_matrix_sum_lem
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma witt_subspace_mem_of_witt_lem_24 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n y c w) :
    wittCoeffDef_4 p n S w ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y c := by
  have h := CombinatoricsGraphNs30.witt_subspace_eq_of_witt_abs_lem p (AlgClosureLoc6 p) n y (hw 0 hn) (p ^ (n - 1))
  rw [coeff_eq_of_witt_lem_56]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma witt_mem_lem_2 (w : WittVector p (AlgClosureLoc6 p)) :
    wittCoeffDef_4 p n S (WittVector.map (algebraMap (AlgClosureLoc6 p) S) w) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y 0 := by
  rw [coeff_eq_of_witt_lem_56, WittVector.map_coeff, ← map_pow]
  exact CombinatoricsGraphNs30.supp_coeff_mem_lem_12 p (AlgClosureLoc6 p) n y _

omit [Algebra (AlgClosureLoc6 p) S] in
private lemma witt_subspace_eq_of_witt_mvpoly_lem_12 {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    wittCoeffDef_4 p n S (abelianHeightsDef_36 c z F) = eval₂ (Int.castRingHom S)
        (fun a => wittCoeffDef_4 p n S (Sum.elim c z a)) F := by
  rw [abelianHeightsDef_36, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma witt_subspace_mem_of_mvpoly_poly_lem_68 {σ : Type} (v : σ → S) (core_arithmetic_eq_lem_15176 : ∀ a, v a ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (AlgClosureLoc6 p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine CombinatoricsGraphNs30.witt_subspace_mem_of_mvpoly_poly_lem_66 p (AlgClosureLoc6 p) n y v (fun _ => 1) core_arithmetic_eq_lem_15176 _ fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast IsPolyCoeffNatDegLePred6

omit [CharP S p] in
private lemma card_prod_mem_lem_12 {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y c) :
    ∏ a ∈ s, f a ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CombinatoricsGraphNs30.witt_subspace_mem_lem_490 p (AlgClosureLoc6 p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert CombinatoricsGraphNs30.witt_subspace_mem_lem_228 p (AlgClosureLoc6 p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end matrix_linear_eq_zero_of_matrix_sum_lem

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem witt_subspace_prop_of_prime_lem_36 (val_fld_5316 : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, CoreArithmeticNs3336 (𝒜.SchemesCurvesNs32 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittSubspaceNs46 p) (c : γ → WittSubspaceNs46 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
    (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S) (E : WittVector p S)
    (hE : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) (specialize c' (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl)
      (specialize c' (rename (mvpolyPolyDerivDef_2 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (mvpolyPolyDerivDef_2 j) (den j))))
    (t : ι → WittVector p S) (CombinatoricsGraphNs948 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (h_le_hyp_2940 : abelianHeightsDef_36 (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)) t 𝒜.D * CombinatoricsGraphNs948 = 1)
    (hDs : CombinatoricsGraphNs30.ArtinGaloisNs544 p (AlgClosureLoc6 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (abelianHeightsDef_36 (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)) t 𝒜.D))
    (h_val_hyp_2 : ∀ j f, ∃ v ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (abelianHeightsDef_36 (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (h_submodule_hyp_36 : Submodule (AlgClosureLoc6 p) S)
    (hq : ∀ f, q ∈ Submodule.span (AlgClosureLoc6 p)
        {(CombinatoricsGraphNs948 * abelianHeightsDef_36 (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n
          (fun i => CombinatoricsGraphNs948 * abelianHeightsDef_36 (fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)) t (𝒜.z j f i))
              k ⊔ h_submodule_hyp_36) :
    ∃ P R : MatrixLinearNs166 (AlgClosureLoc6 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ),
      P ∈ IsSubmoduleAbsLePred p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ IsSubmoduleAbsLePred p _ _ 1 k' ∧
      R ∈ IsSubmoduleAbsLePred p _ _ 1 k' ∧
      q ∈ Submodule.span (AlgClosureLoc6 p) {ev (AlgClosureLoc6 p) _ x P} * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        h_submodule_hyp_36 * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (AlgClosureLoc6 p) _ x (P - coeffDef_60 p (AlgClosureLoc6 p) n (.inr (j, .inr 0)) * R) ∈
        h_submodule_hyp_36 * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have h_mem_hyp_1054 : ∀ a, WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' (some a)) =
      WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' none) * WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c a)
  let h_witt_hyp : μ → WittSubspaceNs64 ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ),
      wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (x ∘ .inl) (specialize c' (rename (mvpolyPolyDerivDef_2 i) F)) = abelianHeightsDef_36 cS (h_witt_hyp i) F := by
    intro i F
    rw [witt_eq_of_mvpoly_lem_66]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have mvpoly_poly_submodule_exists_lem_6 : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, abelianHeightsDef_36 cS (h_witt_hyp i) (den i)) * E = 1 := by
    simpa only [mvpoly_poly_submodule_exists_lem_6, map_prod, hspec] using hE
  set h_step_hyp_24916 := E * ∏ i ∈ Finset.univ.erase j, abelianHeightsDef_36 cS (h_witt_hyp i) (den i) with h_step_hyp_17784
  have h_coeff_hyp_8 : abelianHeightsDef_36 cS (h_witt_hyp j) (den j) * h_step_hyp_24916 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => abelianHeightsDef_36 cS (h_witt_hyp i) (den i))
      (Finset.mem_univ j)] at mvpoly_poly_tot_deg_le_lem_206
    linear_combination mvpoly_poly_tot_deg_le_lem_206
  have hw : ∀ l, x (.inr (j, l)) = h_step_hyp_24916 * abelianHeightsDef_36 cS (h_witt_hyp j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_560, mvpoly_poly_submodule_exists_lem_6, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (abelianHeightsDef_36 cS (h_witt_hyp j) (den j)) := IsUnit.of_mul_eq_one _ h_coeff_hyp_8
  have h_le_hyp_9414 : ∀ l, abelianHeightsDef_36 cS (h_witt_hyp j) (den j) * x (.inr (j, l)) = abelianHeightsDef_36 cS (h_witt_hyp j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination abelianHeightsDef_36 cS (h_witt_hyp j) (num j l) * h_coeff_hyp_8
  obtain ⟨-, coreArithmeticDef_2274, h_step_hyp_20072⟩ := (hP j (WittVector p S) cS (h_witt_hyp j)).2 cc t 0 h_mem_hyp_1054 (fun l => hX l)
    (by simp [WittSubspaceSystemNs.SchemesCurvesNs32, mvpolyPolyDef_1352])
  obtain ⟨hz, hM⟩ := (h_step_hyp_20072 hden (fun l => x (.inr (j, l)))).1 h_le_hyp_9414
  simp only [WittSubspaceSystemNs.SchemesCurvesNs32, mvpolyPolyDef_1352, Polynomial.eval₂_C, pow_zero, mul_one] at coreArithmeticDef_2274 hz hM
  have hR : ∀ f, ∃ IsAbsExistsPred146 ∈ IsSubmoduleAbsLePred p (fun _ : ζ => n) (AlgClosureLoc6 p) 1 k, ∃ h_step_hyp_20498 ∈ h_submodule_hyp_36,
      q = wittCoeffDef_4 p n S (CombinatoricsGraphNs948 * abelianHeightsDef_36 cc t (𝒜.β j f)) *
        ev (AlgClosureLoc6 p) _ (fun i => CombinatoricsGraphNs948 * abelianHeightsDef_36 cc t (𝒜.z j f i)) IsAbsExistsPred146 + h_step_hyp_20498 := by
    intro f
    obtain ⟨a, ha, h_step_hyp_20498, h_ideal_eq_zero_hyp, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨IsAbsExistsPred146, h_poly_hyp_88, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨IsAbsExistsPred146, h_poly_hyp_88, h_step_hyp_20498, h_ideal_eq_zero_hyp, rfl⟩
  choose R h_mem_hyp_4110 π hπ h_step_hyp_16228 using hR
  obtain ⟨P, Q, h_mem_hyp_1184, hP1, h_step_hyp_9322, zmodDef_48⟩ := witt_subspace_mem_of_prime_lem_40 val_fld_5316 p n k hn j R h_mem_hyp_4110 τ (s j) (s' j) (hτ j)
  have IsConvexMeasureExistsPred82 : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (CombinatoricsGraphNs948 * abelianHeightsDef_36 cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : abelianHeightsDef_36 cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * abelianHeightsDef_36 cc t (𝒜.z j f i) := hz f b i
    linear_combination CombinatoricsGraphNs948 * h1 - x (.inr (j, some (f, b, i))) * h_le_hyp_2940
  obtain ⟨mvpolyPolyMatrixDef_154, h_step_hyp_46874⟩ := zmodDef_48 S x (fun f i => CombinatoricsGraphNs948 * abelianHeightsDef_36 cc t (𝒜.z j f i)) IsConvexMeasureExistsPred82
  choose v core_arithmetic_eq_lem_15176 hvb using h_val_hyp_2 j
  have h_ne_zero_hyp_1932 : ∀ w : WittVector p S, injCoeffAbsDef_2 p n w = wittCoeffDef_4 p n S w := fun _ => rfl
  simp only [h_ne_zero_hyp_1932] at mvpolyPolyMatrixDef_154 h_step_hyp_46874
  have h_eq_hyp_2952 := congrArg (wittCoeffDef_4 p n S) coreArithmeticDef_2274
  have hM' := congrArg (wittCoeffDef_4 p n S) hM
  simp only [wittSubspaceDef_682, map_mul, map_pow, map_prod, map_sum, map_add] at h_eq_hyp_2952 hM'
  simp only [WittSubspaceNs64.mvpolyPolyDerivDef_4, ite_true, ite_false, Bool.false_eq_true] at h_eq_hyp_2952 hM'
  have hde : wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) * wittCoeffDef_4 p n S CombinatoricsGraphNs948 = 1 := by rw [← map_mul, h_le_hyp_2940, map_one]
  have h_step_hyp_62298 : wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (h_witt_hyp j) (den j)) * wittCoeffDef_4 p n S h_step_hyp_24916 = 1 := by
    rw [← map_mul, h_coeff_hyp_8, map_one]
  obtain ⟨artin_galois_eq_lem_6348, core_arithmetic_eq_of_matrix_lem_356⟩ := witt_subspace_prop_of_sum_prod_lem (A := n * k) (q := q) (d := wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D))
    (e := wittCoeffDef_4 p n S CombinatoricsGraphNs948) (M := wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 1)))))
    (U := wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 0))))) (mu := wittCoeffDef_4 p n S (x (.inr (j, none))))
    (cof := wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (h_witt_hyp j) (cof j))) (x0 := wittCoeffDef_4 p n S (x (.inl (.inl none))))
    (den := wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (h_witt_hyp j) (den j))) (h_step_hyp_24916 := wittCoeffDef_4 p n S h_step_hyp_24916)
    (zmodDef_250 := ev (AlgClosureLoc6 p) _ x P) (IsAbsPropPred30 := ev (AlgClosureLoc6 p) _ x Q)
    (y := fun f => wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (AlgClosureLoc6 p) _ (fun i => CombinatoricsGraphNs948 * abelianHeightsDef_36 cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb h_step_hyp_62298 (fun f => by rw [h_step_hyp_16228 f, map_mul]) h_eq_hyp_2952 hM' mvpolyPolyMatrixDef_154 h_step_hyp_46874
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, wittCoeffDef_4 p n S (x (.inl l)) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y 1 := fun l =>
    witt_subspace_mem_of_witt_lem_24 y hn (CombinatoricsGraphNs30.witt_eq_lem_216 p (AlgClosureLoc6 p) n y (some l))
  have h_le_hyp_1368 : wittCoeffDef_4 p n S E ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y 1 :=
    witt_subspace_mem_of_witt_lem_24 y hn (CombinatoricsGraphNs30.witt_eq_lem_216 p (AlgClosureLoc6 p) n y none)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ i (F : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ), F.totalDegree ≤ g →
      wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (h_witt_hyp i) F) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y g := by
    intro i F hF
    rw [witt_subspace_eq_of_witt_mvpoly_lem_12]
    refine witt_subspace_mem_of_mvpoly_poly_lem_68 y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y zero_le_one (witt_mem_lem_2 y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have h_mem_hyp_1748 : wittCoeffDef_4 p n S h_step_hyp_24916 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (1 + card μ * g) := by
    rw [h_step_hyp_17784, map_mul, map_prod]
    refine CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y ?_ (CombinatoricsGraphNs30.witt_subspace_mem_lem_228 p (AlgClosureLoc6 p) n y h_le_hyp_1368
      (card_prod_mem_lem_12 y _ _ fun i _ => matrix_linear_eq_of_mvpoly_poly_lem_444 i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, val_fld_6406, h12, h_le_hyp_11598, core_arithmetic_eq_lem_1694⟩ := 
    witt_subspace_le_lem_1046 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have h_le_hyp_4554 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have h_le_hyp_1112 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast val_fld_6406
  have matrix_linear_eq_lem_13658 : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have h_le_hyp_7636 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_le_hyp_11598
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast core_arithmetic_eq_lem_1694
  have h_le_hyp_9730 : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := CombinatoricsGraphNs30.submodule_le_lem_70 p (AlgClosureLoc6 p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y a)
    (hw : w ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y b) => CombinatoricsGraphNs30.witt_subspace_mem_lem_228 p (AlgClosureLoc6 p) n y hu hw
  have deriv_coeff_nat_deg_le_lem_6 := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    CombinatoricsGraphNs30.witt_subspace_eq_of_witt_abs_lem p (AlgClosureLoc6 p) n y (hgen l) (n * k)
  have hd : wittCoeffDef_4 p n S (abelianHeightsDef_36 cc t 𝒜.D) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((g + 2) ^ 8 : ℕ) :=
    witt_subspace_mem_of_witt_lem_24 y hn hDs
  have ho : wittCoeffDef_4 p n S (abelianHeightsDef_36 cS (h_witt_hyp j) (cof j)) * wittCoeffDef_4 p n S
      (x (.inl (.inl none))) ^ (n * k) *
      wittCoeffDef_4 p n S h_step_hyp_24916 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (matrix_linear_eq_of_mvpoly_poly_lem_444 j _ (hb j).2.1.1) (deriv_coeff_nat_deg_le_lem_6 _)) h_mem_hyp_1748)
  have h_eq_hyp_9392 : wittCoeffDef_4 p n S (x (.inr (j, none))) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul h_mem_hyp_1748 (matrix_linear_eq_of_mvpoly_poly_lem_444 j _ ((hb j).2.2 none).1))
  have h_step_hyp_47216 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), wittCoeffDef_4 p n S (x (.inl a)) *
      wittCoeffDef_4 p n S (x (.inl b)) * wittCoeffDef_4 p n S (x (.inl c)) ^ (n * k) ∈
        CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (deriv_coeff_nat_deg_le_lem_6 c))
  have hxb : ev (AlgClosureLoc6 p) _ x (coeffDef_60 p (AlgClosureLoc6 p) n (.inr (j, .inr 0))) =
      wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 0)))) :=
    artin_galois_eq_lem_1330 hn x _
  refine ⟨P, Q, h_mem_hyp_1184, witt_subspace_mem_lem_182 hP1 rk, witt_subspace_mem_lem_182 h_step_hyp_9322 rk, ?_, ?_⟩
  · rw [artin_galois_eq_lem_6348]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono h_le_hyp_7636 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (h_step_hyp_47216 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (core_arithmetic_eq_lem_15176 f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, core_arithmetic_eq_of_matrix_lem_356]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := h_step_hyp_47216 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := h_step_hyp_47216 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) h_eq_hyp_9392) (hgen (.inr (j, .inl (f, 2)))))
      (deriv_coeff_nat_deg_le_lem_6 (.inr (j, .inl (f, 1))))
    have h5 : wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 1)))) * wittCoeffDef_4 p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 0)))) * wittCoeffDef_4 p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        wittCoeffDef_4 p n S (x (.inl (.inr (j, .inr 0)))) * wittCoeffDef_4 p n S (x (.inr (j, none))) *
          wittCoeffDef_4 p n S (x (.inl (.inr (j, .inl (f, 2))))) * wittCoeffDef_4 p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (core_arithmetic_eq_lem_15176 f)) h5)

end Arithmetic2.FixedDegree
