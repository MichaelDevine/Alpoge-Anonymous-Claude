module
public import Proofs.ArtinGalois.ArtinGaloisNs2960PolyArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField

namespace ArtinGaloisPolyNs

section Siegel
variable {X s : ℕ}

theorem artin_galois_prop_lem_1122 (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hX : 2 ≤ X) {a c : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (hac : a ≤ c) :
    PolynomialRingsNs56 X c y := (h_step_hyp_59074 s X a c y y hX).1 h hac

theorem artin_galois_prop_lem_2132 (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hX : 2 ≤ X) {a c : ℕ} {y y' : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y)
    (h' : PolynomialRingsNs56 X c y') : PolynomialRingsNs56 X (a + c) (y * y') := (h_step_hyp_59074 s X a c y y' hX).2.2.2.1 h h'

theorem artin_galois_eq_lem_1448 : PolynomialRingsNs56 X 0 (1 : artinGaloisDef_1112 s) := by
  unfold PolynomialRingsNs56
  intro χ r _ _
  simp

theorem artin_galois_prop_lem_1842 (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hX : 2 ≤ X) {a : ℕ} {y : artinGaloisDef_1112 s} (h : PolynomialRingsNs56 X a y) (n : ℕ) :
    PolynomialRingsNs56 X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_1448
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact artin_galois_prop_lem_2132 h_step_hyp_59074 hX ih h

theorem card_prod_mem_lem_20 (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → artinGaloisDef_1112 s)
    (h : ∀ i ∈ S, PolynomialRingsNs56 X a (f i)) : PolynomialRingsNs56 X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using artin_galois_eq_lem_1448
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact artin_galois_prop_lem_2132 h_step_hyp_59074 hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem core_arithmetic_le_lem_6308 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X a P) (hac : a ≤ c) :
    ConvexMeasurePermNs X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def artinGaloisDef_532 (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def artinGaloisDef_980 (b : ℕ) : ℕ := b * b + (b + 1) * artinGaloisDef_532 b * b

def artinGaloisDef_114 (b : ℕ) : ℕ := artinGaloisDef_980 b + b

def artinGaloisDef_1176 (b : ℕ) : ℕ := 3 * (b + 1) * artinGaloisDef_532 b + artinGaloisDef_114 b

def IsArtinGaloisLePred32 (b : ℕ) : ℕ := artinGaloisDef_1176 b * artinGaloisDef_1176 b + artinGaloisDef_1176 b

theorem polynomial_rings_le_lem_370 {b : ℕ} (finrank_le_lem_260 : s ≤ b) :
    2 * ((b + 1) * (artinGaloisDef_114 b + 1) ^ s) ≤ (artinGaloisDef_532 b + 1) ^ (s + 1) := by
  have hD : artinGaloisDef_114 b + 1 ≤ (b + 1) ^ 2 * (artinGaloisDef_532 b + 1) := by
    have h : (b + 1) ^ 2 * (artinGaloisDef_532 b + 1) = artinGaloisDef_114 b + 1 + ((b + 1) * artinGaloisDef_532 b + b) := by
      unfold artinGaloisDef_114 artinGaloisDef_980
      ring
    omega
  have hM : artinGaloisDef_532 b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold artinGaloisDef_532
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) finrank_le_lem_260
  calc 2 * ((b + 1) * (artinGaloisDef_114 b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (artinGaloisDef_532 b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (artinGaloisDef_532 b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (artinGaloisDef_532 b + 1) ^ s := by gcongr
    _ = artinGaloisDef_532 b * (artinGaloisDef_532 b + 1) ^ s := by rw [hM]
    _ ≤ (artinGaloisDef_532 b + 1) * (artinGaloisDef_532 b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (artinGaloisDef_532 b + 1) ^ (s + 1) := by ring

theorem artin_galois_le_lem_2488 {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem mvpoly_poly_ne_zero_of_nat_deg_lem (h_step_hyp_59074 : IsMvpolyPolyLePred26) (hHK : IsCoeffTotDegLePred) (h_exp_hyp_84 : IsFinrankNatDegExistsPred6)
    {b : ℕ} {Θ : artinGaloisDef_1112 s} (v : Option (Fin s) → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) (hX : 2 ≤ X) (finrank_le_lem_260 : s ≤ b)
    (hΘ : PolynomialRingsNs56 X b Θ) (IsPolyCoeffNatDegLePred6 : (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b) (core_arithmetic_eq_lem_15176 : ∀ o, ArtinGaloisClosureNs X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ ConvexMeasurePermNs X (artinGaloisDef_1176 b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s) := Θ.2.tower_top
  haveI : FiniteDimensional (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := adjoin.finiteDimensional hint
  have h_step_hyp_30930 : IsIntegral (mvpolyPolyDef_380 s) Θ := Algebra.IsIntegral.isIntegral Θ
  have h_nat_deg_hyp_76 : (minpoly (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s)
      ((minpoly.monic h_step_hyp_30930).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic h_step_hyp_30930).natDegree_map]
      exact IsPolyCoeffNatDegLePred6
  have h_finrank_hyp_44 : Module.finrank (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ≤ b := (adjoin.finrank hint).trans_le h_nat_deg_hyp_76
  have h_eq_hyp_7612 : (Θ : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := mem_adjoin_simple_self (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s)
  simp only [ArtinGaloisClosureNs] at core_arithmetic_eq_lem_15176
  choose y z h_step_hyp_17542 h_mem_hyp_3330 h_eq_hyp_1518 h_mem_hyp_3410 h_step_hyp_21172 hyz using core_arithmetic_eq_lem_15176
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (artinGaloisDef_532 b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (artinGaloisDef_532 b - a o) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem h_eq_hyp_7612 _) (prod_mem fun o _ => mul_mem (pow_mem (h_step_hyp_17542 o) _) (pow_mem (h_mem_hyp_3330 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (artinGaloisDef_532 b + 1)),
      PolynomialRingsNs56 X (artinGaloisDef_980 b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (artinGaloisDef_532 b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        PolynomialRingsNs56 X (artinGaloisDef_532 b * b) (y o ^ (a o : ℕ) * z o ^ (artinGaloisDef_532 b - a o)) := by
      intro o _
      have h := artin_galois_prop_lem_2132 h_step_hyp_59074 hX (artin_galois_prop_lem_1842 h_step_hyp_59074 hX (h_eq_hyp_1518 o) (a o : ℕ))
        (artin_galois_prop_lem_1842 h_step_hyp_59074 hX (h_mem_hyp_3410 o) (artinGaloisDef_532 b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := artin_galois_prop_lem_2132 h_step_hyp_59074 hX (artin_galois_prop_lem_1842 h_step_hyp_59074 hX hΘ (k : ℕ)) (card_prod_mem_lem_20 h_step_hyp_59074 hX Finset.univ _ hfac)
    refine artin_galois_prop_lem_1122 h_step_hyp_59074 hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (artinGaloisDef_532 b * b) ≤ (b + 1) * (artinGaloisDef_532 b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (artinGaloisDef_532 b * b) ≤ b * b + (b + 1) * (artinGaloisDef_532 b * b) := Nat.add_le_add h1 h2
      _ = artinGaloisDef_980 b := by unfold artinGaloisDef_980; ring
  have matrix_linear_mem_lem_1702 : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (artinGaloisDef_532 b + 1)), ∃ P : mvpolyPolyDef_380 s,
      algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) P = Algebra.trace (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ⟨_, hwK k a⟩ ∧
        PolynomialRingsNs56 X (artinGaloisDef_980 b + b) (artinGaloisDef_46 P) :=
    fun k a => (h_exp_hyp_84 X (artinGaloisDef_980 b) b s (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ _ (hwK k a) hX h_finrank_hyp_44 (hwH k a)).2.2.1
  choose P h_eq_zero_hyp_86 h_step_hyp_35220 using matrix_linear_mem_lem_1702
  have hPc : ∀ k a, (P k a).totalDegree ≤ artinGaloisDef_114 b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ artinGaloisDef_114 b :=
    fun k a => ⟨(hHK X (artinGaloisDef_980 b + b) s (P k a) hX (h_step_hyp_35220 k a)).1,
      (hHK X (artinGaloisDef_980 b + b) s (P k a) hX (h_step_hyp_35220 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (artinGaloisDef_114 b + 1))) (Option (Fin s) → Fin (artinGaloisDef_532 b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (artinGaloisDef_114 b + 1))) =
      (b + 1) * (artinGaloisDef_114 b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (artinGaloisDef_532 b + 1)) = (artinGaloisDef_532 b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := polynomial_rings_le_lem_370 (s := s) finrank_le_lem_260
  have hpos : 0 < (b + 1) * (artinGaloisDef_114 b + 1) ^ s := by positivity
  obtain ⟨t, matrix_linear_exists_lem_1318, h_le_hyp_8720, core_arithmetic_eq_lem_4152⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ artinGaloisDef_114 b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have h_eq_hyp_6668 := artin_galois_le_lem_2488 (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) core_arithmetic_eq_lem_4152
  rw [hcols] at h_eq_hyp_6668
  have val_prod_le_lem_4 : ∀ a, (t a).natAbs ≤ (artinGaloisDef_532 b + 1) ^ (s + 1) * X ^ artinGaloisDef_114 b := by
    intro a
    have h := (norm_le_pi_norm t a).trans h_eq_hyp_6668
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, h_step_hyp_9276⟩ : ∃ ex : (Option (Fin s) → Fin (artinGaloisDef_532 b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [h_step_hyp_9276] at h'
    exact Fin.ext h'
  obtain ⟨P₀, h_step_hyp_15838⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [h_step_hyp_15838, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [h_step_hyp_15838, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 matrix_linear_exists_lem_1318
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have h_step_hyp_37124 : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * artinGaloisDef_532 b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [h_step_hyp_9276]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), artinGaloisDef_532 b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * artinGaloisDef_532 b := by simp
      _ ≤ (b + 1) * artinGaloisDef_532 b := Nat.mul_le_mul_right _ (by omega)
  have h_eq_hyp_6742 : P₀.totalDegree ≤ (b + 1) * artinGaloisDef_532 b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact h_step_hyp_37124 a
  have val_fld_1682 : mvpolyPolySuppDef_48 P₀ ≤ ∑ a, (t a).natAbs := by
    unfold mvpolyPolySuppDef_48
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have h_step_hyp_47216 : ConvexMeasurePermNs X (artinGaloisDef_1176 b) P₀ := by
    have h3 : 3 * (b + 1) * artinGaloisDef_532 b = (b + 1) * artinGaloisDef_532 b + 2 * ((b + 1) * artinGaloisDef_532 b) := by ring
    refine ⟨h_eq_hyp_6742.trans (by unfold artinGaloisDef_1176; omega), ?_⟩
    have val_fld_5182 : artinGaloisDef_532 b + 1 ≤ X ^ artinGaloisDef_532 b := mvpoly_poly_abs_le_lem hX _
    have hcard : (artinGaloisDef_532 b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * artinGaloisDef_532 b) := by
      calc (artinGaloisDef_532 b + 1) ^ (s + 1) ≤ (X ^ artinGaloisDef_532 b) ^ (s + 1) := Nat.pow_le_pow_left val_fld_5182 _
        _ = X ^ ((s + 1) * artinGaloisDef_532 b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * artinGaloisDef_532 b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc mvpolyPolySuppDef_48 P₀ ≤ ∑ a, (t a).natAbs := val_fld_1682
      _ ≤ ∑ _a : Option (Fin s) → Fin (artinGaloisDef_532 b + 1), (artinGaloisDef_532 b + 1) ^ (s + 1) * X ^ artinGaloisDef_114 b :=
          Finset.sum_le_sum fun a _ => val_prod_le_lem_4 a
      _ = (artinGaloisDef_532 b + 1) ^ (s + 1) * ((artinGaloisDef_532 b + 1) ^ (s + 1) * X ^ artinGaloisDef_114 b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * artinGaloisDef_532 b) * (X ^ ((b + 1) * artinGaloisDef_532 b) * X ^ artinGaloisDef_114 b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * artinGaloisDef_532 b) + artinGaloisDef_114 b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ artinGaloisDef_1176 b := Nat.pow_le_pow_right (by omega) (by unfold artinGaloisDef_1176; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯, ∀ o, ((y' o : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) : artinGaloisDef_666 s) = y o :=
    ⟨fun o => ⟨y o, h_step_hyp_17542 o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯, ∀ o, ((z' o : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) : artinGaloisDef_666 s) = z o :=
    ⟨fun o => ⟨z o, h_mem_hyp_3330 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, h_cont_hyp_32⟩ : ∃ θ : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯, θ = AdjoinSimple.gen (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s) ∧ (θ : artinGaloisDef_666 s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', h_cont_hyp_32]
    rfl
  have h_eq_hyp_4528 : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : mvpolyPolyDef_380 s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ artinGaloisDef_114 b
    · have artin_galois_le_lem_3434 := congrFun h_le_hyp_8720 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at artin_galois_le_lem_3434
      rw [← artin_galois_le_lem_3434]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := artin_galois_eq_zero_lem_148 m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have h_step_hyp_27984 : ∀ k : Fin (b + 1), Algebra.trace (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have h_abs_hyp_36 : ∀ a, θ ^ (k : ℕ) * ((t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o)) =
        t a • (⟨_, hwK k a⟩ : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [h_abs_hyp_36, map_sum, map_zsmul, ← h_eq_zero_hyp_86]
    have h := congrArg (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)) (h_eq_hyp_4528 k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o)) = 0 := by
    have matrixLinearDef_1242 : Algebra.traceForm (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
        (∑ a, (t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact h_step_hyp_27984 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
    have hz : ∀ n, Algebra.traceForm (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
        (∑ a, (t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o)) n = 0 :=
      fun n => by rw [matrixLinearDef_1242]; rfl
    exact hnd.1 _ hz
  have h_step_hyp_30824 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have h_ne_zero_hyp_1306 : ∀ o, z' o ≠ 0 := by
    intro o h
    apply h_step_hyp_21172 o
    have h' : ((z' o : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) : artinGaloisDef_666 s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ artinGaloisDef_532 b =
      ∑ a, (t a : (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (artinGaloisDef_532 b - a o) := by
    rw [h_step_hyp_15838, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [h_step_hyp_9276, ← h_step_hyp_30824 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ o, z' o ^ artinGaloisDef_532 b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h_ne_zero_hyp_1306 o)
  exact ⟨P₀, hP₀, h_step_hyp_47216, (mul_eq_zero.1 (hrel.trans hE)).resolve_right mvpoly_poly_tot_deg_le_lem_206⟩

end Siegel

end ArtinGaloisPolyNs

open ArtinGaloisPolyNs in
theorem artin_galois_eq_lem_3778 : IsArtinGaloisEqPred1466 := by
  intro h_step_hyp_59074 _ hHK h_exp_hyp_84 zmodDef_324
  refine ⟨IsArtinGaloisLePred32, fun G _ hG X b s Θ 𝒟 v j hX finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176 h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, h_step_hyp_25710⟩ := mvpoly_poly_ne_zero_of_nat_deg_lem h_step_hyp_59074 hHK h_exp_hyp_84 v hX finrank_le_lem_260 hΘ IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_15176
  obtain ⟨P, hPs, h_step_hyp_35936, hn, hj⟩ := artin_galois_exists_of_mvpoly_poly_lem_48 zmodDef_324 𝒟.D v j h1 h2 hX P₀ hP₀ hs h_step_hyp_25710
  exact ⟨P, core_arithmetic_le_lem_6308 hX hPs (hG b), h_step_hyp_35936, hn, hj⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
