import Proofs.ArtinGalois.ArtinGaloisNs2176CardLe152
import Proofs.CoreArithmetic.MatrixLinearNs1452ExplicitInequalities
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs1968Lead
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_le_of_abs_lem_20 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PureShimura.CoreArithmeticNs1968.ArtinGaloisNs2568 PureShimura.CoreArithmeticNs1968.CoreArithmeticNs2808 PureShimura.PolynomialRingsNs606.PolynomialRingsNs402 PolynomialRingsNs274 Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem artin_galois_eq_lem_7500 (r : ℕ) : IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsFinrankMatrixLogExistsPred2 => h r) (r + 2) := fun k x B f constantZero h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact val_iff_lem_104 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have CoreArithmeticNs646 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg CoreArithmeticNs646 constantZero]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (inf_place_norm_le_lem_8 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem artin_galois_eq_lem_7766 (n : ℕ) : IsMvpolyPolyCardExistsPred10 (fun h : IsDiscrFinrankLogExistsPred18 => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := artin_galois_eq_lem_7500 n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := ArtinGaloisNs1148.sum_eq_zero_lem_152 (fun L _ _ => artin_galois_eq_lem_8568) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, fun p v => matrix_linear_le_lem_238 p v.ν v.σ v.sum_le_lem_288 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem artin_galois_eq_lem_7604 (d J : ℕ) : IsMvpolyPolyCardExistsPred10 (fun h : IsMatrixLinearExistsPred574 => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → ArtinGaloisNs1780 (X ^ k).exp x → ArtinGaloisNs1780 (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → ArtinGaloisNs1780 (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, artinGaloisDef_144, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := matrix_linear_eq_lem_192 (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((ArtinGaloisNs2568.lead _ F _ artinGaloisDef_144 PolynomialRingsNs1186 MatrixLinearNs1124).mono (abelian_heights_le_lem_14 a e (card_supp_le_of_tot_deg_lem_6 le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem core_arithmetic_eq_lem_14088 (h : PolynomialRingsNs8 (tensorPower^[a] R) P) (k : PolynomialRingsNs8 (tensorPower^[a] R) Q) : PolynomialRingsNs8 (tensorPower^[4 + a] R) (P + Q) := by
  have := mvpoly_poly_card_le_lem_42 (s := univ) (f := ![P, Q]) ((K.P.IsCoreArithmeticEqPred2 b (k := 2)).trans (polynomial_rings_le_lem_384 a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem artin_galois_le_lem_212 (h : PolynomialRingsNs8 (tensorPower^[a] R) P) (k : PolynomialRingsNs8 (tensorPower^[a] R) Q) : PolynomialRingsNs8 (tensorPower^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact polynomial_rings_eq_lem_1784 (c.trans (polynomial_rings_le_lem_384 a R)) h k ((K.P.IsCoreArithmeticEqPred2 b).trans (polynomial_rings_le_lem_384 a R))
theorem sum_prop_of_mvpoly_poly_lem_14 {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, PolynomialRingsNs8 (tensorPower^[a] R) (f i))
    (k : ∀ i, PolynomialRingsNs8 (tensorPower^[a] R) (g i)) : PolynomialRingsNs8 (tensorPower^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact mvpoly_poly_card_le_lem_42 (l.trans (polynomial_rings_le_lem_384 _ R)) fun i _ => artin_galois_le_lem_212 b c (h i) (k i)
theorem mvpoly_poly_eq_lem_718 {l r : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (s : ConvexMeasurePermNs H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    PolynomialRingsNs8 (tensorPower^[12 * w.length + 28] R) (absDef_16 H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.IsCoreArithmeticEqPred2 b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, PolynomialRingsNs8 (tensorPower^[k] R) P → k ≤ l → PolynomialRingsNs8 (tensorPower^[l] R) P := fun _ _ h l => polynomial_rings_eq_lem_1320 h (polynomial_rings_le_lem_1484 l R)
  have e : ∀ i j, PolynomialRingsNs8 R ((1 : CoreArithmeticNs1920 n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (c := 1) (by simpa using o) o), by simpa using mvpoly_poly_le_lem_318 (σ := σ) (polynomial_rings_le_lem_102 (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, PolynomialRingsNs8 R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [CoreArithmeticNs2402.matrix_sum_eq_lem_22, Pi.single_apply] using mvpoly_poly_le_lem_318 (σ := σ) (polynomial_rings_le_of_abs_lem_8 (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (sum_prop_of_mvpoly_poly_lem_14 (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := mvpoly_poly_eq_lem_2430 (K := ℚ) o (z p.2)
    show PolynomialRingsNs8 _ (PureShimura.MatrixLinearNs1452.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [PureShimura.MatrixLinearNs1452.x, t, sq, sq]
    exact core_arithmetic_eq_lem_14088 (a := 24) b (u _ (core_arithmetic_eq_lem_14088 (a := 8) b (u 0 (e i j) (by omega)) (artin_galois_le_lem_212 (a := 0) b c x (E i j))) (by omega)) (artin_galois_le_lem_212 (a := 16) b c
      (artin_galois_le_lem_212 (a := 8) b c (u 0 (mvpoly_poly_le_lem_318 (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_of_abs_lem_8 (by simpa using K.P.IsCoreArithmeticEqPred2 b (k := 2)) o))) (by omega)) (artin_galois_le_lem_212 (a := 0) b c x x))
      (u _ (sum_prop_of_mvpoly_poly_lem_14 (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem matrix_eq_zero_of_card_lem (sl : FinrankStruct40) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : ContainsSpecialLinear R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, ArtinGaloisNs1780 E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ ArtinGaloisNs1780 (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.IsCoreArithmeticEqPred2 b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := matrix_linear_le_lem_576 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (artin_galois_le_lem_978 b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact polynomial_rings_eq_lem_1320 (sum_prop_of_mvpoly_poly_lem_14 (a := 0) b c (by omega) (fun _ => mvpoly_poly_eq_lem_2430 o _) fun _ => mvpoly_poly_eq_lem_2430 o _) (mvpoly_poly_le_lem_174 (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact polynomial_rings_eq_lem_1320 (core_arithmetic_eq_lem_14088 (a := 0) b (mvpoly_poly_eq_lem_2430 o _) (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (by simpa using o) o))) (mvpoly_poly_le_lem_174 (k := 4 + 0) b)
      · rw [sub_zero]; exact mvpoly_poly_eq_lem_2430 (o.trans l) _)
  obtain ⟨I, IsCoreArithmeticLePred400, polynomialRingsDef_1182⟩ := matrix_det_exists_of_lin_indep_lem_2 (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at IsCoreArithmeticLePred400 polynomialRingsDef_1182
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (IsCoreArithmeticLePred400 _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, ArtinGaloisNs1780 (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).mvpoly_poly_exists_of_ideal_prime_lem)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((polynomialRingsDef_1182 _).imp fun v => (q v).2)
    exact ⟨z, fun i => (matrix_linear_mem_lem_1776 i).2, (q z).1 matrix_linear_ne_zero_lem_38⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨combinatorics_graph_eq_of_matrix_sum_lem (fun L _ _ => artin_galois_eq_lem_8568) k (v1 j i).mvpoly_poly_exists_of_ideal_prime_lem fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem artin_galois_exists_lem_30 (sl : FinrankStruct40) (s : PolynomialRingsNs1658) {R₀ : ℕ} (b₀ : ContainsSpecialLinear R₀) (matrix_linear_le_lem_2338 : ConvexMeasurePermNs s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, norm_le_of_abs_lem_20 (fun h : IsArtinGaloisExistsPred68 => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, IsSumEqZeroPred24⟩ := (MatrixLinearNs1452.schemes_curves_prop_lem_20 ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).combinatorics_graph_eq_lem_3268 _ _ s.H s.hH.1 R₀ b₀ matrix_linear_le_lem_2338
  obtain ⟨c₁, -, matrix_linear_iff_lem_120⟩ := PureShimura.MatrixLinearNs1452.ArtinGaloisNs688 _ _ s.H s.hH.1
  have ok : ∀ c, PureShimura.MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (matrix_linear_iff_lem_120 ⊤ ℂ ⊤ (ok _)).2
  have coreArithmeticDef_306 := artin_galois_le_lem_978 b₀ 9
  have matrixLinearDef_164 := artin_galois_le_lem_978 coreArithmeticDef_306 1
  have h_le_hyp_3226 := matrix_linear_le_lem_2338.1.trans (matrix_linear_le_lem_576 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (tensor_liouville_le_lem_8 (tensor_liouville_le_lem_8 le_rfl le_rfl) (tensor_liouville_le_lem_8 le_rfl le_rfl)).trans (mvpoly_poly_le_lem_174 (k := 2) coreArithmeticDef_306)
  have matrix_linear_exists_lem_1100 : ConvexMeasurePermNs s.H.L (A 1 (A 9 R₀)) := ⟨h_le_hyp_3226.trans (matrix_linear_le_lem_576 _ _), fun i j k => (matrix_linear_le_lem_2338.2 i j k).trans (Nat.cast_le.2 ((matrix_linear_le_lem_576 9 _).trans (matrix_linear_le_lem_576 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((tensor_liouville_le_lem_8 le_rfl le_rfl).trans (mvpoly_poly_le_lem_174 (k := 1) (artin_galois_le_lem_978 (artin_galois_le_lem_978 matrixLinearDef_164 1) 3))).trans_eq (by simp only [core_arithmetic_le_lem_2860])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold ContainsSpecialLinear at coreArithmeticDef_306
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul h_le_hyp_3226 h_le_hyp_3226, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have h_le_hyp_13528 := matrix_linear_le_lem_576 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.IsCoreArithmeticEqPred2 (artin_galois_le_lem_978 (artin_galois_le_lem_978 matrixLinearDef_164 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (PolynomialRingsNs756 s.H s.μ w J) (artin_galois_le_lem_978 matrixLinearDef_164 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_718 matrixLinearDef_164 cd s.H matrix_linear_exists_lem_1100 Sum.inr w i j) (polynomial_rings_le_lem_660 (by omega))
    · exact polynomial_rings_eq_lem_1320 (sum_prop_of_mvpoly_poly_lem_14 matrixLinearDef_164 cd (by simp; omega) (mvpoly_poly_eq_lem_718 matrixLinearDef_164 cd s.H matrix_linear_exists_lem_1100 Sum.inr w i) fun i => mvpoly_poly_eq_lem_2430 ((K.P.IsCoreArithmeticEqPred2 matrixLinearDef_164).trans (polynomial_rings_le_lem_384 _ _)) _) (polynomial_rings_le_lem_660 (by omega)))
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := matrix_eq_zero_of_card_lem sl (Fin 2) (Fin s.s.N) matrixLinearDef_164 (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, t, wittMvpolyPolyDef_84, u4⟩ := IsSumEqZeroPred24 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [PureShimura.MatrixLinearNs1452.core_arithmetic_eq_lem_22838, PureShimura.MatrixLinearNs1452.core_arithmetic_eq_lem_22838, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) wittMvpolyPolyDef_84
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (core_arithmetic_eq_lem_20322 p k).1
  obtain ⟨w, z, rfl⟩ := IsArtinGaloisLtPred2 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have polynomial_rings_lt_lem_158 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have convexMeasureDef_662 : ∀ a, a ∈ contDef_50 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (mvpoly_poly_eq_of_lin_indep_lem_2 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * absDef_16 s.H w z = q from u4.symm]
          exact (convexMeasureDef_662 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (log_sum_prod_exists_lem l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [mvpoly_poly_eq_of_lin_indep_lem_2] at linear_recurrence_eq_lem_372
  have matrixLinearDef_962 : ∀ v, (∀ l, L l *ᵥ v = 0) → absDef_16 s.H w b *ᵥ v ∈ contDef_50 s Λ := fun v h => (convexMeasureDef_662 _).2 fun i a => by
    rw [← abelian_heights_eq_lem_2914 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (linear_recurrence_eq_lem_372.2 i a j) (v j))
  refine ⟨k', b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(linear_recurrence_eq_lem_844 i).1, ArtinGaloisNs1780.mono (linear_recurrence_eq_lem_844 i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, matrix_linear_mem_lem_1584 _ w polynomial_rings_lt_lem_158 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, linear_recurrence_eq_lem_372.1, fun v => ⟨fun h => (e v).1 ((convexMeasureDef_662 _).2 (artin_galois_mem_of_submodule_matrix_lem (R.1 q m).1.1
      (R.1 _ (matrix_linear_mem_lem_1584 _ w polynomial_rings_lt_lem_158 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (convexMeasureDef_662 _).1 (matrixLinearDef_962 v ((e v).1 ((convexMeasureDef_662 _).2 a)))) v ((convexMeasureDef_662 _).1 h))), matrixLinearDef_962 v⟩⟩
end PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
