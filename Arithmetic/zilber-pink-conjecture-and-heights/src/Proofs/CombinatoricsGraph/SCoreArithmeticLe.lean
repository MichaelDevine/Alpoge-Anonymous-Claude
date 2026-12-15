import Proofs.ArtinGalois.SArtinGaloisAbs
import Proofs.MatrixLinear.MatrixLinearNs1036DerivCoeffNat
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.S
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1036
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem core_arithmetic_le_lem_90 (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem core_arithmetic_eq_lem_16174 (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem matrix_linear_le_lem_224 (k : ℕ) (h : Le i R a) : Le (k + i) R (absDef_436 k a) := fun hR => (CoreArithmeticNs1418.abs_le_lem_1406 k (h hR)).trans (CoreArithmeticNs1418.abs_le_lem_1250 _ _ _).le
theorem tensorPower (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem core_arithmetic_prop_lem_852 (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := tensorPower 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def IsCombinatoricsGraphExistsPred6 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∃ e ≤ E 29 R, IsSubmoduleAbsExistsPred36 g r e
def IsCoreArithmeticExistsPred242 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), D.Spec

theorem card_exists_lem_68 (cn : IsMvpolyPolyTotDegEqZeroPred) {g r M R : ℕ} (core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) (δ : ℕ) :
    MvpolyPolyCardStruct70 g r M δ (absDef_436 (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 polynomial_rings_le_lem_1128 => by
  obtain ⟨p, mvpoly_poly_eq_lem_1986, -, -, T, d, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516, -, -, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := cn g M core_arithmetic_le_lem_4034 r R scheme_eq_lem_284 δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 polynomial_rings_le_lem_1128)
  exact ⟨p, mvpoly_poly_eq_lem_1986, T, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, fun t ht => ⟨(core_arithmetic_le_lem_4402 t ht).1, _, (core_arithmetic_le_lem_4402 t ht).2⟩⟩

theorem artin_galois_eq_lem_9144 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgebraicNumbers := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [OptimalSubvarieties.B.matrix_linear_ne_zero_lem_140, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem core_arithmetic_le_lem_6802 {R R' Q n M i x r w e c z N B : ℕ} (hR : ContainsSpecialLinear R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ absDef_436 99 R' ∧
      (w + 1) * (absDef_436 (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ absDef_436 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .coreArithmeticDef_56 (a.trans h)
  have n0 : Le 0 R' 0 := .abelian_heights_le_lem_14
  have n1 : Le 0 R' 1 := .abelian_heights_le_lem_14
  have polynomial_rings_not_lem_24 : Le 0 R' 2 := .abelian_heights_le_lem_14
  have polynomial_rings_le_lem_1608 : Le 0 R' 4 := .abelian_heights_le_lem_14
  have artinGaloisDef_132 : Le 2 R' x := (ad (core_arithmetic_le_lem_90 (A hr) (A hr)) n1).core_arithmetic_le_lem_78 hx
  have cg : Le 6 R' c := ((core_arithmetic_le_lem_90 (A hi).core_arithmetic_eq_lem_178 (core_arithmetic_eq_lem_16174 (core_arithmetic_le_lem_90 polynomial_rings_le_lem_1608 (A hM)) (core_arithmetic_le_lem_90 artinGaloisDef_132 (A hi)))).core_arithmetic_le_lem_78 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (core_arithmetic_le_lem_90 (ad polynomial_rings_not_lem_24 (Le.coreArithmeticDef_56 (j := 0) he)) (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 c2 c2) (core_arithmetic_le_lem_90 c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ absDef_436 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((tensorPower _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have IsTensorLiouvilleLePred : Le 60 R' _ := (matrix_linear_le_lem_224 (0 + 40) (ad (ad (ad (ad (A le_rfl) (core_arithmetic_le_lem_90 (ad (core_arithmetic_le_lem_90 polynomial_rings_le_lem_1608 (core_arithmetic_le_lem_90 (A hn) (A hn))) n1) polynomial_rings_not_lem_24)) n1) n0)
    (Le.coreArithmeticDef_56 (j := 0) hQ))).mono (by norm_num)
  generalize absDef_436 (0 + 40) _ = K at IsTensorLiouvilleLePred ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((core_arithmetic_le_lem_90 (ad (A hw) n1) (core_arithmetic_le_lem_90 IsTensorLiouvilleLePred (core_arithmetic_le_lem_90 (core_arithmetic_eq_lem_16174 (A hi) artinGaloisDef_132) cg))).mono (by norm_num)))⟩
  ring

theorem combinatorics_graph_prop_lem_998 (f : CoreArithmeticNs1418.SchemesCurvesNs450) (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (cn : IsMvpolyPolyTotDegEqZeroPred) (al : IsCoreArithmeticExistsPred242) (ms : IsCombinatoricsGraphExistsPred6) :
    IsNcardAbsLePred32 := fun g M lv r 𝔲 D R scheme_eq_lem_284 N => by
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨scheme_eq_lem_284, f1, f2, -⟩ := scheme_eq_lem_284
  have hg := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).good
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).pure.1.1.le
  have hR : ContainsSpecialLinear R := lv.absProdDef_2.mono (m1.trans scheme_eq_lem_284.1)
  obtain ⟨e, e1, ms⟩ := ms g M core_arithmetic_le_lem_4034 r R scheme_eq_lem_284
  obtain ⟨Γ, g1, hΓ⟩ := (val_iff_lem_12 G l b).card_exists_lem_80 (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1)
  have hs := al g M core_arithmetic_le_lem_4034 r 𝔲 D
  have nu := fun w (hw : w ≤ R) => core_arithmetic_le_lem_6802 (i := Fintype.card (MatrixLinearNs1568 g M)) (x := Fintype.card (complexAnalyticDef_96 r)) (hR.E 29) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 29 R)
    (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (show 9 ≤ 29 by norm_num) R) scheme_eq_lem_284.2 (m1.trans scheme_eq_lem_284.1) (by simpa [two_mul] using log_sum_prod_exists_lem.trans scheme_eq_lem_284.1)
    ((Nat.le_add_left _ _).trans scheme_eq_lem_284.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (core_arithmetic_prop_lem_852 (g + r) N e)
  have up : (N + 2) ^ absDef_436 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 29) hR fun _ => le_rfl)
  refine ⟨(card_ncard_abs_le_lem_2 G l b combinatoricsGraphDef_88 hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have schemesCurvesDef_666 := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, core_arithmetic_ne_zero_lem_70⟩, -⟩, matrix_linear_le_lem_512⟩ := artin_galois_prop_of_abs_lem_10 f D.model hs (artin_galois_eq_lem_9144 lv.1) h1 rfl
    (card_le_of_deg_abs_lem G l b combinatoricsGraphDef_88 hg ms hΓ D (card_exists_lem_68 cn core_arithmetic_le_lem_4034 scheme_eq_lem_284 _) (fun i => (f2 i).trans le_self_add) le_add_self schemesCurvesDef_666.1 h2) c
  rw [Fintype.card_fun (α := complexAnalyticDef_96 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((CoreArithmeticNs1418.ArtinGaloisNs2422.abs_le_lem_20 f D.model schemesCurvesDef_666).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    core_arithmetic_ne_zero_lem_70⟩, fun _ => trivial⟩, matrix_linear_le_lem_512⟩

end ArtinGaloisNs298.S
