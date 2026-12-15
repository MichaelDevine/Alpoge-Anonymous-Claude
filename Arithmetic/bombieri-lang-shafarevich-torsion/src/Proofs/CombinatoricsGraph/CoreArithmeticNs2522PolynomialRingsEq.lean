import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvd
import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4

section WittSubspaceLawsNs8
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' j'' : Matrix κ κ ℝ} {E E' a a' b b' f f' h : Matrix κ κ ℤ}
  {k k' : ℕ}

private theorem CoreArithmeticNs522.polynomial_rings_eq_lem_88 (hd : CoreArithmeticNs522 j k) (hk : k ∣ k') : CoreArithmeticNs522 j k' := fun φ => by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨b, hb⟩ := hd φ
  refine ⟨c • b, fun a => ?_⟩
  rw [AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb a, nsmul_eq_mul]
  push_cast
  ring

private theorem MatrixLinearNs780.polynomial_rings_eq_lem_88 (hE : MatrixLinearNs780 j E k) (hk : k ∣ k') : MatrixLinearNs780 j E k' := by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
  exact ⟨hE.alternating, hE.positive, c • E', by rw [smul_mul_assoc, h_exp_le_hyp_114, smul_smul, mul_comm]⟩

omit [DecidableEq κ] in
private theorem matrix_linear_eq_of_matrix_lem_536 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrix_linear_eq_of_matrix_lem_1294 (R : Type) [Ring R] (hab : a * b = 1) :
    a.map ((↑) : ℤ → R) * b.map (↑) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_536, hab, Matrix.map_one _ Int.cast_zero Int.cast_one]

omit [DecidableEq κ] in
private theorem CombinatoricsGraphNs14.mul (ha : CombinatoricsGraphNs14 j' j'' a) (hb : CombinatoricsGraphNs14 j j' b) : CombinatoricsGraphNs14 j j'' (a * b) := by
  unfold CombinatoricsGraphNs14 at *
  rw [matrix_linear_eq_of_matrix_lem_536, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private theorem CombinatoricsGraphNs14.core_arithmetic_eq_lem_90 (ha : CombinatoricsGraphNs14 j j' a) (hab : a * b = 1) : CombinatoricsGraphNs14 j' j b := by
  unfold CombinatoricsGraphNs14 at *
  have h1 := matrix_linear_eq_of_matrix_lem_1294 ℝ hab
  have h2 := mul_eq_one_comm.1 h1
  calc b.map (↑) * j' = b.map (↑) * (j' * a.map (↑)) * b.map (↑) := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = j * b.map (↑) := by rw [← ha, ← mul_assoc, h2, one_mul]

private def core_arithmetic_le_lem_82 (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ+) :
    Matrix κ κ MatrixLinearNs726 →+* Matrix κ κ (ZMod N) :=
  (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).mapMatrix

private theorem matrix_ne_zero_lem_60 (N : ℕ+) (a : Matrix κ κ ℤ) : core_arithmetic_le_lem_82 κ N (a.map (↑)) = a.map (↑) := rfl

private theorem combinatorics_graph_eq_of_matrix_lem_42 (hE : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (hf : h * f = 1) (mvpoly_poly_le_of_submodule_lem : CombinatoricsGraphNs14 j j' f)
    (h_step_hyp_60564 : CombinatoricsGraphNs14 j j' f') (keep : fᵀ * E' * f = E) {r r' : Matrix κ κ MatrixLinearNs726} (hr : IsUnit r) {c : MatrixLinearNs726}
    (inv : MatrixLinearNs1224 r c E E) (inv' : MatrixLinearNs1224 r' c E' E') (conj : MatrixLinearNs944 r r' f f') {N : ℕ+}
    (hN : 3 ≤ (N : ℕ)) (table : core_arithmetic_le_lem_82 κ N r' * f.map (↑) = f.map (↑) * core_arithmetic_le_lem_82 κ N r) : f' = f := by
  have hf' : f * h = 1 := mul_eq_one_comm.1 hf
  unfold MatrixLinearNs944 at conj
  unfold MatrixLinearNs1224 at inv inv'
  have mod : f'.map ((↑) : ℤ → ZMod N) = f.map (↑) := by
    have := congrArg (core_arithmetic_le_lem_82 κ N) conj
    rw [map_mul, map_mul, matrix_ne_zero_lem_60, matrix_ne_zero_lem_60, table] at this
    exact ((hr.map (core_arithmetic_le_lem_82 κ N)).mul_right_cancel this).symm
  have h_step_hyp_62730 : f'ᵀ * E' * f' = E := by
    refine MatrixLinearNs726.matrix_linear_eq_lem_104 (hr.mul_right_cancel (((isUnit_transpose r).2 hr).mul_left_cancel ?_))
    have h1 : rᵀ * ((f'ᵀ * E' * f').map (↑) * r) =
        (f'.map (↑) * r)ᵀ * E'.map ((↑) : ℤ → MatrixLinearNs726) * (f'.map (↑) * r) := by
      simp only [matrix_linear_eq_of_matrix_lem_536, transpose_mul, transpose_map, mul_assoc]
    have h2 : (r' * f.map (↑))ᵀ * E'.map ((↑) : ℤ → MatrixLinearNs726) * (r' * f.map (↑)) =
        (f.map (↑))ᵀ * (r'ᵀ * E'.map (↑) * r') * f.map (↑) := by
      simp only [transpose_mul, mul_assoc]
    rw [h1, ← conj, h2, inv', ← mul_assoc, inv, ← keep]
    simp only [matrix_linear_eq_of_matrix_lem_536, transpose_map, mul_smul_comm, smul_mul_assoc]
  have back : hᵀ * E * h = E' := by
    calc hᵀ * E * h = (f * h)ᵀ * E' * (f * h) := by simp only [← keep, transpose_mul, mul_assoc]
      _ = E' := by rw [hf', transpose_one, one_mul, mul_one]
  have one : h * f' = 1 := hE.schemes_curves_eq_of_matrix_lem k₀ (matrix_linear_iff_lem_530.1 ((mvpoly_poly_le_of_submodule_lem.core_arithmetic_eq_lem_90 hf').mul h_step_hyp_60564))
    (by calc (h * f')ᵀ * E * (h * f') = f'ᵀ * (hᵀ * E * h) * f' := by simp only [transpose_mul, mul_assoc]
          _ = E := by rw [back, h_step_hyp_62730])
    hN (by rw [matrix_linear_eq_of_matrix_lem_536, mod, matrix_linear_eq_of_matrix_lem_1294 _ hf])
  rw [← one_mul f', ← hf', mul_assoc, one, mul_one]

private def mvpoly_poly_nat_deg_le_lem {G : Type} [Group G] (ρ : G →* Matrix κ κ MatrixLinearNs726) (N : ℕ+) (hab : a * b = 1) :
    G →* Matrix κ κ (ZMod N) where
  toFun s := a.map (↑) * core_arithmetic_le_lem_82 κ N (ρ s) * b.map (↑)
  map_one' := by rw [map_one, map_one, mul_one, matrix_linear_eq_of_matrix_lem_1294 _ hab]
  map_mul' s t := by
    have := matrix_linear_eq_of_matrix_lem_1294 (ZMod N) (mul_eq_one_comm.1 hab)
    rw [map_mul, map_mul]
    calc _ = a.map (↑) * core_arithmetic_le_lem_82 κ N (ρ s) * (b.map (↑) * a.map (↑)) * core_arithmetic_le_lem_82 κ N (ρ t) * b.map (↑) := by
          rw [this, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

private theorem combinatorics_graph_eq_of_matrix_lem_70 {G : Type} [Group G] {ρ : G →* Matrix κ κ MatrixLinearNs726} {N : ℕ+} (hab : a * b = 1) {s : G}
    (hs : (ρ s).map (· N) = 1) : mvpoly_poly_nat_deg_le_lem ρ N hab s = 1 := by
  change a.map (↑) * (ρ s).map (· N) * b.map (↑) = 1
  rw [hs, mul_one, matrix_linear_eq_of_matrix_lem_1294 _ hab]

private theorem combinatorics_graph_eq_of_matrix_lem {G : Type} [Group G] {ρ ρ' : G →* Matrix κ κ MatrixLinearNs726} {N : ℕ+}
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : mvpoly_poly_nat_deg_le_lem ρ N hab = mvpoly_poly_nat_deg_le_lem ρ' N hab') (s : G) :
    core_arithmetic_le_lem_82 κ N (ρ' s) * (b' * a).map (↑) = (b' * a).map (↑) * core_arithmetic_le_lem_82 κ N (ρ s) := by
  have h0 : a.map (↑) * core_arithmetic_le_lem_82 κ N (ρ s) * b.map (↑) = a'.map (↑) * core_arithmetic_le_lem_82 κ N (ρ' s) * b'.map (↑) :=
    DFunLike.congr_fun h s
  have h1 := matrix_linear_eq_of_matrix_lem_1294 (ZMod N) (mul_eq_one_comm.1 hab)
  have h2 := matrix_linear_eq_of_matrix_lem_1294 (ZMod N) (mul_eq_one_comm.1 hab')
  rw [matrix_linear_eq_of_matrix_lem_536]
  calc _ = b'.map (↑) * (a'.map (↑) * core_arithmetic_le_lem_82 κ N (ρ' s) * b'.map (↑)) * a.map (↑) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h0]; simp only [mul_assoc, h1, mul_one]

end WittSubspaceLawsNs8

private theorem SchemesCurvesNs684.combinatorics_graph_eq_lem_4798 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g : ℕ} (F : SchemesCurvesNs684 A e g)
    {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (good : ArtinGaloisNs3078 A w) {N : ℕ+} (hN : (N : ℕ) < E.p) {s : CoreArithmeticNs92 K} (hs : IsNormAbsPrimeLePred E.e 1 s.1) :
    (F.law s).map (· N) = 1 := by
  have hw : ¬ CoreArithmeticNs1746 w (N : ℕ) := fun h => by
    have := (E.above _).1 h
    have e1 : E.e ((((N : ℕ) : ℤ) : NumberField.RingOfIntegers K) : K) = (((N : ℕ) : ℚ_[E.p]) : PadicAlgCl E.p) := by
      simp
    rw [e1, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at this
    exact (Nat.le_of_dvd N.pos this).not_gt hN
  have zero : ∀ m : ConvexMeasureNs60 g → ℤ, F.torsion (fun i => m i) = 0 := fun m => by
    have := (F.prop_fld_370 s 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [← this, show (fun _ : ConvexMeasureNs60 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero]
  refine ext_of_mulVec_single fun i => ?_
  have := (F.prop_fld_370 s N (Pi.single i 1) (Pi.single i 1)).1 (good s ⟨E, hs⟩ N _ hw (by
    rw [← map_nsmul, ← zero (Pi.single i 1)]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N.ne_zero)]))
  have e2 : (fun l => ((Pi.single i 1 : ConvexMeasureNs60 g → ℤ) l : ZMod N)) = Pi.single i 1 := by
    funext l
    simp [Pi.single_apply]
  rwa [e2, ← one_mulVec (Pi.single i 1 : ConvexMeasureNs60 g → ZMod N), mulVec_mulVec, mul_one] at this

variable {β : ℕ → ℕ}

theorem combinatorics_graph_prop_of_computable_lem_6 (hβ : Computable β) (l : SchemesCurvesNs18) (c : IsSchemesCurvesEqPred280) (b : IsComputableExistsPred172 β)
    (i : IsMatrixComputableCardExistsPred) : IsComputableExistsPred26 β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * β n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  have hdvd : (H n).factorial ∣ (H n + 2 * β n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (hd.polynomial_rings_eq_lem_88 hdvd) (hE.polynomial_rings_eq_lem_88 hdvd) (c K A e g F χ hχ E _ hE)
    fun s a ha => (l K A A e g F F a ha).1 s

theorem combinatorics_graph_prop_of_computable_lem (hβ : Computable β) (f : IsSchemesCurvesExistsPred94) (l : SchemesCurvesNs18) (r : IsComputableExistsPred26 β)
    (p : IsMatrixComputableCardExistsPred6 β) (t : IsDiscrFinrankComputableExistsPred14) : IsComputableExistsPred220 β := by
  classical
  obtain ⟨H, hH, r⟩ := r
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨T, hT, t⟩ := t
  refine ⟨fun n => P n (H n) * T (3 ^ (2 * β n * (2 * β n)) + n + 3),
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (hP.comp Computable.id hH) (hT.comp (by fun_prop)), fun n g hg K _ A hd hD hA good => ?_⟩
  obtain ⟨h_eq_hyp_6626, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := f K
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicNumbers) (M := ℂ)).toRingHom
  have F : ∀ i, SchemesCurvesNs684 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨S, hS, p⟩ := p n (H n)
  have hn : n + 3 ≤ 3 ^ (2 * β n * (2 * β n)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := t (3 ^ (2 * β n * (2 * β n)) + n + 3) K (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => r n K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha matrixLinearDef_1242 h_witt_le_hyp using fun i => p K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z IsConvexMeasureExistsPred82 s hs => combinatorics_graph_eq_of_matrix_lem_70 _ (IsConvexMeasureExistsPred82 s hs))
    fun w E s hp hs => combinatorics_graph_eq_of_matrix_lem_70 _ ((F i).combinatorics_graph_eq_lem_4798 E (good i w E ((le_of_add_le_left hn).trans_lt hp))
      (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, coeff_ne_zero_of_val_lem, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := S g ×ˢ U)
    (f := fun i => (x i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_ne_hyp_304⟩ := Prod.mk.inj heq
  have lin : CombinatoricsGraphNs14 (F i).complex (F i').complex (b i' * a i) := ((matrixLinearDef_1242 i').core_arithmetic_eq_lem_90 (hb i')).mul (hxx ▸ matrixLinearDef_1242 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_witt_le_hyp i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_witt_le_hyp i]
  obtain ⟨conj, iso⟩ := l K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_step_hyp_60564, cf'⟩ := conj s
    rwa [combinatorics_graph_eq_of_matrix_lem_42 (hE i) (Nat.factorial_ne_zero _) inv lin h_step_hyp_60564 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (combinatorics_graph_eq_of_matrix_lem (hb i) (hb i') h_ne_hyp_304 s)] at cf'
  exact ⟨i, i', coeff_ne_zero_of_val_lem, u, φ, hφ⟩

theorem combinatorics_graph_eq_lem_718 (h : IsComputableExistsPred220 id) : IsComputableExistsPred44 :=
  h.imp fun _ hB => ⟨hB.1, fun n g hg => by simpa using hB.2 n g hg⟩

theorem combinatorics_graph_eq_lem_1128 (h : ∀ b, IsComputableExistsPred220 fun _ => b) : IsComputableExistsPred192 := fun g d => by
  obtain ⟨B, hB, h⟩ := h (g + d)
  exact ⟨fun n => B (n + d), hB.comp (by fun_prop), fun n K _ A hd hD hA good =>
    h (n + d) g (Nat.le_add_right _ _) K A (le_min (hd.trans (Nat.le_add_left _ _)) (by omega)) (by omega) hA
      fun i w E hp => good i w E (by omega)⟩

end CoreArithmeticNs2522
