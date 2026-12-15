module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois266
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLe158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618StableArtinGalois2694
public import Proofs.WittSubspace.FieldMatrixDvdIdeal
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
public import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMemPart2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisClosedNs2
open PlacedTensorLiouville AnalyticZeroFree.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)

theorem matrix_dvd_of_ideal_lem {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ matrixDef_8 ω (a • (1 : Matrix κ κ O)) k i - matrixDef_8 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [matrixDef_8, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem artin_galois_eq_lem_7940 {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    matrixDef_708 T ω (0 : O) S = ⊥ := by
  have e : matrixDef_8 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [matrixDef_8]
  simp only [matrixDef_708, matrixMatrixDef_244, e, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]

theorem artin_galois_eq_lem_1084 {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_708 T ω a (matrixDef_708 T ω b S) = matrixDef_708 T ω (a * b) S := by
  classical
  have e : matrixDef_8 ω (a • (1 : Matrix κ κ O)) * matrixDef_8 ω (b • (1 : Matrix κ κ O)) =
      matrixDef_8 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← matrix_linear_prop_lem_2382, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [matrixDef_708, matrixMatrixDef_244, CoreArithmeticNs170.Sub.matrix_eq_lem_46, e]

theorem padic_val_eq_of_prime_lem_10 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem artin_galois_le_of_ideal_prime_lem {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.MatrixLinearNs P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (core_arithmetic_eq_lem_15176 : CoreArithmeticStruct310 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_708 T ω a (v κ) ≤ T.tensorPower N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ matrixDef_708 T ω (η N) (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D)) := by
    rw [← ((core_arithmetic_eq_lem_15176 κ).2 N)]; exact le_sup_left
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h1).trans ?_
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  change matrixDef_708 T ω a (matrixDef_708 T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [artin_galois_eq_lem_1084]
  refine sup_le ?_ (CoreArithmeticNs3168.core_arithmetic_le_of_matrix_lem_88 (T := T) (N : ℝ) (matrixDef_8 ω (a • (1 : Matrix κ κ O))))
  have h2 := WittSubspaceNs806.padic_val_le_of_matrix_lem (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := matrixDef_8 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := matrixDef_8 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => matrix_dvd_of_ideal_lem ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_eq_of_prime_lem_10] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := artin_galois_eq_lem_7940 T ω (T.o.pow (κ × D))
  simp only [matrixDef_708, matrixMatrixDef_244] at h3
  rw [h3]
  exact bot_le

theorem artin_galois_prop_of_ideal_prime_lem_24 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O}
    (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u)
    (hu' : CoreArithmeticStruct310 T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : IsMatrixLePred38 T ω B)
    (h_step_hyp_1302 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (matrixDef_8 ω (ε 1 • t))) (T.tensorPower 1 (T.o.pow (κ' × D))) =
      T.rel (matrixMatrixDef_244 T ω t (B ⊓ u κ)) (T.tensorPower 1 (u κ')) := by
  classical
  have hε' : IsIdealMemPred8 (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have coeff_ne_zero_of_val_lem : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using prop_fld_734 1
  have h_step_hyp_23330 : ε 1 ∉ 𝔓 := fun hm => coeff_ne_zero_of_val_lem (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have h_step_hyp_23434 : ε 1 ≠ 0 := fun h0 => h_step_hyp_23330 (h0 ▸ 𝔓.zero_mem)
  have abs_sum_le_lem_246 : val (ε 1) = 0 := by
    by_contra core_arithmetic_eq_lem_15176
    exact h_step_hyp_23330 (by simpa using (zmodDef_48 _ h_step_hyp_23434 1).2 (Nat.one_le_iff_ne_zero.2 core_arithmetic_eq_lem_15176))
  have mvpoly_poly_ideal_exists_lem_42 := witt_subspace_prop_of_prime_lem_80 T ω hT hε hu (κ := κ)
  have hvp := witt_subspace_prop_of_prime_lem_80 T ω hT hε hu (κ := κ')
  have hcompl := witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ')
  have h_ne_zero_hyp_2002 : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB mvpoly_poly_ideal_exists_lem_42.1.1
  have hs : matrixDef_708 T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [witt_subspace_prop_of_ideal_prime_lem T ω hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 hu (B ⊓ u κ) h_ne_zero_hyp_2002 (artin_galois_prop_lem_2694 hBs mvpoly_poly_ideal_exists_lem_42.2) 0
      (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 mvpoly_poly_ideal_exists_lem_42.1.1]; exact inf_le_right) (ε 1) h_step_hyp_23434, abs_sum_le_lem_246, Nat.cast_zero,
      Closed2.convex_measure_mem_lem_46 h_ne_zero_hyp_2002]
  have hX1 : (B ⊓ u κ).map (matrixDef_8 ω (ε 1 • t)) = matrixMatrixDef_244 T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, matrix_linear_prop_lem_2382, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    change matrixMatrixDef_244 T ω t (matrixDef_708 T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have h_step_hyp_22062 : matrixMatrixDef_244 T ω t (B ⊓ u κ) ≤ u κ' :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (witt_subspace_le_of_matrix_prime_lem_4 T ω hT hε hu t)
  have h_le_hyp_13164 : (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ≤ u' κ' :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (witt_subspace_le_of_matrix_prime_lem_4 T ω hT hε' hu' (ε 1 • t))
  have h_le_hyp_3370 : (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ≤ T.tensorPower 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, matrix_linear_prop_lem_2382, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans
      (witt_subspace_le_of_matrix_prime_lem_4 T ω hT hε' hu' t))).trans ?_
    have mvpoly_poly_tot_deg_le_lem_206 : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := artin_galois_le_of_ideal_prime_lem T ω (κ := κ') hT hu' (ε 1) 1 mvpoly_poly_tot_deg_le_lem_206
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (matrixDef_8 ω (ε 1 • t)) = matrixMatrixDef_244 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) := by
    conv_lhs => rw [witt_subspace_eq_lem_110 T ω hT hε hu hu' B hB hBs h_step_hyp_1302]
    rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, hX1]
  have h_mem_hyp_390 : B.map (matrixDef_8 ω (ε 1 • t)) ∈ T.C (κ' × D) := T.matrix_mem_fld_2 _ B hB
  have hXs : IsMatrixLePred38 T ω (B.map (matrixDef_8 ω (ε 1 • t))) := artin_galois_prop_of_matrix_lem_4 (ε 1 • t) hBs
  have h_le_hyp_14208 : B.map (matrixDef_8 ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_step_hyp_1302).trans (artin_galois_le_of_matrix_lem _)
  have h_mem_hyp_1020 : T.tensorPower 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.submodule_lt_lem_10 1 _ Closed2.convex_measure_le_lem_3976
  have hPs : IsMatrixLePred38 T ω (T.tensorPower 1 (T.o.pow (κ' × D))) := fun a =>
    CoreArithmeticNs3168.core_arithmetic_le_of_matrix_lem_88 (T := T) 1 _
  have h_step_hyp_27410 : T.tensorPower 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.polynomial_rings_le_lem_388 1 zero_le_one _ Closed2.convex_measure_le_lem_3976
  have hm1 : (matrixMatrixDef_244 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t))) ⊓ u κ' = matrixMatrixDef_244 T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ h_step_hyp_22062]
    have e : (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans h_le_hyp_13164)
    rw [e, sup_bot_eq]
  have matrix_linear_eq_zero_lem_508 : (matrixMatrixDef_244 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ h_le_hyp_13164]
    have e : matrixMatrixDef_244 T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans h_step_hyp_22062) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.tensorPower 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.tensorPower 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have witt_subspace_eq_zero_lem_174 : T.rel ((B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t))) (T.tensorPower 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ≤ T.tensorPower 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf h_le_hyp_3370 h_le_hyp_13164
    rw [MatrixLinearNs938.matrix_linear_le_lem_34 _ (show (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ⊓ (T.tensorPower 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (matrixDef_8 ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      MatrixLinearNs938.matrix_linear_eq_zero_lem_1078]
  rw [witt_subspace_eq_of_prime_lem_8 T ω hT hε hu hu' _ _ h_mem_hyp_390 hXs h_le_hyp_14208 h_mem_hyp_1020 hPs h_step_hyp_27410, hX, hm1, matrix_linear_eq_zero_lem_508, hp1, witt_subspace_eq_zero_lem_174, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : CoreArithmeticNs226 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (val_fld_6550 : ArtinGaloisStableNs (h.A.pl p.1.P).T h.ω p.1.P p.1.prime_eventually_lem u f)

theorem artin_galois_prop_of_ideal_matrix_lem (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.artinGaloisDef_56 ((h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S)).map (matrixDef_8 h.ω (ε 1 • t))) =
      (f : ℝ) * val_fld_6550.T'.artinGaloisDef_56 (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) := by
  classical
  haveI : p.1.prime_eventually_lem.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.MatrixLinearNs p.1.P := h.matrix_eq_of_prime_lem_10 p.1.P
  have matrix_eq_zero_lem_168 := Ext.artin_galois_eq_of_ideal_prime_lem_8 h p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S
  have h_eq_hyp_7758 := (h.A.prop_fld_224 p.1.P (h.e κ S)).1
  have hBs := h.artin_galois_prop_of_prime_lem_58 p.1.P S
  have h_step_hyp_38058 : (f : ℝ) * val_fld_6550.T'.artinGaloisDef_56 (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) =
      ((h.A.pl p.1.P).T.rel (matrixMatrixDef_244 (h.A.pl p.1.P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.tensorPower 1 (u κ'))).toReal := by
    rw [Closed2.artinGaloisDef_56, ← matrix_eq_zero_lem_168, ← val_fld_6550.matrix_fld_8, ← val_fld_6550.prop_fld_88 κ', ← val_fld_6550.combinatorics_graph_mem_lem_310 1 (val_fld_6550.T'.o.pow κ') Closed2.convex_measure_le_lem_3976, val_fld_6550.prop_fld_1316,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [h_step_hyp_38058, Closed2.artinGaloisDef_56]
  congr 1
  exact artin_galois_prop_of_ideal_prime_lem_24 (h.A.pl p.1.P).T h.ω hT hε p.1.prime_eventually_lem val_fld_6550.val val_fld_6550.matrix_linear_prop_lem_254 val_fld_6550.val_fld_5942 prop_fld_734 hε0 hu hu' t _
    h_eq_hyp_7758.1 hBs h_eq_hyp_7758.2.1

end AnalyticZeroFree.Field.ArtinGaloisClosedNs2
