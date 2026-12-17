module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Integration.IntegralIdealRingHom
public import Proofs.Matrix.MatrixIdealAlgHomLe
public import Proofs.Polynomial.PolyMatrixDetEq35
public import Proofs.Matrix.MatrixDetIdealEq2
public import Proofs.Matrix.MatrixPrimeFinset
public import Proofs.Matrix.MatrixIdealRingHomEq
public import Proofs.Matrix.MatrixSubmoduleIdealEq2
public import Proofs.Matrix.MatrixIdealEnnrealEq
public import Proofs.Matrix.MatrixDetRingHomEq23
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem eq_of_matrix_ring_hom_lem_20 {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* aux_sym_7243 P} (u : O) {q e : ℕ} {aux_sym_2199 : Matrix (Fin q) (Fin e) O}
    (h_step_49199 : ∀ i j, ((P : ℕ) : O) ∣ aux_sym_2199 i j -
      (toAuxStruct4 (trunc ℤ q e) * matrixDef_277 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    aux_sym_2199.map ι = matrixDef_76 (aux_sym_439 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) q e := by
  have aux_sym_6395 : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← matrix_eq_of_ring_hom_lem ι u, matrix_eq_of_det_ring_hom_lem_2 ι aux_sym_6395 q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have aux_sym_6778 : (toAuxStruct4 (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← aux_sym_6778]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (aux_sym_7243 P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := h_step_49199 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem sum_le_of_matrix_lem_3 (T : aux_sym_223) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (aux_sym_9184 : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).aux_sym_254 aux_sym_9184) ≤
      ∑ i : Fin q, T.rel S (U.aux_sym_254 (aux_sym_10991 ℤ (fun _ : Unit => i) * aux_sym_9184)) := by
  classical
  rw [AuxStruct26.Sub.aux_lem_486]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.aux_sym_254 (aux_sym_10991 ℤ fun _ : Unit => i)).aux_sym_254 aux_sym_9184) ≤
      ∑ i ∈ s, T.rel S (U.aux_sym_254 (aux_sym_10991 ℤ (fun _ : Unit => i) * aux_sym_9184)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, AuxStruct26.Sub.eq_of_matrix_lem_10, Finset.sum_empty]
      exact le_of_eq (T.aux_sym_7315 le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, AuxStruct26.Sub.eq_of_matrix_lem_9, Finset.sum_insert ha, AuxStruct26.Sub.aux_eq_lem_255]
      set aux_sym_8820 := U.aux_sym_254 (aux_sym_10991 ℤ (fun _ : Unit => a) * aux_sym_9184) with h_step_5195
      set aux_sym_5393 := (s.inf fun i => U.aux_sym_254 (aux_sym_10991 ℤ fun _ : Unit => i)).aux_sym_254 aux_sym_9184 with h_step_5484
      refine (AuxStruct318.aux_le_lem_7259 T.toAuxStruct318 S (S ⊓ aux_sym_8820) (aux_sym_8820 ⊓ aux_sym_5393)).trans ?_
      rw [T.fld_2898]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm aux_sym_8820 aux_sym_5393]
      exact AuxStruct318.aux_le_lem_8682 T.toAuxStruct318 S aux_sym_5393 aux_sym_8820
  exact key Finset.univ

theorem le_of_matrix_lem_150 (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (AuxStruct26.Sub.aux_lem_91 g ho).trans ?_
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  rw [AuxStruct26.Sub.aux_sym_206] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, aux_sym_9294]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

theorem sum_le_lem_185 {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)} (Z : aux_sym_5890 B ι R) (𝔟 : AuxNs4727 M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_step_53491 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.aux_sym_332 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) q e)) := by
  classical
  obtain ⟨aux_sym_2199, V, L, h_step_54047, h_step_47016, h_step_49199, -⟩ := matrix_le_of_prime_lem (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.aux_sym_2528 (𝔟.b e) with h_step_38171
  have hSP : B.T.AuxNs94 S := (B.fld_288 (𝔟.b e)).1
  set X := B.aux_decl_385 aux_sym_2199 S with h_step_47152
  have h_step_10594 : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.fld_1412 κ (B.T.aux_sym_2712 κ)
  set U : B.T.Sub Unit := B.T.aux_sym_9569 (E : ℝ) (B.T.o.pow Unit) with hU
  have h_step_5948 : ∀ i : Fin q, B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (aux_sym_10991 ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.eq_of_matrix_lem_361, B.eq_of_matrix_lem_531]
    congr 1
    ext k j
    have hij := congrFun (congrFun h_step_54047 i) j
    simp only [matrixDef_32] at hij
    simp only [aux_sym_8762, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, aux_sym_10991]
    rfl
  have aux_sym_2202 : ∀ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.aux_sym_332 ∧
      B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1)) with h_step_23368
    have hIP : B.T.AuxNs94 I := (B.fld_288 _).1
    have h_step_55794 : B.T.aux_sym_332 I = 𝔟.aux_sym_332 := by
      rw [h_step_23368, (B.fld_288 _).2, 𝔟.aux_sym_5305 (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.aux_sym_332 := h_step_55794 ▸ ENNReal.toReal_nonneg
    have hY : B.aux_decl_385 (aux_sym_8762 (s, 1) e) S ≤ I := by
      refine (B.aux_sym_6195 (aux_sym_8762 (s, 1) e) (𝔟.b e)).trans (B.aux_sym_2528.monotone ?_)
      have aux_sym_10077 : (toF (𝔽 := 𝔽) (aux_sym_8762 (s, 1) e) : Matrix Unit (Fin e) 𝔽) = aux_sym_8762 (algebraMap O 𝔽 s, 1) e := by
        rw [toF, eq_of_ring_hom_lem_368, map_one]
      rw [aux_sym_10077]
      exact le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 (algebraMap O 𝔽 s, 1) e)) e
    have hsum := aux_sym_4249.AuxNs4651.ennreal_eq_lem_11 (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_step_55794] at hsum
    have aux_sym_8036 : B.T.rel I (B.aux_decl_385 (aux_sym_8762 (s, 1) e) S ⊔ B.T.aux_sym_9569 (E : ℝ) I) +
        B.T.rel (B.aux_decl_385 (aux_sym_8762 (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 aux_sym_8036
    refine ⟨?_, h2⟩
    have h_step_12769 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_step_12769
    have hle : B.iInfDef_5 𝔟 s E ≤ (B.T.rel I (B.aux_decl_385 (aux_sym_8762 (s, 1) e) S ⊔ B.T.aux_sym_9569 (E : ℝ) I)).toReal := by
      unfold iInfDef_5
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have aux_sym_10077 : ∀ i : Fin q, B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.aux_sym_254 (aux_sym_10991 ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [h_step_5948 i, AuxStruct318.eq_of_matrix_lem_12 B.T.toAuxStruct318]
  set aux_sym_4879 := B.T.aux_sym_9569 (E : ℝ) (B.T.o.pow (Fin q)) with h_step_18648
  set C' := B.T.aux_sym_9569 ((E : ℝ) - w) (B.T.o.pow (Fin q)) with h_step_29206
  have h_step_6070 : U.pow (Fin q) = aux_sym_4879 := by
    rw [hU, h_step_18648, aux_sym_223.aux_eq_lem_16223, aux_sym_223.aux_lem_31648 (T := B.T) _ (by simpa [aux_sym_223.aux_eq_lem_16223] using h_step_10594 Unit)]
  have hBC : aux_sym_4879 ∈ B.T.C (Fin q) := B.T.aux_sym_7336 _ _ (h_step_10594 _)
  have hXC : X ∈ B.T.C (Fin q) := B.matrix_fld_21 aux_sym_2199 S hSP.1
  have aux_sym_5944 : X ⊓ aux_sym_4879.aux_sym_254 V ≤ C' := by
    set aux_sym_4529 := X ⊓ aux_sym_4879.aux_sym_254 V with h_step_28647
    have hZC : aux_sym_4529 ∈ B.T.C (Fin q) := B.T.aux_sym_1331 V X hXC aux_sym_4879 hBC
    have h_step_14523 : aux_sym_4529.map V ≤ aux_sym_4879 := AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_step_19795 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have aux_sym_1276 : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [aux_sym_1276, padicValInt.of_nat]
    have hell : AuxStruct26.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        aux_sym_4529 = B.T.aux_sym_9569 (w : ℝ) aux_sym_4529 := by
      rw [B.aux_lem_13515 aux_sym_4529 hZC _ hc0, h_step_19795]
    have h_step_38512 : B.T.aux_sym_9569 (w : ℝ) aux_sym_4529 ≤ aux_sym_4879 := by
      rw [← hell, ← h_step_47016, ← AuxStruct26.Sub.aux_eq_lem_195 L V aux_sym_4529]
      refine (AuxStruct26.Sub.aux_lem_91 L h_step_14523).trans ?_
      rw [h_step_18648, ← aux_sym_223.aux_sym_10593 (T := B.T) _ L (h_step_10594 _)]
      exact (aux_sym_223.aux_sym_4375 (T := B.T) _ (B.T.matrix_fld_28 L _ (h_step_10594 _)) (h_step_10594 _)).2
        (le_of_matrix_lem_150 B.T L le_rfl)
    have h2 : B.T.aux_sym_9569 (w : ℝ) C' = aux_sym_4879 := by
      rw [h_step_29206, h_step_18648, ← aux_sym_223.aux_lem_19528 (T := B.T) _ _ (h_step_10594 _)]; congr 1; ring
    refine (aux_sym_223.aux_sym_4375 (T := B.T) (w : ℝ) hZC (B.T.aux_sym_7336 _ _ (h_step_10594 _))).1 ?_
    rw [h2]; exact h_step_38512
  have hrel : B.T.rel X C' ≤ B.T.rel X (aux_sym_4879.aux_sym_254 V) := by
    rw [← B.T.fld_2898 X (aux_sym_4879.aux_sym_254 V)]
    exact AuxStruct318.aux_le_lem_9646 B.T.toAuxStruct318 X aux_sym_5944
  have aux_sym_5406 : B.T.rel X (aux_sym_4879.aux_sym_254 V) ≤
      ∑ i : Fin q, B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← h_step_6070]
    refine (sum_le_of_matrix_lem_3 B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (aux_sym_10077 i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (aux_sym_2202 i).2
  have h_step_51372 : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (AuxStruct26.Sub.aux_lem_91 aux_sym_2199 ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.matrix_fld_23 aux_sym_2199)
  have hconv := aux_sym_223.convex_lem_18 (T := B.T) hXC h_step_51372
  set t : ℝ := (E : ℝ) - w with h_step_40009
  have aux_sym_799 : 1 ≤ t := by rw [h_step_40009]; linarith
  have h_step_51221 : B.T.aux_sym_3447 X 0 = 0 := by
    unfold aux_sym_223.aux_sym_3447
    rw [aux_sym_223.aux_eq_lem_845 (T := B.T) (h_step_10594 _), B.T.aux_sym_7315 h_step_51372]; rfl
  have h_step_53892 : t * B.T.aux_sym_3447 X 1 ≤ B.T.aux_sym_3447 X t := by
    have aux_sym_9449 : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one aux_sym_9449]; exact aux_sym_799
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 aux_sym_9449.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, h_step_51221] at this
    rw [one_div_mul_cancel aux_sym_9449.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this aux_sym_9449.le
    rw [← mul_assoc, mul_one_div_cancel aux_sym_9449.ne', one_mul] at h3
    exact h3
  have aux_sym_5952 : aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) q e)) =
      B.T.aux_sym_3447 X 1 := by
    rw [← eq_of_matrix_ring_hom_lem_20 u h_step_49199]
    exact Z.matrix_fld_26 aux_sym_2199 (𝔟.b e)
  have h_step_54013 : t * B.T.aux_sym_3447 X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine h_step_53892.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (aux_sym_2202 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans aux_sym_5406)
  have h_step_33816 : ∑ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.aux_decl_385 (aux_sym_8762 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.aux_sym_332 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (aux_sym_2202 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [aux_sym_5952]
  linarith

theorem sum_le_lem_47 {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)} (Z : aux_sym_5890 B ι R) {𝔟 : AuxNs4727 M}
    (h : 𝔟.AuxNs586) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.aux_sym_332 + E * Z.aux_sym_61 𝔟 ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := matrix_le_of_prime_lem (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_step_21501
  set x : OnePoint (aux_sym_7243 P) := ((ι u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with hx
  have hρ : 0 ≤ 𝔟.aux_sym_332 := by
    rw [← 𝔟.aux_sym_5305 (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.fld_288 _).2]
    exact ENNReal.toReal_nonneg
  have h_step_26621 : 0 ≤ Z.aux_sym_61 𝔟 x q := Z.aux_lem_29087 h x q
  have aux_sym_5952 : aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) ≤ q * 𝔟.aux_sym_332 := by
    have := h_step_26621; unfold aux_sym_5890.aux_sym_61 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_step_53491 | h_step_53491
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_step_53491.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.aux_sym_61 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) h_step_26621
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg aux_sym_2439 hρ)
    calc ∑ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.aux_sym_332 :=
          Finset.sum_le_sum fun i _ => B.aux_le_lem_1558 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.aux_sym_332 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.aux_sym_332 + E * Z.aux_sym_61 𝔟 x q := by nlinarith
  · have h_step_18402 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_step_53491
    have key := fun e => B.sum_le_lem_185        Z 𝔟 u hq E e h_step_18402
    have hlim := Z.tendsto_nhds_lem_156 𝔟              x q
    have hle : ∑ i : Fin q, B.iInfDef_5 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.aux_sym_332 - ((E : ℝ) - w) * aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.aux_sym_332)) key
    have h_step_54908 : (w : ℝ) * aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.aux_sym_332 := by
      rcases le_or_gt 0 (aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q)) with h_step_35628 | h_step_35628
      · calc (w : ℝ) * aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) ≤ (2 * q) * (q * 𝔟.aux_sym_332) :=
              mul_le_mul hw' aux_sym_5952 h_step_35628 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.aux_sym_332 := by ring
      · have : (w : ℝ) * aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_step_35628.le
        nlinarith [mul_nonneg (mul_nonneg aux_sym_2439 aux_sym_2439) hρ]
    unfold aux_sym_5890.aux_sym_61
    nlinarith

end AuxNs281
end aux_sym_9833.Field
