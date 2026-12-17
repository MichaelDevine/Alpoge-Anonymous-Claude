import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Measure.MeasureMatrixDetEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero2
import Proofs.Matrix.MatrixSubmoduleFinsetEq2
import Proofs.Measure.MeasureTendstoEventually7
import Proofs.NumberField.NumberFieldPolyMatrix34

section

open scoped ENNReal
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]

private theorem matrix_eq_lem_199 (b : Basis n R S) (c : S) :
    aux_decl_46 b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [aux_decl_46, h, Matrix.one_apply]

private theorem matrix_lem_56 [Fintype ι] (b : Basis n R S) (c c' : S) :
    aux_decl_46 b (c • (1 : Matrix ι ι S)) * aux_decl_46 b (c' • (1 : Matrix ι ι S)) =
      aux_decl_46 b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrix_eq_lem_199, matrix_eq_lem_199, matrix_eq_lem_199, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem matrix_alg_hom_eq_lem_4 [Fintype ι] (b : Basis n R S) (r : R) :
    aux_decl_46 b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrix_eq_lem_199, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem aux_eq_lem_6228 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem eq_of_matrix_lem_262 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : aux_sym_9362 ℚ (aux_decl_46 ω t) = aux_decl_46 b (aux_sym_137 t) := by
  ext k i
  simp only [aux_sym_9362, aux_decl_46, aux_sym_137, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, aux_eq_lem_6228 ω b hb]

end Cast

private theorem matrix_eq_lem_30 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [aux_sym_137, h]

private theorem matrix_lem_40 {ι : Type} [DecidableEq ι] (q : ℤ) :
    aux_sym_9362 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : aux_sym_279} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem matrix_eq_lem_100 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.aux_sym_2528 ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.aux_sym_2528 ℓ S).aux_sym_254 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.aux_sym_4424 ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrix_lem_40, AuxStruct26.Sub.eq_of_matrix_lem_911 (Int.cast_ne_zero.2 hq).isUnit, AuxStruct26.Sub.aux_lem_27450,
      top_inf_eq,
    aux_sym_4249.aux_sym_279.aux_eq_lem_9487] at h

private theorem eq_of_matrix_lem_695 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (S : A.M.Sub κ)
    (ht : S.map (aux_sym_9362 ℚ t) = S) (hs : S.map (aux_sym_9362 ℚ s) = S) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have h_step_10031 : (A.aux_sym_2528 ℓ S).map t ≤ A.aux_sym_2528 ℓ S := (A.aux_sym_6195 ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.aux_sym_2528 ℓ S).map s ≤ A.aux_sym_2528 ℓ S := (A.aux_sym_6195 ℓ s S).trans_eq (by rw [hs])
  have h_step_51372 : A.aux_sym_2528 ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.fld_288 ℓ S).1).2.1
  have h_step_31735 : (A.aux_sym_2528 ℓ S).map t = A.aux_sym_2528 ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf h_step_10031 (AuxStruct26.Sub.aux_lem_91 t h_step_51372)) ?_
    have hc : (A.aux_sym_2528 ℓ S).aux_sym_254 t ≤ (A.aux_sym_2528 ℓ S).aux_sym_254 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← AuxStruct26.Sub.aux_eq_lem_255]
      exact AuxStruct26.Sub.aux_lem_427 t (AuxStruct26.Sub.iff_of_matrix_lem_7.1 hXs)
    have aux_sym_7472 : (A.pl ℓ).T.o.pow κ ⊓ (A.aux_sym_2528 ℓ S).aux_sym_254 t ≤ A.aux_sym_2528 ℓ S :=
      (inf_le_inf_left _ hc).trans (matrix_eq_lem_100 ℓ hq S).ge
    rw [inf_comm, ← AuxStruct26.Sub.eq_of_matrix_lem_378]
    exact AuxStruct26.Sub.aux_lem_91 t aux_sym_7472
  rw [aux_sym_4249.aux_sym_279.matrixEnnrealNnrealDef_2, ht]
  refine AuxNs2399.aux_eq_lem_146 (A.pl ℓ).T.toAuxStruct318 ?_
  rw [inf_eq_right.2 h_step_10031, h_step_31735]

private theorem ennreal_eq_of_matrix_lem_2 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (aux_sym_1270 : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (aux_sym_9362 ℚ t) = S) :
    A.matrixEnnrealNnrealDef_2 ℓ s S + A.matrixEnnrealNnrealDef_2 ℓ t S = ENNReal.ofReal (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 S) := by
  have aux_sym_5181 : AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ s) ⊥ ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ s) (AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) ⊥) :=
          AuxStruct26.Sub.aux_lem_427 _ bot_le
      _ = AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (t * s)) ⊥ := by
          rw [AuxStruct26.Sub.aux_eq_lem_255]
          congr 1
          ext i j
          simp [aux_sym_9362, Matrix.mul_apply]
      _ = ⊥ := by
        rw [aux_sym_1270, matrix_lem_40, AuxStruct26.Sub.eq_of_matrix_lem_911 (Int.cast_ne_zero.2 hq).isUnit,
            AuxStruct26.Sub.aux_lem_27450]
  have h := aux_sym_4249.aux_sym_279.of_matrix_lem_37 ℓ s t S
  have h_step_5657 : aux_sym_4249.aux_sym_279.aux_sym_4418 t S = S := ht
  have aux_sym_3753 : A.matrixEnnrealNnrealDef_2 ℓ (1 : Matrix κ κ ℤ) S = 0 := aux_sym_4249.aux_sym_279.eq_zero_of_matrix_lem_19 ℓ (Matrix.mul_one 1) S
  have h_step_36779 : aux_sym_4249.aux_sym_279.aux_sym_4418 (1 : Matrix κ κ ℤ) S = S := by
    show S.map (aux_sym_9362 ℚ 1) = S
    rw [aux_sym_9362, Matrix.map_one _ Int.cast_zero Int.cast_one, AuxStruct26.Sub.aux_lem_78]
  have hk : aux_sym_4249.aux_sym_279.aux_decl_255 s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [aux_sym_5181, inf_bot_eq]
  rw [h_step_5657, hk, aux_sym_4249.aux_sym_279.aux_eq_lem_7196, (A.pl ℓ).T.aux_sym_7315 bot_le, add_zero, hst,
    aux_sym_4249.aux_sym_279.ennreal_eq_of_matrix_lem ℓ hq, aux_sym_3753, zero_add, h_step_36779] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [AuxStruct315 L]

private theorem aux_le_lem_4811 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * AuxStruct315.aux_decl_247 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * AuxStruct315.aux_decl_247 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [AuxStruct315.aux_decl_247]
    linarith
  have h₂ : F y - F x ≤ c * AuxStruct315.aux_decl_247 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [AuxStruct315.aux_decl_247]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem aux_eq_lem_7791 {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (aux_sym_6589 : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * AuxStruct315.aux_decl_247 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ AuxStruct315.aux_decl_247 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ AuxStruct315.aux_decl_247 x y :=
        (AuxStruct315.aux_le_lem_3476 y x).trans_eq (AuxStruct315.aux_eq_lem_10867 y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg aux_sym_6589])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := AuxStruct315.aux_le_lem_7355 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ aux_sym_6589]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem aux_lem_12788 : auxDef_7159 := by
  intro aux_sym_4681 hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with h_step_34025
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [h_step_34025] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [h_step_34025] using h
  obtain ⟨a', ha'⟩ := hdvd
  have h_step_51665 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have aux_sym_6589 : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by
    simp [h_step_34025, padicValInt, Int.natAbs_abs]
  set t := aux_decl_46 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with h_step_26333
  set s := aux_decl_46 ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with h_step_18713
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [h_step_18713, h_step_26333, matrix_lem_56, mul_comm, ← ha', hqc, matrix_alg_hom_eq_lem_4]
  have aux_sym_1270 : t * s = q • 1 := by
    rw [h_step_18713, h_step_26333, matrix_lem_56, ← ha', hqc, matrix_alg_hom_eq_lem_4]
  have h_step_1592 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (aux_sym_9362 ℚ (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [eq_of_matrix_lem_262 ω E.b E.b_eq, matrix_eq_lem_30, ← E.st.map,
        AuxStruct26.Sub.eq_of_matrix_lem_555 hc'.isUnit,
      AuxStruct26.Sub.aux_lem_78]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.matrixEnnrealNnrealDef_2 ℓ s (E.st.e ι S) + A.matrixEnnrealNnrealDef_2 ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S) := by
    intro S
    rw [ennreal_eq_of_matrix_lem_2 ℓ hq hst aux_sym_1270 _ (h_step_1592 a ha S), E.st.aux_sym_6360, hd, mul_assoc]
  have h_step_37713 : ∀ S : E.B.M.Sub ι, A.matrixEnnrealNnrealDef_2 ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have h_step_35528 : ∀ S : E.B.M.Sub ι, A.matrixEnnrealNnrealDef_2 ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (aux_sym_9362 ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (aux_sym_9362 ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.matrixEnnrealNnrealDef_2 ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [eq_of_matrix_lem_695 ℓ hq hwu _ (hu S) (hw' S), eq_of_matrix_lem_695 ℓ hq hwu _ (hu S') (hw' S')]
    exact AuxNs2399.aux_le_lem_5168 _ ((A.aux_sym_2528 ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have h_step_13385 := hmono hst (h_step_1592 a ha) (h_step_1592 a' h_step_51665)
  have h_step_51354 := hmono aux_sym_1270 (h_step_1592 a' h_step_51665) (h_step_1592 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.matrixEnnrealNnrealDef_2 ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.matrixEnnrealNnrealDef_2 ℓ s (E.st.e ι S)).toReal with hG
  have h_step_6425 : Monotone F := fun S S' h => ENNReal.toReal_mono (h_step_37713 S') (h_step_13385 h)
  have h_step_40784 : Monotone G := fun S S' h => ENNReal.toReal_mono (h_step_35528 S') (h_step_51354 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (h_step_35528 S) (h_step_37713 S),
        ENNReal.toReal_ofReal (mul_nonneg hc (aux_sym_3844.aux_le_lem_9167 S))] at h
    rw [aux_sym_3844.aux_eq_lem_4150, ← h, hF, hG]
    ring
  have hlip := aux_le_lem_4811 h_step_6425 h_step_40784 hFG
  have h_step_33896 : ∀ S', E.B.AuxNs457 S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal
        (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 S')),
      aux_sym_3844.aux_eq_lem_4150]
  have key := aux_eq_lem_7791 hc (Nat.cast_nonneg _) hlip _ h_step_33896
      (fun S ε hε => (aux_sym_4681 A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (h_step_37713 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, aux_sym_3844.aux_eq_lem_4150]

end aux_sym_5167.aux_sym_10058

end

section

open scoped Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Matrix AuxNs2956

namespace AuxNs5887

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem matrix_eq_lem_142 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    aux_sym_9362 K (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrankDef_2 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [aux_decl_46, aux_sym_9362, matrixFinrankDef_2, Matrix.one_apply]
  · simp [aux_decl_46, aux_sym_9362, matrixFinrankDef_2, Matrix.one_apply, h]

theorem eq_of_matrix_lem_38 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : aux_decl_46 b (aux_sym_137 t) = aux_sym_9362 ℚ (aux_decl_46 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem sum_eq_of_ring_hom_lem_3 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem of_ring_hom_prime_lem_11 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
    (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrankRingHomDef_2 P ω τ f * matrixFinrankDef_2 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrankRingHomDef_2 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrankRingHomDef_2, matrixFinrankDef_2, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, sum_eq_of_ring_hom_lem_3 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end AuxNs5887

open AuxNs5887 in
theorem aux_lem_26049 : auxDef_6173 := by
  intro hprime aux_sym_9897 A 𝔽 _ _ ω E h_step_34589 π ι _ S
  classical
  obtain ⟨P, h_step_47148⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* aux_sym_7243 P := Pair.aux_sym_81 ⟨P, h_step_47148⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_step_47148
  obtain ⟨f, aux_sym_706, hf⟩ := ring_hom_card_lt_lem (P : ℕ) τ
  obtain ⟨a, b, ha0, aux_sym_989, h_step_1968, hva, hvb, h_step_36208⟩ := finrank_ideal_ne_zero_of_card_lem (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrix_finrank_eq_of_ideal_lem (P : ℕ) ω τ hf h_step_36208
  set V := matrixFinrankRingHomDef_2 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [aux_sym_137, h]
    rw [e, aux_eq_lem_12521, aux_sym_324]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [aux_sym_137, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, aux_eq_lem_12521, aux_sym_324, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have aux_sym_2628 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map
      (aux_sym_9362 ℚ (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (aux_sym_137 (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, eq_of_matrix_lem_38 ω E.b_eq]
  have hstab : ∀ c, AuxNs99 X (matrixFinrankDef_2 ω c) := by
    intro c
    rw [AuxNs99, ← matrix_eq_lem_142]
    refine (A.aux_sym_8319 P _ _).1.trans ?_
    rw [aux_sym_2628]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_step_32430 : ∀ c : 𝓞 𝔽, c ≠ 0 → aux_sym_3844.aux_sym_6360 X - aux_sym_3844.aux_sym_6360
      (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    intro c hc
    have h2 := (A.aux_sym_8319 P (aux_decl_46 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [aux_sym_2628, smul_eq c hc, matrix_eq_lem_142] at h2
    have hidx := aux_sym_9897 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X)
        (B := X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : aux_sym_3844.aux_sym_6360 X = ((A.res P).M.rel X
        (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c))).toReal +
        aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι (aux_sym_7243 P)) ⊗ₖ matrixFinrankDef_2 ω c)) := by
      rw [aux_sym_3844.aux_sym_6360, hsplit, ENNReal.toReal_add (aux_sym_3844.aux_ne_lem_71 _ _) (aux_sym_3844.aux_ne_lem_71 _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * aux_sym_3844.aux_sym_6360 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_step_28955 : aux_sym_3844.aux_sym_6360 X = (finrank ℚ 𝔽 : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    rw [hX, A.aux_sym_9838, E.st.aux_sym_6360, Fintype.card_fin]
  have h_step_37247 : 0 ≤ aux_sym_3844.aux_sym_6360 S := ENNReal.toReal_nonneg
  have aux_sym_10077 : ∀ i : ℕ, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [matrixDef_116, matrixDef_132, hτ]
    | succ i ih =>
      rw [← ih, ← h_step_34589 P (matrixDef_116 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [matrixDef_116, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (ne_of_ring_hom_card_lem (P : ℕ) τ hf i.2 j.2
        (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (ne_of_ring_hom_card_lem (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrix_sum_eq_lem_8 (matrixFinrankDef_2 (K := aux_sym_7243 P) ω) V
      (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (of_ring_hom_prime_lem_11 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (V i))) = L := fun i => aux_sym_10077 i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have aux_sym_9141 : V * matrixFinrankDef_2 (K := aux_sym_7243 P) ω a = 0 := by
    rw [hV, of_ring_hom_prime_lem_11, h_step_1968]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have aux_sym_10764 := matrix_le_lem_30 V X aux_sym_9141 (hstab a)
  have hca := h_step_32430 a ha0
  have aux_sym_8976 := matrix_le_lem_9 X C V hC
  have hcb := h_step_32430 b aux_sym_989
  have h_step_30672 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_step_36569 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast aux_sym_706
  show aux_sym_3844.aux_sym_6360 (X.map (matrixDef_132 ω ⟨P, h_step_47148⟩ ι)) = aux_sym_3844.aux_sym_6360 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * aux_sym_3844.aux_sym_6360 S := by nlinarith
  have h2 : (f : ℝ) * aux_sym_3844.aux_sym_6360 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end aux_sym_5167.aux_sym_10058

end

end
