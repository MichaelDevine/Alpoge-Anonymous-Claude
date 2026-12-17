module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Convex.ConvexMeasureIntegrable2
public import Proofs.Convex.ConvexMatrixTendstoMem2
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

theorem eq_of_matrix_lem_46 (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    aux_sym_9362 R (Matrix.fromCols a b) = Matrix.fromCols (aux_sym_9362 R a) (aux_sym_9362 R b) := by
  ext i j
  cases j <;> rfl

theorem aux_eq_lem_6235 (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : aux_sym_2340 ι κ = matrixDef_26 ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [aux_sym_2340, matrixDef_26]

theorem aux_eq_lem_14374 (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    aux_sym_9362 R (aux_sym_2340 ι κ) = matrixDef_26 R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [aux_sym_9362, aux_sym_2340, matrixDef_26]

theorem matrix_eq_lem_164 {A : aux_sym_279} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (aux_sym_223.aux_lem_29874 (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.aux_sym_3447 P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem aux_ne_lem_239 (T : aux_sym_223) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.aux_sym_9569 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (aux_sym_223.aux_lem_29874 (T := T) (ι := ι)).1.aux_eq_lem_9031 (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.aux_le_lem_5168 hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem le_of_matrix_lem_24 {A : aux_sym_279} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.aux_sym_332 ((A.aux_sym_2528 P S).map t) ≤ aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map (aux_sym_9362 _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.aux_sym_6126 ⊤ with hS₂
  have h_step_8840 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (aux_sym_223.aux_lem_29874 (T := T) (ι := κ)).1.1
  have h_step_5657 : S₂.map (aux_sym_9362 ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro z _
    rw [AuxStruct26.Sub.aux_sym_206]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [AuxStruct26.Sub.aux_iff_lem_1132]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [eq_of_matrix_lem_46, aux_sym_573]
      funext k
      simp only [Pi.add_apply, aux_sym_9294, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ h_step_8840, _root_.one_smul]
      · intro b _ hb
        simp only [aux_sym_9362, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have h_step_25462 : aux_sym_9362 (aux_sym_7243 P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [aux_sym_9362, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have aux_sym_5944 : (A.red P S₂).map (aux_sym_9362 (aux_sym_7243 P) u) = (A.red P S).map (aux_sym_9362 (aux_sym_7243 P) t) := by
    rw [hS₂, A.aux_sym_1430, aux_sym_279.aux_sym_8649, hu, eq_of_matrix_lem_46, h_step_25462, AuxStruct26.Sub.matrix_eq_lem_72,
      AuxStruct26.Sub.matrix_eq_lem_244, sup_bot_eq]
  have h_step_18989 : (A.aux_sym_2528 P S₂).map u = (A.aux_sym_2528 P S).map t ⊔ T.aux_sym_9569 1 (T.o.pow κ) := by
    rw [hS₂, A.fld_2377, aux_sym_279.aux_eq_lem_9487, hu, AuxStruct26.Sub.matrix_eq_lem_72, matrix_eq_lem_164]
  have key := (A.aux_sym_8319 P u S₂).2
  rw [h_step_5657, aux_sym_279.aux_sym_8649, aux_sym_279.aux_eq_lem_9487, aux_sym_5944, h_step_18989] at key
  set Y := (A.aux_sym_2528 P S).map t with h_step_47949
  set Z := (A.red P S).map (aux_sym_9362 (aux_sym_7243 P) t) with h_step_28647
  set h_step_43473 := T.aux_sym_9569 1 (T.o.pow κ) with h_step_19126
  have hY : Y ≤ T.o.pow κ := AuxNs227.le_of_matrix_lem_27 t (A.fld_288 P S).1.2.1
  have hπ : h_step_43473 ≤ T.o.pow κ := T.aux_sym_2354 1 zero_le_one _ hmem
  have aux_sym_9572 : T.rel (T.o.pow κ) h_step_43473 = T.rel (T.o.pow κ) (Y ⊔ h_step_43473) + T.rel Y h_step_43473 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.aux_eq_lem_15046]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) h_step_43473 ≠ ⊤ := aux_ne_lem_239 T (le_refl (T.o.pow κ))
  have h_step_25190 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) h_step_43473 := by
    have e1 : aux_sym_3844.aux_sym_6360 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.aux_sym_332 (T.o.pow κ) := by
      rw [← aux_sym_279.aux_sym_8649 P (A := A) (ι := κ), A.aux_sym_9838, ← (A.fld_288 P ⊤).2, aux_sym_279.aux_eq_lem_9487]
    have f1 := aux_sym_3844.aux_ne_lem_71 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ h_step_43473) ≠ ⊤ := ne_top_of_le_ne_top f2 (aux_sym_9572 ▸ le_self_add)
  have hle : T.rel Y h_step_43473 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ h_step_43473) + T.rel Y h_step_43473 ≤ T.rel (T.o.pow κ) (Y ⊔ h_step_43473) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ h_step_43473) + T.rel Y h_step_43473 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← aux_sym_9572, ← h_step_25190, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ h_step_43473) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) hle

theorem le_of_matrix_lem_47 {A : aux_sym_279} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow κ)).aux_sym_254 t := by
  rw [matrix_eq_lem_164, matrix_eq_lem_164, ← AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_195]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (AuxNs227.le_of_matrix_lem_27 t le_rfl)

theorem eq_of_matrix_lem_274 {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.AuxNs94 X)
    (t : Matrix κ ι ℤ) (hπ : T.aux_sym_9569 1 (T.o.pow ι) ≤ (T.aux_sym_9569 1 (T.o.pow κ)).aux_sym_254 t) :
    T.aux_sym_332 X = T.aux_sym_332 (X.map t) + T.aux_sym_332 (X ⊓ (T.aux_sym_9569 1 (T.o.pow κ)).aux_sym_254 t) := by
  set h_step_42728 := T.aux_sym_9569 1 (T.o.pow ι) with h_step_29517
  set h_step_14116 := T.aux_sym_9569 1 (T.o.pow κ) with h_step_36765
  set W := X ⊓ h_step_14116.aux_sym_254 t with hW
  have h1 : X ⊓ h_step_42728 ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X h_step_42728 = T.rel (X.map t) h_step_14116 + T.rel W h_step_42728 := by
    rw [← T.fld_2898 X h_step_42728, T.rel_add h1 h2, T.fld_2898 X, T.eq_of_matrix_lem_12]
    congr 1
    apply T.aux_eq_lem_146
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X h_step_42728 ≠ ⊤ := aux_ne_lem_239 T hX.2.1
  have ha : T.rel (X.map t) h_step_14116 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W h_step_42728 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X h_step_42728).toReal = (T.rel (X.map t) h_step_14116).toReal + (T.rel W h_step_42728).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem le_of_matrix_lem_111 {A : aux_sym_279} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.aux_sym_332 (A.aux_sym_2528 P S ⊓ ((A.pl P).T.aux_sym_9569 1 ((A.pl P).T.o.pow κ)).aux_sym_254 t) ≤
      aux_sym_3844.aux_sym_6360 (M := (A.res P).M) (A.red P S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 (aux_sym_7243 P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.aux_sym_6126 ⊤ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ u') ⊥ with hK
  have hA := le_of_matrix_lem_24 P (aux_sym_2340 ι κ) K
  have h_step_29091 : A.aux_sym_2528 P K = (A.aux_sym_2528 P S).aux_sym_6126 (T.o.pow κ) ⊓ AuxStruct26.Sub.aux_sym_254 u' ⊥ := by
    rw [hK, show S.aux_sym_6126 ⊤ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ u') ⊥ = aux_sym_279.aux_decl_255 u' (S.aux_sym_6126 ⊤) from rfl,
      aux_sym_279.of_matrix_lem_71 P u' _, A.fld_2377, aux_sym_279.aux_eq_lem_9487]
  have h1 : A.aux_sym_2528 P S ⊓ (T.aux_sym_9569 1 (T.o.pow κ)).aux_sym_254 t ≤ (A.aux_sym_2528 P K).map (aux_sym_2340 ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [h_step_29091, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    have h_step_51427 : x ∈ (A.aux_sym_2528 P S).1 := AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_left hx
    have hxt : x ∈ ((T.aux_sym_9569 1 (T.o.pow κ)).aux_sym_254 t).1 := AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_right hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, matrix_eq_lem_164, AuxStruct26.Sub.aux_sym_206] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [AuxStruct26.Sub.aux_sym_206]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.aux_sym_2528 P S).aux_sym_6126 (T.o.pow κ)).1 := by
        rw [AuxStruct26.Sub.aux_iff_lem_1132]
        exact ⟨h_step_51427, hy⟩
      have aux_sym_3668 : Sum.elim x y ∈ (AuxStruct26.Sub.aux_sym_254 u' (⊥ : T.Sub κ)).1 := by
        rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_573]
        show aux_sym_47 T.W t x + aux_sym_47 T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [aux_sym_7709, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [AuxStruct26.Sub.aux_eq_lem_33]
      exact ⟨hm1, aux_sym_3668⟩
    · rw [aux_eq_lem_6235, aux_eq_lem_2384]
      rfl
  have h2 : (A.red P K).map (aux_sym_9362 (aux_sym_7243 P) (aux_sym_2340 ι κ)) ≤
      A.red P S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 (aux_sym_7243 P) t) ⊥ := by
    have hK' := aux_sym_279.le_of_matrix_lem_131 P u' (S.aux_sym_6126 ⊤) ⊥
    rw [A.aux_sym_1430, aux_sym_279.aux_sym_8649, aux_sym_279.aux_eq_lem_8812] at hK'
    refine (AuxStruct26.Sub.aux_lem_91 _ hK').trans ?_
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.aux_sym_206] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have aux_sym_10234 : z ∈ ((A.red P S).aux_sym_6126 ⊤).1 := AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_left hz
    have hz2 : z ∈ (AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 (aux_sym_7243 P) u') ⊥).1 := AuxStruct26.Sub.aux_iff_lem_16.1 inf_le_right hz
    rw [AuxStruct26.Sub.aux_eq_lem_33]
    rw [AuxStruct26.Sub.aux_iff_lem_1132] at aux_sym_10234
    rw [AuxStruct26.Sub.iff_of_matrix_lem, eq_of_matrix_lem_46, aux_sym_573] at hz2
    have hpr : aux_sym_47 (A.res P).M.W (aux_sym_9362 (aux_sym_7243 P) (aux_sym_2340 ι κ)) z = fun i => z (.inl i) := by
      rw [aux_eq_lem_14374, aux_eq_lem_2384]
    rw [hpr]
    have h0 : aux_sym_9362 (aux_sym_7243 P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [aux_sym_9362, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, aux_sym_2933, add_zero] at hz2
    have aux_sym_3668 : (fun i => z (.inl i)) ∈ (AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 (aux_sym_7243 P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [AuxStruct26.Sub.iff_of_matrix_lem]
      exact hz2
    exact ⟨aux_sym_10234.1, aux_sym_3668⟩
  have hW : T.aux_sym_332 (A.aux_sym_2528 P S ⊓ (T.aux_sym_9569 1 (T.o.pow κ)).aux_sym_254 t) ≤ T.aux_sym_332 ((A.aux_sym_2528 P K).map (aux_sym_2340 ι κ)) :=
    ENNReal.toReal_mono (aux_ne_lem_239 T (AuxNs227.le_of_matrix_lem_27 _ (A.fld_288 P K).1.2.1))
      (T.aux_le_lem_5168 h1 _)
  exact hW.trans (hA.trans ((aux_sym_3844.aux_sym_4351 (M := (A.res P).M)).monotone h2))

theorem eq_of_matrix_lem_392 {A : aux_sym_279} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map (aux_sym_9362 _ t)) = (A.pl P).T.aux_sym_332 ((A.aux_sym_2528 P S).map t) := by
  apply le_antisymm
  · have hsplit := aux_sym_3844.eq_of_matrix_lem_354 (M := (A.res P).M) (aux_sym_9362 (aux_sym_7243 P) t) (A.red P S)
    have hrk := eq_of_matrix_lem_274 (A.fld_288 P S).1 t (le_of_matrix_lem_47 P t)
    have hk := le_of_matrix_lem_111 P t S
    have hlg : aux_sym_3844.aux_sym_6360 (M := (A.res P).M) (A.red P S) = (A.pl P).T.aux_sym_332 (A.aux_sym_2528 P S) := by
      rw [A.aux_sym_9838, (A.fld_288 P S).2]
    linarith
  · exact le_of_matrix_lem_24 P t S

end aux_sym_9833
