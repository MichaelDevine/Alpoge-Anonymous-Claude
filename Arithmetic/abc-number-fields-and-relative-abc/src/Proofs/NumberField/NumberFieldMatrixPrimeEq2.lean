import Proofs.NumberField.NumberFieldMatrixLog12
import Proofs.NumberField.NumberFieldPolyMatrixLe14
import Proofs.Matrix.MatrixDetFinsetEq2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1596
open AuxStruct26 AuxStruct26.Sub aux_sym_223 aux_sym_10033 aux_sym_4249.AuxNs4796

variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_7196 : A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (AuxNs2181.aux_eq_lem_7948 AuxNs2181.aux_lem_25738 (A.B.fld_288 ℓ ⊥).1 bot_le
    (by rw [(A.B.fld_288 ℓ ⊥).2, AuxNs2181.aux_eq_zero_lem_1615, aux_sym_3844.aux_eq_zero_lem_1398])).symm

theorem eq_of_matrix_lem_133 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) = (A.B.aux_sym_2528 ℓ S).map t := by
  refine le_antisymm ?_ (AuxNs6017.aux_sym_6195 A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      aux_sym_9362 A.F (a * b) = aux_sym_9362 A.F a * aux_sym_9362 A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : aux_sym_9362 A.F s * aux_sym_9362 A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - aux_sym_9362 A.F t * aux_sym_9362 A.F s = aux_sym_9362 A.F (1 - t * s) := by
    rw [← mul,
      ← show aux_sym_9362 A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [aux_eq_lem_11470 h', aux_eq_lem_11470 h, A.B.aux_sym_4424, e, ← top_inf_eq (AuxStruct26.Sub.aux_sym_254 _ ⊥), A.B.aux_sym_4424,
      aux_eq_lem_7196]
  exact inf_le_inf_right _ inf_le_right

theorem nnreal_le_lem_45 {z : A.M.F} (hz : A.AuxNs1526 z) (q : ℕ) (R j : ℝ) :
    (A.aux_sym_68 ℓ).T.aux_sym_9569 (j * q) (A.B.aux_sym_2528 ℓ (z.step (R - j))) ≤
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (R * q) ((A.aux_sym_68 ℓ).fld_2693 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [aux_sym_6440.aux_sym_8603]
    · rw [aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.aux_sym_2528 ℓ S ∈ (A.aux_sym_68 ℓ).T.C Unit := fun S => (A.B.fld_288 ℓ S).1.1
  have lub := ((A.aux_sym_68 ℓ).fld_791 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, aux_lem_19528 _ _ (mem _),
    aux_sym_4375 _ ((A.aux_sym_68 ℓ).T.aux_sym_7336 _ _ (mem _)) ((A.aux_sym_68 ℓ).T.fld_1412 _ ((A.aux_sym_68 ℓ).fld_2693 _).pt.2)]
  refine le_trans ((aux_sym_4375 _ (mem _) (mem _)).2 ((A.B.aux_sym_2528 ℓ).mono step)) ?_
  rwa [A.B.fld_2772]

theorem nnreal_le_lem_22 {z : A.M.F} (hz : A.AuxNs1526 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.aux_sym_2528 ℓ (aux_sym_3244 fun j : Fin e => z.step (R - j))).map (aux_sym_8762 (u, u') e) ≤
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (R * padicValInt ℓ u) ((A.aux_sym_68 ℓ).fld_2693 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine aux_sym_9938 (i := ()) fun j => aux_mem_lem_1645 (a := u ^ (j : ℕ)) (nnreal_le_lem_45 A ℓ hz _ R j ?_) _
  rw [AuxNs6017.finset_lem_87] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.aux_sym_2528 ℓ (z.step (R - j))).1 :=
    aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.aux_sym_3447 ℓ _ (A.B.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrix_mem_lem_7 coord _

variable {A} {k : ℕ} (E : A.B.AuxNs3693 k) {p : ℤ × ℤ}

theorem aux_ne_zero_lem_869 (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    auxDef_8944 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((auxDef_8944 E v p : ℤ) : A.F) = E.aux_sym_378 v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [auxDef_8944, aux_sym_10033.AuxStruct29.aux_sym_378, E.cast, aux_sym_9362]
    rw [← cast, h, Int.cast_zero])

theorem nnreal_le_lem_75 (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.aux_sym_2528 ℓ (E.aux_decl_973 e)).map (aux_sym_8762 p e) ≤ (A.aux_sym_68 ℓ).T.aux_sym_9569 (E.R v * padicValInt ℓ (auxDef_8944 E v p))
      ((A.aux_sym_68 ℓ).fld_2693 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.aux_decl_973 e ≤
      (aux_sym_3244 fun j : Fin e => (E.z v).step (E.R v - j)).map (aux_sym_9362 A.F (matrixDef_277 (E.aux_sym_9587 v) e)) := by
    rw [show aux_sym_9362 A.F (matrixDef_277 (E.aux_sym_9587 v) e) = matrixDef_277 (aux_sym_9362 A.F (E.aux_sym_9587 v)) e from
      eq_of_matrix_ring_hom_lem_38 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (aux_lem_91 _ ((A.B.aux_sym_2528 ℓ).mono le)).trans ?_
  rw [eq_of_matrix_lem_133 A ℓ (matrix_eq_of_det_lem_5 (E.one v) e), aux_eq_lem_195, of_matrix_lem_360]
  exact nnreal_le_lem_22 A ℓ (E.fin v) (aux_ne_zero_lem_869 E hp v) _ _ e

variable (A)

theorem le_of_matrix_lem_169 {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toAuxStruct53.AuxNs457 S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.aux_sym_2528 ℓ S).map t ≤ (A.aux_sym_68 ℓ).T.aux_sym_9569 ϑ n.pt.1) :
    ϑ * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t)) - A.B.aux_sym_7820 ℓ (S.map (aux_sym_9362 A.F t)) n ≤
        (A.B.matrixEnnrealNnrealDef_2 ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.fld_288 ℓ (S.map (aux_sym_9362 A.F t))
  have low := aux_le_lem_7345 (φ := 0) pure (aux_mem_lem_1060 ϑ n.pt.2) (h.trans_eq (AuxStruct26.Sub.aux_eq_lem_16223 _).symm)
    (by rw [neg_zero, aux_eq_lem_845 pure.1]; exact AuxNs6017.aux_sym_6195 A ℓ t S)
    (AuxNs6017.aux_ne_lem_227 A ℓ (A.dg.summable t S hS))
  have shift := aux_eq_lem_15594 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, aux_sym_204, (A.aux_sym_68 ℓ).T.aux_sym_7315 (AuxNs6017.aux_sym_6195 A ℓ t S), ENNReal.toReal_zero] at low
  rw [AuxNs4244.aux_sym_7820, AuxNs4244.matrixEnnrealNnrealDef_2]
  linarith

end AuxNs1596

open AuxStruct26 AuxStruct26.Sub aux_sym_223 AuxNs1596 in
theorem aux_lem_12685 : AuxNs1596 := by
  intro A k E ℓ p v e hp
  refine le_of_matrix_lem_169 A ℓ (AuxNs6017.aux_lem_26930 E e) ((nnreal_le_lem_75 ℓ E hp v e).trans_eq ?_)
  rw [aux_sym_9762.aux_eq_lem_4658, ← aux_lem_19528 _ _ ((A.aux_sym_68 ℓ).T.fld_1412 _ ((A.aux_sym_68 ℓ).fld_2693 _).pt.2), aux_sym_6440.aux_sym_1080,
      NNReal.coe_natCast]
  congr 1
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
