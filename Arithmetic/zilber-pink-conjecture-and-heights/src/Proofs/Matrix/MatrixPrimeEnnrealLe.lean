module
public import Proofs.Matrix.MatrixEnnrealFinsetEq
public import Proofs.General.EnnrealLe
public import Proofs.Polynomial.PolyMatrixDetEq37
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_2556 {T : aux_sym_223} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).aux_sym_254 (matrixDef_345 v P J N) ≤ U.aux_sym_254 (aux_sym_8762 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_lem_614] at hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem]
  convert hx j using 1
  funext _
  simp [aux_sym_9294, aux_sym_8762, matrixDef_345]

theorem aux_le_lem_7971 {T : aux_sym_223} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.aux_sym_254 (aux_sym_8762 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).aux_sym_254 (matrixDef_345 v P J N) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_lem_614]
  intro j
  have hj := (AuxStruct26.Sub.aux_iff_lem_16.mp (h j)) hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem] at hj
  convert hj using 1
  funext _
  simp [aux_sym_9294, aux_sym_8762, matrixDef_345]

theorem sum_le_of_finset_lem_104 {T : aux_sym_223} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.fld_2898 A ⊤, inf_top_eq, aux_sym_4249.AuxNs2399.aux_eq_zero_lem_1373]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          aux_sym_4249.AuxNs2399.aux_le_lem_7259 _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.fld_2898]
          · have h := aux_sym_4249.AuxNs2399.aux_le_lem_8682 _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem aux_le_lem_2020 {T : aux_sym_223} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (h_step_55945 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.aux_sym_9569 s n).aux_sym_254 e) :
    T.rel (Γ.map e) (T.aux_sym_9569 s n) + T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 e) ≤ T.rel (Γ.map e) (T.aux_sym_9569 (2 * s) n) := by
  have aux_sym_10309 : n ∈ T.C Unit := T.fld_1412 Unit hn
  have hle : T.aux_sym_9569 (2 * s) n ≤ T.aux_sym_9569 s n := aux_sym_223.aux_sym_9837 (by linarith) aux_sym_10309
  have aux_sym_1264 := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.aux_sym_9569 s n) (C := Γ.map e ⊓ T.aux_sym_9569 (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have aux_sym_5336 : T.rel (Γ.map e ⊓ T.aux_sym_9569 s n) (Γ.map e ⊓ T.aux_sym_9569 (2 * s) n) =
      T.rel (Γ.map e ⊓ T.aux_sym_9569 s n) (T.aux_sym_9569 (2 * s) n) := by
    rw [← T.fld_2898 (Γ.map e ⊓ T.aux_sym_9569 s n) (T.aux_sym_9569 (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.fld_2898, T.fld_2898, aux_sym_5336] at aux_sym_1264
  rw [aux_sym_1264, ← aux_sym_4249.AuxNs2399.eq_of_matrix_lem_12]
  gcongr
  exact aux_sym_4249.AuxNs2399.aux_le_lem_5168 _ (le_inf (AuxStruct26.Sub.aux_lem_91 e h_step_55945) (AuxStruct26.Sub.iff_of_matrix_lem_7.2 he)) _

theorem sum_le_of_prime_lem_2 {P : ℕ} (hP : P.Prime) (h_step_31185 : T.AuxNs4 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (auxDef_2006 P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (auxDef_2006 P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have aux_sym_10309 : n ∈ T.C Unit := T.fld_1412 Unit hn
  have h_step_30642 : n.pow (Fin J) ∈ T.C (Fin J) := aux_sym_223.aux_lem_26 aux_sym_10309
  have h_step_22713 : n.pow (Fin J) ∈ T.L (Fin J) := aux_sym_223.aux_mem_lem_358 hn
  set Γ := aux_sym_23 b n E (G.S (k + J)) with h_step_13093
  have hΓ : Γ ∈ T.C (Fin (k + J)) := aux_mem_lem_2250 b hn _
  have h_step_17352 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := matrixDef_345 v P J J with h_step_49860
  set aux_sym_2199 := polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J) with h_step_28727
  have h_step_54047 : matrixDef_345 v P J (k + J) = V * aux_sym_2199 := aux_eq_lem_14073 v P J k
  set Ps := T.aux_sym_9569 s (n.pow (Fin J)) with h_step_56
  set aux_sym_3199 := T.aux_sym_9569 (2 * s) (n.pow (Fin J)) with h_step_28305
  have h_step_32613 : Ps ∈ T.C (Fin J) := T.aux_sym_7336 _ _ h_step_30642
  have h_step_30689 : aux_sym_3199 ∈ T.C (Fin J) := T.aux_sym_7336 _ _ h_step_30642
  have h_step_32190 : Ps = (T.aux_sym_9569 s n).pow (Fin J) := aux_sym_223.aux_lem_31648 s aux_sym_10309
  have h_step_16736 : aux_sym_3199 = (T.aux_sym_9569 (2 * s) n).pow (Fin J) := aux_sym_223.aux_lem_31648 (2 * s) aux_sym_10309
  set Γ' := Γ ⊓ Ps.aux_sym_254 (matrixDef_345 v P J (k + J)) with h_step_26165
  set R := Γ.map aux_sym_2199 with h_step_40938
  have hR : R ∈ T.C (Fin J) := T.matrix_fld_28 aux_sym_2199 Γ hΓ
  have h_step_11261 : R ≤ n.pow (Fin J) := (AuxStruct26.Sub.aux_lem_91 aux_sym_2199 h_step_17352).trans (AuxStruct26.Sub.le_of_matrix_lem_94 aux_sym_2199 n)
  set B := n.pow (Fin J) ⊓ Ps.aux_sym_254 V with h_step_18648
  have hB : B ∈ T.C (Fin J) := T.aux_sym_1331 V _ h_step_30642 Ps h_step_32613
  have h_step_30675 : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have h_step_26811 : Ps ≤ B := le_inf (T.aux_sym_2354 s hs _ h_step_30642)
    (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (by rw [h_step_32190]; exact AuxStruct26.Sub.le_of_matrix_lem_94 V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (aux_sym_4249.AuxNs3247.aux_ne_lem_71 h_step_30642 (aux_sym_223.aux_mem_lem_1060 s h_step_22713)) ?_
    exact aux_sym_4249.AuxNs2399.aux_lem_178 _ inf_le_right h_step_26811
  set X := (R ⊓ B) ⊓ aux_sym_3199.aux_sym_254 V with h_step_47152
  have hXC : X ∈ T.C (Fin J) := T.aux_sym_1331 V _ h_step_30675 aux_sym_3199 h_step_30689
  have h_step_50048 : X ≤ Ps := by
    obtain ⟨L, hL⟩ := matrix_eq_lem_104 v hP.pos J
    have hc : ((auxDef_2006 P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((auxDef_2006 P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ aux_sym_3199 := by
      rw [← hL, ← AuxStruct26.Sub.aux_eq_lem_195]
      refine (AuxStruct26.Sub.aux_lem_91 L (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right)).trans ?_
      rw [h_step_16736]
      exact AuxStruct26.Sub.le_of_matrix_lem_94 L _
    rw [h_step_31185 X hXC _ hc] at h1
    have aux_sym_6589 : padicValInt P ((auxDef_2006 P J : ℕ) : ℤ) = padicValNat P (auxDef_2006 P J) :=
      padicValInt.of_nat
    rw [aux_sym_6589] at h1
    have e2 : aux_sym_3199 = T.aux_sym_9569 (padicValNat P (auxDef_2006 P J) : ℝ)
        (T.aux_sym_9569 (2 * s - padicValNat P (auxDef_2006 P J)) (n.pow (Fin J))) := by
      rw [h_step_28305, ← aux_sym_223.aux_lem_19528 _ _ h_step_30642]
      congr 1
      ring
    rw [e2, aux_sym_223.aux_sym_4375 _ hXC (T.aux_sym_7336 _ _ h_step_30642)] at h1
    exact h1.trans (aux_sym_223.aux_sym_9837 (by linarith) h_step_30642)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => aux_sym_8762 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with h_step_16465
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j)) := by
    have aux_sym_5060 : Γ'.map aux_sym_2199 = R ⊓ B := by
      rw [h_step_26165, h_step_54047, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378, h_step_18648, ← inf_assoc, inf_eq_left.2 h_step_11261]
    have h_step_55204 : T.aux_sym_9569 s B = Ps ⊓ aux_sym_3199.aux_sym_254 V := by
      rw [h_step_18648, aux_sym_223.eq_of_matrix_lem_327 s V h_step_30642 h_step_32613, h_step_56, h_step_28305, ← aux_sym_223.aux_lem_19528 _ _ h_step_30642, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.aux_sym_9569 s (n.pow (Fin J))) := by rw [inf_eq_left.2 h_step_11261]
      _ ≤ T.rel (R ⊓ B) (T.aux_sym_9569 s B) := aux_le_lem_7560 hR hB h_step_30642 inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (aux_sym_3199.aux_sym_254 V) := by
          refine aux_sym_4249.AuxNs2399.aux_eq_lem_146 _ ?_
          rw [h_step_55204]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf h_step_50048 inf_le_right))
      _ = T.rel Γ' ((aux_sym_3199.aux_sym_254 V).aux_sym_254 aux_sym_2199) := by rw [← aux_sym_5060, aux_sym_4249.AuxNs2399.eq_of_matrix_lem_12]
      _ = T.rel Γ' (aux_sym_3199.aux_sym_254 (matrixDef_345 v P J (k + J))) := by rw [AuxStruct26.Sub.aux_eq_lem_255, h_step_54047]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j)) := by
          refine aux_sym_4249.AuxNs2399.aux_le_lem_9646 _ _ ?_
          rw [h_step_16736]
          exact aux_le_lem_7971 _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j)) := sum_le_of_finset_lem_104 _ _ _
  have aux_sym_5024 : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.aux_sym_9569 s n) + T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.aux_sym_9569 (2 * s) n) := fun j =>
    aux_le_lem_2020 hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [h_step_32190]; exact aux_le_lem_2556 _ v P J (k + J) j))
  have h_step_44051 : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.aux_sym_9569 t n) ≠ ⊤ := fun j t =>
    aux_sym_4249.AuxNs3247.aux_ne_lem_71 (T.matrix_fld_28 _ _ hΓ) (aux_sym_223.aux_mem_lem_1060 t hn)
  have h_step_50517 : ∀ j : Fin J, T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (h_step_44051 j (2 * s)) (le_trans le_add_self (aux_sym_5024 j))
  have h_step_38824 : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.aux_sym_9569 s n)).toReal +
      (T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.aux_sym_9569 (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (h_step_44051 j s) (h_step_50517 j)]
    exact ENNReal.toReal_mono (h_step_44051 j _) (aux_sym_5024 j)
  have h_step_33349 : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => h_step_50517 j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => h_step_50517 j)) hsum
  have h_step_1963 := aux_le_lem_7555 b hE hn hon h_step_23960 G v hP.pos J k hs
  have aux_sym_2202 : ∀ j : Fin J, aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j))).toReal := by
    intro j
    have h := h_step_38824 j
    simp only [aux_sym_358, lam]
    rw [← h_step_13093]
    change _ - (T.rel (Γ.map (ev j)) (T.aux_sym_9569 (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.aux_sym_9569 s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - aux_sym_358 b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j))).toReal) := Finset.sum_le_sum fun j _ => aux_sym_2202 j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.aux_sym_9569 (2 * s) n).aux_sym_254 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := h_step_1963
        nlinarith

end aux_sym_9833.Field.AuxNs4887
