module

public import Proofs.Measure.MeasureIntegrableIntegral109
public import Proofs.Polynomial.PolyMatrixSubmodule10
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

private theorem aux_eq_lem_7963 (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    aux_sym_10991 ℤ (fun _ : Unit => i) * matrixDef_148 (P : ℕ) v q e = AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, aux_sym_10991, matrixDef_148, AuxNs4651.aux_eq_lem_10329]

private theorem sum_le_of_matrix_lem_13 (T : aux_sym_223) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

private theorem zmod_eq_lem_149 (v : ℤ) : aux_sym_4640 P (v : ZMod P) = (v : aux_sym_7243 P) := by
  unfold aux_sym_4640
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem zmod_lem_24 (v : ℤ) (q e : ℕ) :
    matrixDef_76 (aux_sym_439 (aux_sym_2053 P (v : ZMod P))) q e =
      aux_sym_9362 (aux_sym_7243 P) (trunc ℤ q e * matrixDef_277 !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (aux_sym_439 (aux_sym_2053 P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (aux_sym_7243 P)) = !![1, -(v : aux_sym_7243 P); 0, 1] := by
    simp [aux_sym_439, aux_sym_2053, zmod_eq_lem_149]
  have hinv : (matrixDef_277 (aux_sym_439 (aux_sym_2053 P (v : ZMod P))) e)⁻¹ = matrixDef_277 !![(1 : aux_sym_7243 P), (v : aux_sym_7243 P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← eq_of_matrix_lem_552, hg, Matrix.mul_fin_two, ← matrix_eq_lem_212 (A := aux_sym_7243 P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold matrixDef_76
  rw [hinv]
  show _ = (trunc ℤ q e * matrixDef_277 !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (aux_sym_7243 P))
  rw [Matrix.map_mul, eq_of_matrix_ring_hom_lem_38]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem le_of_matrix_lem_174 (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

private theorem eq_of_matrix_lem_539 {q e : ℕ} {aux_sym_2199 M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ aux_sym_2199 i j - M i j) :
    aux_sym_9362 (aux_sym_7243 P) aux_sym_2199 = aux_sym_9362 (aux_sym_7243 P) M := by
  ext i j
  simp only [aux_sym_9362, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (aux_sym_7243 P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem sum_le_lem_185 (𝔟 : AuxNs4727 A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_step_53491 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.aux_sym_332 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨aux_sym_2199, V, L, h_step_54047, h_step_47016, h_step_49199, -⟩ := matrix_le_of_prime_lem_2 (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.aux_sym_2528 P (𝔟.b e) with h_step_38171
  set aux_sym_9184 := matrixDef_148 (P : ℕ) v q e with h_step_9537
  have hSP : (A.pl P).T.AuxNs94 S := (A.fld_288 P (𝔟.b e)).1
  have h_step_10594 : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.fld_1412 ι ((A.pl P).T.aux_sym_2712 ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.aux_sym_9569 (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have aux_sym_2202 : ∀ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.aux_sym_332 ∧
      (A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.aux_sym_2528 P (𝔟.aux_sym_347 ((s : ℚ), 1)) with h_step_23368
    have hIP : (A.pl P).T.AuxNs94 I := (A.fld_288 P _).1
    have h_step_55794 : (A.pl P).T.aux_sym_332 I = 𝔟.aux_sym_332 := by
      rw [h_step_23368, (A.fld_288 P _).2, 𝔟.aux_sym_5305 (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.aux_sym_332 := h_step_55794 ▸ ENNReal.toReal_nonneg
    have hY : S.map (AuxNs4651.ev s e) ≤ I := by
      refine (A.aux_sym_6195 P (AuxNs4651.ev s e) (𝔟.b e)).trans ((A.aux_sym_2528 P).monotone ?_)
      rw [AuxNs4651.aux_eq_lem_6986]
      exact le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 ((s : ℚ), 1) e)) e
    have hsum := AuxNs4651.ennreal_eq_lem_11 (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_step_55794] at hsum
    have aux_sym_8036 : (A.pl P).T.rel I (S.map (AuxNs4651.ev s e) ⊔ (A.pl P).T.aux_sym_9569 (E : ℝ) I) + (A.pl P).T.rel (S.map (AuxNs4651.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 aux_sym_8036
    refine ⟨?_, h2⟩
    have h_step_12769 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_step_12769
    have hle : iInfDef_5 P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (AuxNs4651.ev s e) ⊔ (A.pl P).T.aux_sym_9569 (E : ℝ) I)).toReal := by
      unfold iInfDef_5
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have aux_sym_10077 : ∀ i : Fin q, (A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.aux_sym_254 (aux_sym_10991 ℤ (fun _ : Unit => i) * aux_sym_9184)) := by
    intro i
    rw [h_step_9537, aux_eq_lem_7963, AuxStruct318.eq_of_matrix_lem_12 (A.pl P).T.toAuxStruct318]
  set B := (A.pl P).T.aux_sym_9569 (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with h_step_18648
  set C' := (A.pl P).T.aux_sym_9569 ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with h_step_29206
  have h_step_6070 : U.pow (Fin q) = B := by
    rw [hU, h_step_18648, aux_sym_223.aux_eq_lem_16223, aux_sym_223.aux_lem_31648 (T := (A.pl P).T) _ (by simpa [aux_sym_223.aux_eq_lem_16223] using h_step_10594 Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.aux_sym_7336 _ _ (h_step_10594 _)
  have aux_sym_5944 : S ⊓ B.aux_sym_254 aux_sym_9184 ≤ C'.aux_sym_254 aux_sym_2199 := by
    set Z := S ⊓ B.aux_sym_254 aux_sym_9184 with h_step_28647
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.aux_sym_1331 aux_sym_9184 S hSP.1 B hBC
    have hXC : Z.map aux_sym_2199 ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_fld_28 aux_sym_2199 Z hZC
    have h_step_5023 : (Z.map aux_sym_2199).map V ≤ B := by
      rw [AuxStruct26.Sub.aux_eq_lem_195, ← h_step_54047]; exact AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_step_19795 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have aux_sym_1276 : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [aux_sym_1276, padicValInt.of_nat]
    have hell : AuxStruct26.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map aux_sym_2199) = (A.pl P).T.aux_sym_9569 (w : ℝ) (Z.map aux_sym_2199) := by
      rw [A.aux_sym_3447 P (Z.map aux_sym_2199) hXC _ hc0, h_step_19795]
    have h_step_38512 : (A.pl P).T.aux_sym_9569 (w : ℝ) (Z.map aux_sym_2199) ≤ B := by
      rw [← hell]
      calc AuxStruct26.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map aux_sym_2199) = ((Z.map aux_sym_2199).map V).map L := by rw [AuxStruct26.Sub.aux_eq_lem_195 L V (Z.map aux_sym_2199), h_step_47016]
        _ ≤ B.map L := AuxStruct26.Sub.aux_lem_91 L h_step_5023
        _ ≤ B := by
          rw [h_step_18648, ← aux_sym_223.aux_sym_10593 (T := (A.pl P).T) _ L (h_step_10594 _)]
          exact (aux_sym_223.aux_sym_4375 (T := (A.pl P).T) _ ((A.pl P).T.matrix_fld_28 L _ (h_step_10594 _)) (h_step_10594 _)).2 (le_of_matrix_lem_174 (A.pl P).T L le_rfl)
    have hX : Z.map aux_sym_2199 ≤ C' := by
      have h2 : (A.pl P).T.aux_sym_9569 (w : ℝ) C' = B := by
        rw [h_step_29206, h_step_18648, ← aux_sym_223.aux_lem_19528 (T := (A.pl P).T) _ _ (h_step_10594 _)]; congr 1; ring
      refine (aux_sym_223.aux_sym_4375 (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.aux_sym_7336 _ _ (h_step_10594 _))).1 ?_
      rw [h2]; exact h_step_38512
    exact AuxStruct26.Sub.iff_of_matrix_lem_7.1 hX
  have hrel : (A.pl P).T.rel (S.map aux_sym_2199) C' ≤ (A.pl P).T.rel S (B.aux_sym_254 aux_sym_9184) := by
    rw [AuxStruct318.eq_of_matrix_lem_12 (A.pl P).T.toAuxStruct318, ← (A.pl P).T.fld_2898 S (B.aux_sym_254 aux_sym_9184)]
    exact AuxStruct318.aux_le_lem_9646 (A.pl P).T.toAuxStruct318 S aux_sym_5944
  have aux_sym_5406 : (A.pl P).T.rel S (B.aux_sym_254 aux_sym_9184) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← h_step_6070]
    refine (sum_le_of_matrix_lem_13 (A.pl P).T S U aux_sym_9184).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (aux_sym_10077 i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (aux_sym_2202 i).2
  set X := S.map aux_sym_2199 with h_step_47152
  have h_step_5045 : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_fld_28 aux_sym_2199 S hSP.1
  have h_step_51372 : X ≤ (A.pl P).T.o.pow (Fin q) := le_of_matrix_lem_174 (A.pl P).T aux_sym_2199 hSP.2.1
  have hconv := aux_sym_223.convex_lem_18 (T := (A.pl P).T) h_step_5045 h_step_51372
  set t : ℝ := (E : ℝ) - w with h_step_40009
  have aux_sym_799 : 1 ≤ t := by rw [h_step_40009]; linarith
  have h_step_51221 : (A.pl P).T.aux_sym_3447 X 0 = 0 := by
    unfold aux_sym_223.aux_sym_3447
    rw [aux_sym_223.aux_eq_lem_845 (T := (A.pl P).T) (h_step_10594 _), (A.pl P).T.aux_sym_7315 h_step_51372]; rfl
  have h_step_53892 : t * (A.pl P).T.aux_sym_3447 X 1 ≤ (A.pl P).T.aux_sym_3447 X t := by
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
  have aux_sym_5952 : aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P (v : ZMod P))) q e)) =
      (A.pl P).T.aux_sym_3447 X 1 := by
    rw [zmod_lem_24, ← eq_of_matrix_lem_539 P h_step_49199]
    exact eq_of_matrix_lem_392 P aux_sym_2199 (𝔟.b e)
  have h_step_54013 : t * (A.pl P).T.aux_sym_3447 X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine h_step_53892.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (aux_sym_2202 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans aux_sym_5406)
  have h_step_33816 : ∑ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (AuxNs4651.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.aux_sym_332 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (aux_sym_2202 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [aux_sym_5952]
  linarith

theorem sum_le_lem_47 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.aux_sym_332 + E * aux_sym_61 P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := matrix_le_of_prime_lem_2 (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_step_21501
  have hρ : 0 ≤ 𝔟.aux_sym_332 := by
    rw [← 𝔟.aux_sym_5305 (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.fld_288 P _).2]
    exact ENNReal.toReal_nonneg
  have h_step_26621 : 0 ≤ aux_sym_61 P 𝔟 (v : ZMod P) q := aux_lem_29087 P h _ q
  have aux_sym_5952 : aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.aux_sym_332 := by
    have := h_step_26621; unfold aux_sym_61 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_step_53491 | h_step_53491
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_step_53491.trans hw
    have h2 : 0 ≤ (E : ℝ) * aux_sym_61 P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) h_step_26621
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg aux_sym_2439 hρ)
    calc ∑ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.aux_sym_332 :=
          Finset.sum_le_sum fun i _ => aux_le_lem_1558 P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.aux_sym_332 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.aux_sym_332 + E * aux_sym_61 P 𝔟 (v : ZMod P) q := by nlinarith
  · have h_step_18402 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_step_53491
    have key := fun e => sum_le_lem_185          P 𝔟 v hq E e h_step_18402
    have hlim := tendsto_nhds_lem_156 P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, iInfDef_5 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.aux_sym_332 - ((E : ℝ) - w) * aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.aux_sym_332)) key
    have h_step_54908 : (w : ℝ) * aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.aux_sym_332 := by
      rcases le_or_gt 0 (aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q)) with h_step_35628 | h_step_35628
      · calc (w : ℝ) * aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.aux_sym_332) :=
              mul_le_mul hw' aux_sym_5952 h_step_35628 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.aux_sym_332 := by ring
      · have : (w : ℝ) * aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_step_35628.le
        nlinarith [mul_nonneg (mul_nonneg aux_sym_2439 aux_sym_2439) hρ]
    unfold aux_sym_61
    nlinarith

end aux_sym_9833
