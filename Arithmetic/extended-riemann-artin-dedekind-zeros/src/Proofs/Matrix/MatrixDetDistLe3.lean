module

public import Proofs.Measure.MeasurePolyMatrixLe10
public import Proofs.Matrix.MatrixDetNnreal4

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem aux_le_lem_9559 (D : AuxStruct29 M k) (D' : AuxStruct29 M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2) / 2 - aux_sym_2804 (D'.z (Fin.last k)) ^ 2 ≤
      D.aux_sym_228.matrixDef_241 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let aux_sym_1531 : AuxStruct29 M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show AuxNs2652 (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact AuxNs2652.aux_sym_256.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have aux_sym_8786 : ∀ v : Fin k, ∃ c : K, aux_sym_1531.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [aux_sym_1531, hg v]⟩
  have aux_sym_1439 : ∀ v : Fin k, aux_sym_1531.z (Fin.castSuccEmb v) = (D.z v).aux_sym_366 (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [aux_sym_1531, hz v]
  have h_step_28244 : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), aux_sym_1531.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra aux_sym_8036
      exact hw ⟨w.castPred aux_sym_8036, by simp⟩
    simp [aux_sym_1531, hwl]
  have hD0 : aux_sym_1531.aux_sym_228 = D.aux_sym_228 := by
    apply aux_eq_lem_3043
    funext a
    have := sum_eq_lem_277 D aux_sym_1531 Fin.castSuccEmb (fun _ => (0 : ℤ)) aux_sym_8786 aux_sym_1439 h_step_28244 a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => auxDef_10989 (D'.g v) with hnd
  have hinj : Function.Injective nd := aux_injective_lem_186 D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with h_step_50861
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have h_step_18726 : ∀ v, aux_sym_1531.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases aux_sym_6589 : v = Fin.last k
    · rw [if_pos aux_sym_6589, if_pos (by rw [aux_sym_6589])]
    · have aux_sym_8036 : nd v ≠ nd (Fin.last k) := fun h => aux_sym_6589 (hinj h)
      rw [if_neg aux_sym_6589, if_neg aux_sym_8036]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [h_step_50861]
  have h_step_497 : ∀ v, D'.aux_sym_378 v (aux_sym_283 (nd v)) = 0 := fun v => eq_zero_of_matrix_lem_51 (D'.g v)
  have h_step_9613 : ∀ v, aux_sym_1531.aux_sym_378 v (aux_sym_283 (nd v)) = 0 := h_step_497
  have H0 := AuxStruct29.aux_lem_29606 aux_sym_1531 (AuxNs1460.aux_sym_62 K) N z0 nd hN h_step_9613 h_step_18726
  have H' := AuxStruct29.aux_lem_29606 D' (AuxNs1460.aux_sym_62 K) N z' nd hN h_step_497 hz'
  have h_step_32195 := (H0.aux_decl_410 H').2
  rw [hD0] at h_step_32195
  have h_step_35341 : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have h_step_9068 : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = aux_sym_2804 (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_step_35341]
    · rw [h_step_9068, hx]
      have := dist_eq_lem_127 (0 : M.F) (D'.z (Fin.last k))
      rwa [aux_sym_3680] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have h_step_28045 : AuxNs4528.AuxNs6552 N z' (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) - AuxNs4528.AuxNs6552 N z0 (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) =
      AuxNs4528.aux_sym_281 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) := by
    unfold AuxNs4528.AuxNs6552
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_step_35341]
    · rw [h_step_9068, hx, AuxNs4528.aux_eq_zero_lem_1836, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : AuxNs4528.aux_sym_281 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) =
      D.aux_sym_228.matrixDef_241 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have aux_sym_5102 : (AuxNs1460.aux_sym_62 K).aux_sym_196 0 (nd (Fin.last k)) = nd (Fin.last k) := aux_eq_lem_237 _ _
    rw [AuxStruct209.aux_eq_lem_4000, aux_sym_5102]
    simp only [AuxNs1460.aux_eq_lem_15753, one_smul, NNReal.coe_one, div_one]
    show D.aux_sym_228.aux_sym_281 (aux_sym_439 (auxDef_10989 (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [eq_of_matrix_det_lem_11 D.aux_sym_228 (D'.det _), AuxStruct209.aux_eq_lem_10030 (D'.det _) D.aux_sym_228 (D'.int _)]
  have hn1 : aux_sym_2804 (D'.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) ^ 2 = aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 := by
    rw [← aux_sym_2604, AuxStruct209.aux_eq_lem_862, AuxStruct209.aux_eq_lem_7502 _ hp]
  have hn2 : aux_sym_2804 (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) ^ 2 = aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 := by
    rw [← aux_sym_2604, AuxStruct209.aux_eq_lem_862, AuxStruct209.aux_eq_lem_7502 _ hp]
  rw [h_step_28045, hdist, hcon, hn1, hn2] at h_step_32195
  linarith

theorem aux_le_lem_446 (D : AuxStruct29 M k) {ζ : ℝ} (hζ : ∀ v, aux_sym_2804 (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.aux_sym_228.aux_sym_92 ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2) / 2 := by
  have aux_sym_8921 := D.aux_eq_lem_4728
  unfold AuxStruct29.AuxNs6552 at aux_sym_8921
  rw [D.aux_sym_228.aux_eq_lem_7502 hp] at aux_sym_8921
  have aux_sym_10268 : ∀ v, D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ ζ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) := by
    intro v
    have h1 := (aux_le_lem_914 (D.det v) D.aux_sym_228 (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have aux_sym_3145 : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have h_step_44196 : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, aux_sym_3145, h_step_44196]
      ring
    have e1 := D.aux_sym_228.aux_eq_lem_7502 hp
    have e2 := D.aux_sym_228.aux_eq_lem_7502 hp'
    have h2 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (-(D.g v) 0 1, (D.g v) 0 0)) ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) := by
      nlinarith [aux_sym_6881 (D.aux_sym_228.aux_sym_347 (-(D.g v) 0 1, (D.g v) 0 0)), aux_sym_6881 (D.aux_sym_228.aux_sym_347 p)]
    calc D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ aux_sym_6129 (D.z v) (D.aux_sym_228.aux_sym_347 (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |aux_sym_6129 (D.z v) (D.aux_sym_228.aux_sym_347 (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ aux_sym_2804 (D.z v) * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (-(D.g v) 0 1, (D.g v) 0 0)) := aux_le_lem_2748 _ _
      _ ≤ ζ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) :=
        mul_le_mul (hζ v) h2 (aux_sym_6881 _) ((aux_sym_6881 _).trans (hζ v))
  have hsum : ∑ v, D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ k * (ζ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 p)) := by
    calc ∑ v, D.aux_sym_228.matrixDef_241 (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) :=
          Finset.sum_le_sum fun v _ => aux_sym_10268 v
      _ = k * (ζ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - aux_sym_2804 (D.aux_sym_228.aux_sym_347 p))]

end aux_sym_9833
