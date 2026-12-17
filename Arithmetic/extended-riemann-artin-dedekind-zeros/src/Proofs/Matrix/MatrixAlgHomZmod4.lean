module

public import Proofs.Matrix.MatrixAlgHomZmod3
public import Proofs.Measure.MeasureMatrixDet14

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.MatrixAlgHomNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.ZmodPrimeNs6 aux_sym_10207.AuxNs124.AuxNs4

private def matrixDef_111 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem aux_eq_lem_904 : aux_sym_9362 ℚ matrixDef_111 = aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [matrixDef_111, aux_sym_9362, aux_sym_10033.aux_sym_439]

private theorem ne_of_zmod_lem (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : aux_sym_7243 P) ≠ (b : aux_sym_7243 P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (aux_sym_7243 P)).injective
  simpa [map_intCast] using hab

private def aux_sym_9928 (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (aux_sym_7243 P) :=
  Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (auxDef_5004 P cs) OnePoint.infty

private theorem injective_of_zmod_lem (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (aux_sym_9928 P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [aux_sym_9928, auxDef_5004] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [aux_sym_9928, auxDef_5004] at hab
    | cast b =>
      simp only [aux_sym_9928, Fin.snoc_castSucc, auxDef_5004] at hab
      by_contra aux_sym_8036
      exact ne_of_zmod_lem P (fun h => aux_sym_8036 (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem finset_iff_lem_2 (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (aux_sym_7243 P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs)) ↔ t ∈ Set.range (aux_sym_9928 P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [aux_sym_9928]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [aux_sym_9928]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [aux_sym_9928]
    | cast u => simp [aux_sym_9928]

private theorem log_le_lem_183 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_step_2592 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_step_41758 : (0 : ℝ) < H := by exact_mod_cast hH
  have h_step_8789 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_step_41758.ne' (by positivity)]
  linarith

private theorem log_le_lem_98 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_step_2592 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_le_lem_183 hH h_step_2592 hpos) (by positivity)

private theorem log_le_lem_283 (w : aux_sym_9833.AuxNs1686) {m : ℕ} (D : aux_sym_10033.AuxStruct29 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = aux_sym_3825 (cs v)) (hgl : D.g (Fin.last m) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) {T : ℝ} (aux_sym_5417 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : aux_sym_279.AuxNs3693 w.A (m + 1), E.toAuxStruct29 = D ∧ (∀ v : Fin m, E.aux_sym_9587 v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.aux_sym_9587 (Fin.last m) = matrixDef_111 ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let aux_sym_5258 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ aux_sym_5258 := by
    intro v
    have aux_sym_6589 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [aux_sym_5258]
    omega
  have h_step_47210 : aux_sym_109 matrixDef_111 ≤ aux_sym_5258 := by
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [matrixDef_111, aux_sym_5258]
  let aux_sym_9587 : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) matrixDef_111
  refine ⟨aux_sym_279.AuxNs3693.mk D aux_sym_9587 ?_ ?_ hfin aux_sym_5258 ?_, rfl, fun v => by simp [aux_sym_9587], by simp [aux_sym_9587], by simp [aux_sym_5258], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [aux_sym_9587, hgl, aux_eq_lem_904]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [aux_sym_9587, aux_sym_3825, aux_sym_9362]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [aux_sym_9587, matrixDef_111, Matrix.det_fin_two]
    | cast v => simp [aux_sym_9587, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [aux_sym_9587] using h_step_47210
    | cast v =>
      unfold aux_sym_109
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [aux_sym_9587] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
  rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | aux_sym_8036
  · rw [h0, Finset.sup_empty]
    simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
    positivity
  · obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 (fun v => (cs v).natAbs)
    rw [aux_sym_6589]
    have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [h1]
    exact aux_sym_5417 v

private theorem aux_lem_25326 {A : aux_sym_279} {m : ℕ} (D : aux_sym_10033.AuxStruct29 A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = aux_sym_3825 (cs v)) (hgl : D.g (Fin.last m) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.aux_sym_10349 ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, hgl, aux_sym_10033.aux_sym_439]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, hg v, aux_sym_3825] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem zmod_dist_le_of_log_lem_13 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {m : ℕ} (D : aux_sym_10033.AuxStruct29 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = aux_sym_3825 (cs v)) (hgl : D.g (Fin.last m) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (aux_sym_5417 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.AuxNs6603 (aux_decl_977 w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P cs v) = w.A.auxDef_6224 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.auxDef_6224 P (D.z (Fin.last m)) →
        dist (w.A.auxDef_6224 P (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)))
          (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs))) z
            ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ^ 2 ≤ 4 * D.aux_sym_5734 * K := by
  classical
  obtain ⟨E, hE, h_step_5611, h_step_56011, h_step_6656, h_step_2592⟩ := log_le_lem_283 w D cs hg hgl hfin aux_sym_5417
  subst hE
  obtain ⟨aux_sym_3986, h_step_10247, hsum, h_step_23599⟩ := w.aux_sym_8186.goodReduction E
  have hbound : ∑ P ∈ ω.S, aux_sym_3986 P * Real.log P ≤ aux_decl_977 w E.toAuxStruct29 T := by
    refine (hsum ω.S).trans ?_
    unfold aux_decl_977
    have h2 := log_le_lem_98 (R := E.aux_sym_5734) h_step_6656 h_step_2592
    have h3 : 0 ≤ 2 * (E.aux_sym_5734 : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := AuxNs26.lt_of_log_sum_lem ω aux_sym_3986 h_step_10247 hK hbound
  refine AuxNs26.AuxNs6603.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := injective_of_zmod_lem P hinj
  have aux_sym_10077 : ∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_9928 P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [aux_sym_4479, h_step_56011, matrixDef_111, aux_sym_10033.aux_sym_283, aux_sym_9928]
    | cast v => simp [aux_sym_4479, h_step_5611 v, aux_sym_10033.aux_sym_283, aux_sym_9928, auxDef_5004]
  obtain ⟨E', h_step_42058⟩ := E.aux_exists_lem_289 P (aux_lem_31450 E P (aux_sym_9928 P cs) hnd aux_sym_10077)
  have h1 : aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs))) z
      ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = E'.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) := by
    refine aux_eq_lem_16461 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs))) z _ E' (aux_sym_9928 P cs)
      (finset_iff_lem_2 P cs) ?_ ?_
    · intro v
      have := aux_sym_10077 v
      simp only [aux_sym_4479] at this
      simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1 v, aux_sym_9362, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [h_step_42058.2.1 (Fin.last m)]; simpa [aux_sym_9928] using hzi.symm
      | cast v => rw [h_step_42058.2.1 v.castSucc]; simpa [aux_sym_9928] using (hz v).symm
  have h_step_1917 : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have h_step_18213 : E'.aux_sym_10349 (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1, aux_sym_9362, Matrix.map_apply, h_step_56011, matrixDef_111]
    | cast v =>
      intro h'
      apply ne_of_zmod_lem P (fun h => hsne v h.symm)
      simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_42058.1 v.castSucc, aux_sym_9362, Matrix.map_apply, h_step_5611 v] at h'
      simp at h'
      linear_combination h'
  have hd := (h_step_23599 P E' h_step_42058).2 (s, 1) h_step_18213
  have hq : aux_sym_154 (s, 1) = ((s : ℚ), 1) := by simp [aux_sym_154]
  rw [hq, ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 (aux_lem_25326 E.toAuxStruct29 cs hg hgl s h_step_1917)] at hd
  have aux_sym_2202 : aux_sym_10033.aux_sym_283 ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = ((s : aux_sym_7243 P), 1) := by simp [aux_sym_10033.aux_sym_283]
  have h_step_29098 : E'.aux_sym_10349 ((s : aux_sym_7243 P), 1) := by simpa using h_step_18213
  rw [h1, aux_sym_2202, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E' h_step_29098]
  have hd' : dist (w.A.auxDef_6224 P (E.toAuxStruct29.aux_sym_228.aux_sym_347 ((s : ℚ), 1))) (E'.aux_sym_347 ((s : aux_sym_7243 P), 1)) ^ 2 ≤
      4 * E.aux_sym_5734 * aux_sym_3986 P := by simpa using hd
  refine hd'.trans ?_
  have := h_step_10247 P
  have h_step_10213 : (0 : ℝ) ≤ 4 * E.aux_sym_5734 := by positivity
  nlinarith [hPK.le]

theorem sum_of_log_lem_2 (w : aux_sym_9833.AuxNs1686) {m : ℕ} (D : aux_sym_10033.AuxStruct29 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = aux_sym_3825 (cs v)) (hgl : D.g (Fin.last m) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (aux_sym_5417 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_step_52458 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 (-∑ v, (D.z v).aux_sym_181)) (2 * (D.aux_sym_5734 : ℝ)) (logSumDef_20 w D T) := by
  obtain ⟨E, hE, -, -, h_step_6656, h_step_2592⟩ := log_le_lem_283 w D cs hg hgl hfin aux_sym_5417
  subst hE
  have hoff := aux_lem_25326 E.toAuxStruct29 cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.toAuxStruct29.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_181 = ∑ v, (E.toAuxStruct29.z v).aux_sym_181 := aux_sym_10033.AuxStruct29.sum_eq_lem_765 E.toAuxStruct29 hp0
  have aux_sym_9320 := aux_sym_10033.AuxStruct29.aux_lem_3719 E.toAuxStruct29 hp0
  have h_step_42243 : aux_sym_4249.aux_sym_127 (w.A.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.A.mass
  refine ⟨(aux_sym_279.aux_lem_23634 E.toAuxStruct29 E.fin hp0).aux_sym_366 _, ?_, ?_, ?_⟩
  · rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_11344, h_step_42243, hm]; ring
  · have hr := (aux_sym_4249.aux_sym_1256.AuxNs4126.aux_lem_5951 aux_sym_9320).aux_sym_366 (-∑ v, (E.toAuxStruct29.z v).aux_sym_181)
    have hab : |-∑ v, (E.toAuxStruct29.z v).aux_sym_181| ≤ (E.toAuxStruct29.aux_sym_5734 : ℝ) := by
      rw [abs_neg, ← hm]; exact ((aux_sym_4249.aux_sym_1256.AuxNs4126.aux_lem_5951 aux_sym_9320).aux_sym_9458 h_step_42243).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.aux_sym_2338 1 (-∑ v, (E.toAuxStruct29.z v).aux_sym_181) (E.toAuxStruct29.aux_sym_228.aux_sym_347 ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.aux_sym_8186.fld_2069 E (s, 1) isCoprime_one_right (by simpa [aux_sym_154] using hoff)
    have hq : aux_sym_154 (s, 1) = ((s : ℚ), 1) := by simp [aux_sym_154]
    rw [hq] at hfh
    rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hoff]
    have h_step_43670 : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ h_step_52458
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := log_le_lem_98 (R := E.aux_sym_5734) h_step_6656 h_step_2592
    have h5 : (E.aux_sym_5734 : ℝ) ^ 2 * ht (s, 1) ≤ (E.aux_sym_5734 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_step_43670 (by positivity)
    unfold logSumDef_20
    nlinarith [h2, h5]


open Classical in
theorem le_of_zmod_log_lem_2 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {m : ℕ} (D : aux_sym_10033.AuxStruct29 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = aux_sym_3825 (cs v)) (hgl : D.g (Fin.last m) = aux_sym_10033.aux_sym_439 OnePoint.infty)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (aux_sym_5417 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_step_52458 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.aux_sym_49 y R B e) (hy0 : y.aux_sym_181 = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.aux_sym_5734 : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.AuxNs6603 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P cs v) = w.A.auxDef_6224 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.auxDef_6224 P (D.z (Fin.last m)) →
        b ≤ aux_sym_6129 (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs))) z
          ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) (w.A.auxDef_6224 P y))
    (hε : ε + aux_decl_977 w D T / (K * ω.Λ) + (logSumDef_20 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.aux_sym_5734 * K) * aux_sym_2804 y - ((aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) + aux_sym_2804 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).aux_sym_181 with hc
  have h_step_50551 := sum_of_log_lem_2 w D cs hg hgl hfin hT aux_sym_5417 s hs h_step_52458
  have hx : w.aux_sym_49 ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c) (2 * (D.aux_sym_5734 : ℝ)) (logSumDef_20 w D T) 0 :=
    ⟨_, h_step_50551, (dist_self _).le⟩
  have h_step_42453 := zmod_dist_le_of_log_lem_13 w ω D cs hg hgl hfin hT aux_sym_5417 s hK
  have hM := AuxNs26.AuxNs6603.aux_decl_400 ω h h_step_42453
  have hb : ω.AuxNs6603 (ε + aux_decl_977 w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.aux_sym_5734 * K) * aux_sym_2804 y ≤ aux_sym_6129 (w.A.auxDef_6224 P ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c)) (w.A.auxDef_6224 P y) := by
    refine AuxNs26.AuxNs6603.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, aux_sym_8976⟩, hnr⟩
    have h_step_23599 : w.A.auxDef_6224 P ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c) =
        (w.A.auxDef_6224 P (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1))).aux_sym_366 c :=
      aux_sym_6440.ext (funext fun a => by simp [aux_sym_279.auxDef_6224])
    rw [h_step_23599, aux_sym_4249.aux_sym_6440.aux_eq_lem_2540, (aux_eq_lem_3563 P y).1, hy0, mul_zero, add_zero]
    have hnd := injective_of_zmod_lem P hinj
    let z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
      Function.extend (aux_sym_9928 P cs) (fun v => w.A.auxDef_6224 P (D.z v)) 0
    have hzI : ∀ v, z (aux_sym_9928 P cs v) = w.A.auxDef_6224 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (auxDef_5004 P cs v) = w.A.auxDef_6224 P (D.z v.castSucc) := by
      intro v; simpa [aux_sym_9928] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.auxDef_6224 P (D.z (Fin.last m)) := by
      simpa [aux_sym_9928] using hzI (Fin.last m)
    have h1 := aux_sym_8976 z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := aux_le_lem_3977 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)))
      (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P cs))) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
    rw [aux_sym_279.aux_eq_lem_7953, aux_sym_876 (w.A.auxDef_6224 P y), aux_sym_876 (w.A.auxDef_6224 P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (aux_sym_6881 y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (AuxNs273.aux_sym_3481 w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ logSumDef_20 w D T := (AuxNs273.aux_sym_3481 w.d h_step_50551.fin).trans h_step_50551.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.aux_sym_5734; linarith
  have h_step_416 : 0 < K * ω.Λ := mul_pos hK ω.fld_258
  have h_step_12338 : 0 ≤ (logSumDef_20 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_step_416.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have aux_sym_3785 : ε + aux_decl_977 w D T / (K * ω.Λ) < 1 := by linarith
  have hD := aux_sym_10207.AuxNs124.DistNs2.aux_le_lem_5367 w hx hy hδ hS hS' hK ω hb aux_sym_3785 hε
  rw [zero_add, aux_sym_4249.aux_sym_6440.aux_eq_lem_2540, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : aux_sym_2804 ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c) ^ 2 ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ^ 2 := by
    rw [← aux_sym_2604, ← aux_sym_2604, aux_sym_4249.aux_sym_6440.aux_eq_lem_2540, h_step_50551.mean, mul_zero, add_zero,
      aux_sym_4249.aux_sym_6440.aux_eq_lem_12527, aux_sym_10033.AuxStruct29.sum_eq_lem_765 D hp0]
    nlinarith [sq_nonneg c]
  have hnx : aux_sym_2804 ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c) ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) := by
    nlinarith [aux_sym_6881 ((D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_366 c), aux_sym_6881 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have h_step_4308 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx h_step_4308]

end aux_sym_10207.AuxNs124.MatrixAlgHomNs3
