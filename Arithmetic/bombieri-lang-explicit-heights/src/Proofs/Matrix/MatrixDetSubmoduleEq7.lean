module

public import Proofs.Measure.MeasureMatrixDetEq3
public import Proofs.Measure.MeasureMatrixFilter9

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section AuxStruct247
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem aux_sym_9294 (t : Matrix κ ι R) (x : ι → W) (k : κ) : aux_sym_47 W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem aux_sym_10662 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) := by
  ext m
  simp only [aux_sym_9294, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → W) : aux_sym_47 W (aux_sym_2775 R e) x = x ∘ e.symm := by
  ext k
  rw [aux_sym_9294, Finset.sum_eq_single (e.symm k)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [aux_sym_2775, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem aux_sym_5362 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    aux_sym_47 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (aux_sym_47 W t (x ∘ .inl)) (aux_sym_47 W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [aux_sym_9294]

theorem aux_eq_lem_11123 (x : ι ⊕ κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_2340 ι κ)) x = x ∘ .inl := by
  ext i
  rw [aux_sym_9294, Finset.sum_eq_single (.inl i)]
  · simp [aux_sym_2340]
  · intro j _ hj
    simp [aux_sym_2340, hj]
  · simp

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_8832 ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [aux_sym_9294, aux_sym_8832]
  · rw [aux_sym_9294, Finset.sum_eq_single k]
    · simp [aux_sym_8832]
    · intro j _ hj
      simp [aux_sym_8832, hj.symm]
    · simp
end AuxStruct247

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem aux_sym_206 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, aux_sym_47 A.M.W t x = y := Submodule.mem_map

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (aux_decl_290 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [aux_sym_206]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [aux_eq_lem_9130]
    convert hx using 1
    ext i; simp
  · rw [aux_eq_lem_9130]
    ext k; simp

theorem aux_iff_lem_229 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (aux_decl_764 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem aux_iff_lem_1693 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← aux_eq_lem_13923 (R := ℚ)]; rfl

theorem aux_iff_lem_293 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (aux_sym_8652 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [aux_sym_206]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [aux_eq_lem_11123, Sum.elim_comp_inl_inr]
  · rw [aux_eq_lem_11123]; rfl

omit [Fintype κ] in
theorem i_inf_iff_lem [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem aux_iff_lem_857 {U : ι → A.M.Sub Unit} {y} : y ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [aux_sym_10033.aux_sym_3244, i_inf_iff_lem]
  refine forall_congr' fun j => ?_
  have : aux_sym_47 A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (aux_sym_9294 _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem aux_eq_lem_1975 (S : A.M.Sub ι) : aux_decl_290 (.refl ι) S = S := aux_eq_lem_3783 fun _ => aux_iff_lem_1709

theorem aux_eq_lem_8751 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : aux_decl_290 f (aux_decl_290 e S) = aux_decl_290 (e.trans f) S :=
  aux_eq_lem_3783 fun _ => by simp only [aux_iff_lem_1709]; rfl

theorem aux_eq_lem_14011 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    aux_decl_290 (e.sumCongr f) (aux_decl_764 S S') = aux_decl_764 (aux_decl_290 e S) (aux_decl_290 f S') :=
  aux_eq_lem_3783 fun _ => by simp only [aux_iff_lem_1709, aux_iff_lem_229]; rfl

theorem aux_eq_lem_3489 (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_290 (.sumComm ι κ) (aux_decl_764 S S') = aux_decl_764 S' S :=
  aux_eq_lem_3783 fun _ => by simp only [aux_iff_lem_1709, aux_iff_lem_229]; exact and_comm

theorem aux_eq_lem_7949 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    aux_decl_290 (.sumAssoc ι κ μ) (aux_decl_764 (aux_decl_764 S S') S'') = aux_decl_764 S (aux_decl_764 S' S'') :=
  aux_eq_lem_3783 fun _ => by simp only [aux_iff_lem_1709, aux_iff_lem_229]; exact and_assoc

theorem aux_eq_lem_15192 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_290 (.emptySum ι κ) (aux_decl_764 S S') = S' :=
  aux_eq_lem_3783 fun y => by
    simp only [aux_iff_lem_1709, aux_iff_lem_229]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem aux_eq_lem_13057 (U : A.M.Sub Unit) : aux_sym_10033.aux_sym_3244 (fun _ : Unit => U) = U :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_857]; exact ⟨fun h => h (), fun h _ => h⟩

theorem aux_eq_lem_9513 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 (Sum.elim U U') = aux_decl_764 (aux_sym_10033.aux_sym_3244 U) (aux_sym_10033.aux_sym_3244 U') :=
  aux_eq_lem_3783 fun y => by simp only [aux_iff_lem_857, aux_iff_lem_229, Sum.forall]; rfl

theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) := by
  have h : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_sym_206, h, aux_sym_10662]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem aux_eq_lem_16298 [DecidableEq ι] (S : A.M.Sub ι) : aux_sym_4418 (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [aux_sym_9294, Matrix.one_apply]
  exact aux_eq_lem_3783 fun y => by simp only [aux_sym_206, h, exists_eq_right]

theorem eq_of_matrix_lem_485 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (q • t) S = aux_sym_4418 t S := by
  have h (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (q • t)) x = aux_sym_47 A.M.W (aux_sym_9362 ℚ t) ((q : ℚ) • x) := by
    ext k; simp [aux_sym_9294, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_sym_206, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem eq_of_matrix_lem_444 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    aux_sym_4418 (t.submatrix f.symm id) S = aux_decl_290 f (aux_sym_4418 t S) := by
  refine aux_eq_lem_3783 fun y => ?_
  rw [aux_iff_lem_1709, aux_sym_206, aux_sym_206]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem matrix_eq_lem_195 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    aux_sym_4418 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = aux_decl_764 (aux_sym_4418 t S) (aux_sym_4418 t' S') := by
  have h : aux_sym_9362 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (aux_sym_9362 ℚ t) 0 0 (aux_sym_9362 ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_sym_206, aux_iff_lem_229, h, aux_sym_5362]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem aux_eq_lem_9592 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    aux_sym_8652 (aux_decl_290 (.sumSumSumComm ι κ ι' κ') (aux_decl_764 X Y)) = aux_decl_764 (aux_sym_8652 X) (aux_sym_8652 Y) := by
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_iff_lem_293, aux_iff_lem_1709, aux_iff_lem_229]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem aux_eq_lem_10357 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (aux_decl_290 (.sumSumSumComm ι κ ι' κ') (aux_decl_764 X Y)) = aux_decl_764 (flat X) (flat Y) := by
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_iff_lem_1693, aux_iff_lem_1709, aux_iff_lem_229]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem aux_lem_24571 (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_764 S S' =
    S.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 κ ι) * aux_sym_2775 ℚ (.sumComm ι κ)) := by
  refine aux_eq_lem_3783 fun y => ?_
  change _ ↔ aux_sym_47 A.M.W _ y ∈ S.1 ∧ aux_sym_47 A.M.W _ y ∈ S'.1
  rw [aux_sym_10662, aux_eq_lem_9130, aux_eq_lem_11123, aux_eq_lem_11123]
  rfl

theorem aux_eq_lem_12240 (φ : A.M.toAuxStruct26.Hom A.M.toAuxStruct26) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (aux_decl_764 S S') = aux_decl_764 (φ.app ι S) (φ.app κ S') := by
  rw [aux_lem_24571, aux_lem_24571, map_inf, φ.matrix_fld_24, φ.matrix_fld_24]

theorem aux_le_lem_8962 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : 0 ≤ A.aux_sym_358 t S := by
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 t h)]; exact ENNReal.toReal_nonneg

theorem aux_eq_lem_10667 (g : aux_sym_4202 aux_sym_247) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_358 t ((A.act.hom g).app ι S) = A.aux_sym_358 t S := by
  simp only [aux_sym_358, eq_of_matrix_lem_838, eq_of_matrix_lem_625]

theorem eq_of_matrix_lem_182 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.aux_sym_358 (t.submatrix f.symm e.symm) (aux_decl_290 e S) = A.aux_sym_358 t S := by
  simp only [aux_sym_358, eq_of_matrix_lem_838, eq_of_matrix_lem_39]

theorem matrix_eq_lem_49 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.AuxNs457 S)
    (h' : A.AuxNs457 S') : A.aux_sym_358 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.aux_sym_358 t S + A.aux_sym_358 t' S' := by
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 _ (aux_lem_33532 h h')), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h'),
    ← ENNReal.toReal_add (ne_of_matrix_lem_4 _ h) (ne_of_matrix_lem_4 _ h')]
  simp only [auxDef_10820, matrix_eq_lem_135, mul_add, ENNReal.tsum_add]

theorem le_of_matrix_lem_73 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    A.aux_sym_358 (s * t) S ≤ A.aux_sym_358 s (aux_sym_4418 t S) + A.aux_sym_358 t S := by
  have h' : A.AuxNs457 (aux_sym_4418 t S) := of_matrix_lem_316 _ h
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h'),
    ← ENNReal.toReal_add (ne_of_matrix_lem_4 _ h') (ne_of_matrix_lem_4 _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_of_matrix_lem_4 _ h', ne_of_matrix_lem_4 _ h⟩) ?_
  simp only [auxDef_10820, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact le_of_matrix_lem_185 ℓ s t S

theorem eq_of_matrix_lem_280 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) = aux_sym_3844.aux_sym_6360 S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) ≤ aux_sym_3844.aux_sym_6360 S := by
    rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have aux_sym_6395 : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, aux_sym_6589, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact aux_sym_6589 (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : aux_sym_4418 ((t.conjTranspose * t).adjugate * t.conjTranspose) (aux_sym_4418 t S) = S := by
    rw [← aux_eq_lem_5628, Matrix.mul_assoc, Matrix.adjugate_mul, eq_of_matrix_lem_485 aux_sym_6395, aux_eq_lem_16298]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (aux_sym_4418 t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem log_eq_of_matrix_lem {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.AuxNs457 S) : A.aux_sym_358 ((q : ℤ) • t) S = A.aux_sym_358 t S + aux_sym_3844.aux_sym_6360 S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ aux_sym_3844.aux_sym_6360 S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), aux_eq_lem_10292 (ne_of_matrix_lem_4 _ h), log_ennreal_eq_of_matrix_lem_2 hq', eq_of_matrix_lem_280 ht,
    ENNReal.toReal_add (ne_of_matrix_lem_4 _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end aux_sym_4249.AuxNs5466
