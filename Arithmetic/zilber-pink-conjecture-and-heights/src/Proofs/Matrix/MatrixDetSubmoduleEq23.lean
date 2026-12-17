module
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureMatrixFilter20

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
theorem aux_sym_10662 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : aux_sym_47 W (s * t) x = aux_sym_47 W s (aux_sym_47 W t x) :=
  aux_sym_4249.aux_sym_10662 s t x

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → W) : aux_sym_47 W (aux_sym_2775 R e) x = x ∘ e.symm := by
  funext k
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [aux_sym_2775]
  · simp [aux_sym_2775, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem aux_sym_5362 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    aux_sym_47 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (aux_sym_47 W t (x ∘ .inl)) (aux_sym_47 W t' (x ∘ .inr)) := by
  rw [aux_sym_4249.aux_sym_5362]; simp; rfl

theorem aux_eq_lem_11123 (x : ι ⊕ κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_2340 ι κ)) x = x ∘ .inl := by
  funext i; simp [aux_sym_4249.aux_sym_9294, aux_sym_9362, aux_sym_2340]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → W) : aux_sym_47 W (aux_sym_9362 R (aux_sym_8832 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [aux_sym_4249.aux_sym_9294, aux_sym_9362, aux_sym_8832]
  · rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single k (fun k' _ h => by simp [aux_sym_9362, aux_sym_8832, Ne.symm h]) (by simp)]
    simp [aux_sym_9362, aux_sym_8832]
end AuxStruct247

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem aux_sym_206 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, aux_sym_47 A.M.W t x = y := Submodule.mem_map

private theorem iff_of_matrix_lem {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.aux_sym_254 t).1 ↔ aux_sym_47 A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem aux_iff_lem_49 {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (aux_decl_290 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [aux_sym_206]
  simp only [aux_eq_lem_9130]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem aux_iff_lem_229 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (aux_decl_764 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem aux_iff_lem_1693 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, iff_of_matrix_lem, aux_eq_lem_13923]

theorem aux_iff_lem_293 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (aux_sym_8652 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [aux_sym_8652, aux_sym_206]
  simp only [aux_eq_lem_11123]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem i_inf_iff_lem [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem aux_iff_lem_857 {U : ι → A.M.Sub Unit} {y} : y ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [aux_sym_10033.aux_sym_3244, i_inf_iff_lem]
  refine forall_congr' fun j => ?_
  change aux_sym_47 A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem aux_eq_lem_1975 (S : A.M.Sub ι) : aux_decl_290 (.refl ι) S = S :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_1709]; rfl

theorem aux_eq_lem_8751 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : aux_decl_290 f (aux_decl_290 e S) = aux_decl_290 (e.trans f) S :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_1709, aux_iff_lem_1709, aux_iff_lem_1709]; rfl

theorem aux_eq_lem_14011 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    aux_decl_290 (e.sumCongr f) (aux_decl_764 S S') = aux_decl_764 (aux_decl_290 e S) (aux_decl_290 f S') :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_1709, aux_iff_lem_1709]; rfl

theorem aux_eq_lem_3489 (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_290 (.sumComm ι κ) (aux_decl_764 S S') = aux_decl_764 S' S :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229]; exact and_comm

theorem aux_eq_lem_7949 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    aux_decl_290 (.sumAssoc ι κ μ) (aux_decl_764 (aux_decl_764 S S') S'') = aux_decl_764 S (aux_decl_764 S' S'') :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229, aux_iff_lem_229]; exact and_assoc

theorem aux_eq_lem_15192 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_290 (.emptySum ι κ) (aux_decl_764 S S') = S' := by
  refine aux_eq_lem_3783 fun y => ?_
  rw [aux_iff_lem_1709, aux_iff_lem_229, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem aux_eq_lem_13057 (U : A.M.Sub Unit) : aux_sym_10033.aux_sym_3244 (fun _ : Unit => U) = U :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_857]; exact ⟨fun h => h (), fun h _ => h⟩

theorem aux_eq_lem_9513 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 (Sum.elim U U') = aux_decl_764 (aux_sym_10033.aux_sym_3244 U) (aux_sym_10033.aux_sym_3244 U') :=
  aux_eq_lem_3783 fun y => by rw [aux_iff_lem_857, aux_iff_lem_229, aux_iff_lem_857, aux_iff_lem_857, Sum.forall]; rfl

theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) :=
  aux_eq_lem_3783 fun y => by
    have hc : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t := by ext m i; simp [aux_sym_9362, Matrix.mul_apply]
    simp only [aux_sym_4418, aux_sym_206, hc, aux_sym_4249.aux_sym_10662]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem aux_eq_lem_16298 [DecidableEq ι] (S : A.M.Sub ι) : aux_sym_4418 (1 : Matrix ι ι ℤ) S = S := by
  have hc : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [aux_sym_9362, Matrix.one_apply]
  refine aux_eq_lem_3783 fun y => ?_
  rw [aux_sym_4418, hc, aux_sym_206]
  simp only [aux_sym_4249.aux_sym_324]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem eq_of_matrix_lem_20 (q : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (q • t) = (q : ℚ) • aux_sym_9362 ℚ t := by
  ext k i; simp [aux_sym_9362]

theorem eq_of_matrix_lem_485 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (q • t) S = aux_sym_4418 t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_sym_4418, aux_sym_206, eq_of_matrix_lem_20, aux_sym_4249.aux_eq_lem_12521]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem eq_of_matrix_lem_444 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    aux_sym_4418 (t.submatrix f.symm id) S = aux_decl_290 f (aux_sym_4418 t S) := by
  refine aux_eq_lem_3783 fun y => ?_
  rw [aux_iff_lem_1709, aux_sym_4418, aux_sym_4418, aux_sym_206, aux_sym_206]
  have hact (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (t.submatrix f.symm id)) x = aux_sym_47 A.M.W (aux_sym_9362 ℚ t) x ∘ f.symm :=
    funext fun k => by simp [aux_sym_4249.aux_sym_9294, aux_sym_9362]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem matrix_eq_lem_195 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    aux_sym_4418 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = aux_decl_764 (aux_sym_4418 t S) (aux_sym_4418 t' S') := by
  refine aux_eq_lem_3783 fun y => ?_
  have hc : aux_sym_9362 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (aux_sym_9362 ℚ t) 0 0 (aux_sym_9362 ℚ t') := by
    simp [aux_sym_9362, Matrix.fromBlocks_map]
  simp only [aux_sym_4418, hc, aux_sym_206, aux_iff_lem_229, aux_sym_5362]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem aux_eq_lem_9592 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    aux_sym_8652 (aux_decl_290 (.sumSumSumComm ι κ ι' κ') (aux_decl_764 X Y)) = aux_decl_764 (aux_sym_8652 X) (aux_sym_8652 Y) := by
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_iff_lem_293, aux_iff_lem_1709, aux_iff_lem_229]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem aux_eq_lem_10357 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (aux_decl_290 (.sumSumSumComm ι κ ι' κ') (aux_decl_764 X Y)) = aux_decl_764 (flat X) (flat Y) := by
  refine aux_eq_lem_3783 fun y => ?_
  simp only [aux_iff_lem_1693, aux_iff_lem_1709, aux_iff_lem_229]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem aux_lem_24571 (S : A.M.Sub ι) (S' : A.M.Sub κ) : aux_decl_764 S S' =
    S.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_2340 κ ι) * aux_sym_2775 ℚ (.sumComm ι κ)) := by
  refine aux_eq_lem_3783 fun y => ?_
  rw [aux_iff_lem_229, aux_iff_lem_49, iff_of_matrix_lem, iff_of_matrix_lem, aux_sym_10662, aux_eq_lem_9130, aux_eq_lem_11123, aux_eq_lem_11123]
  rfl

theorem aux_eq_lem_12240 (φ : A.M.toAuxStruct26.Hom A.M.toAuxStruct26) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (aux_decl_764 S S') = aux_decl_764 (φ.app ι S) (φ.app κ S') := by
  rw [aux_lem_24571, aux_lem_24571, map_inf, φ.matrix_fld_24, φ.matrix_fld_24]

theorem aux_le_lem_8962 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : 0 ≤ A.aux_sym_358 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem aux_eq_lem_10667 (g : aux_sym_4202 aux_sym_247) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_358 t ((A.act.hom g).app ι S) = A.aux_sym_358 t S := by
  simp only [aux_sym_279.aux_sym_358, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_625]

theorem eq_of_matrix_lem_182 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.aux_sym_358 (t.submatrix f.symm e.symm) (aux_decl_290 e S) = A.aux_sym_358 t S := by
  simp only [aux_sym_279.aux_sym_358, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_39]

theorem matrix_eq_lem_49 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.AuxNs457 S)
    (h' : A.AuxNs457 S') : A.aux_sym_358 (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.aux_sym_358 t S + A.aux_sym_358 t' S' := by
  have h₁ := aux_sym_279.ne_of_matrix_lem_4 t h; have h₂ := aux_sym_279.ne_of_matrix_lem_4 t' h'
  rw [aux_sym_279.aux_sym_358, aux_sym_279.aux_sym_358, aux_sym_279.aux_sym_358, ← (aux_sym_279.log_of_matrix_lem h₁).tsum_add (aux_sym_279.log_of_matrix_lem h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.matrix_eq_lem_135,
    ENNReal.toReal_add (aux_sym_279.aux_ne_lem_227 ℓ h₁) (aux_sym_279.aux_ne_lem_227 ℓ h₂), mul_add]

theorem le_of_matrix_lem_73 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    A.aux_sym_358 (s * t) S ≤ A.aux_sym_358 s (aux_sym_4418 t S) + A.aux_sym_358 t S := by
  have h₁ := aux_sym_279.ne_of_matrix_lem_4 t h; have h₂ := aux_sym_279.ne_of_matrix_lem_4 s (of_matrix_lem_316 (aux_sym_9362 ℚ t) h)
  have h₃ := aux_sym_279.ne_of_matrix_lem_4 (s * t) h
  have hle : A.auxDef_10820 (s * t) S ≤ A.auxDef_10820 s (aux_sym_4418 t S) + A.auxDef_10820 t S := by
    rw [aux_sym_279.auxDef_10820, aux_sym_279.auxDef_10820, aux_sym_279.auxDef_10820, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact aux_sym_279.le_of_matrix_lem_185 ℓ s t S
  rw [aux_sym_279.aux_eq_lem_10292 h₁, aux_sym_279.aux_eq_lem_10292 h₂, aux_sym_279.aux_eq_lem_10292 h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem matrix_lem_4 [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, aux_sym_6589, h_step_22868⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) h_step_22868
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact aux_sym_6589 (ht (by rw [htv, Matrix.mulVec_zero]))

theorem eq_of_matrix_lem_280 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) = aux_sym_3844.aux_sym_6360 S := by
  classical
  obtain ⟨s, hst, hq⟩ := matrix_lem_4 ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • aux_sym_9362 ℚ s) * aux_sym_9362 ℚ t = 1 := by
    have h1 : aux_sym_9362 ℚ s * aux_sym_9362 ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [aux_sym_9362, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have aux_sym_5181 : (AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) ⊥ : A.M.Sub ι) = ⊥ := aux_eq_lem_3783 fun x => by
    rw [iff_of_matrix_lem]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← aux_sym_4249.aux_sym_324 (R := ℚ) x, ← hinv, aux_sym_4249.aux_sym_10662, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S]
  rw [aux_sym_5181, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

theorem log_eq_of_matrix_lem {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.AuxNs457 S) : A.aux_sym_358 ((q : ℤ) • t) S = A.aux_sym_358 t S + aux_sym_3844.aux_sym_6360 S * Real.log q := by
  have aux_sym_2439 : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := aux_sym_279.ne_of_matrix_lem_4 t h; have h₂ := aux_sym_279.ne_of_matrix_lem_4 ((q : ℤ) • t) h
  have hpos : 0 ≤ aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [aux_sym_279.aux_eq_lem_10292 h₁, aux_sym_279.aux_eq_lem_10292 h₂, aux_sym_279.log_ennreal_eq_of_matrix_lem_2 aux_sym_2439, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, eq_of_matrix_lem_280 ht]
  simp

end aux_sym_4249.AuxNs5466
