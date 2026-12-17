module
public import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Matrix.MatrixDetPrimeEq4
import Proofs.Prime.PrimeLogFinsupp2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open AuxStruct26 AuxStruct26.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem matrix_eq_lem_6 [DecidableEq ι] : aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem eq_of_matrix_lem_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem eq_of_matrix_lem_423 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    aux_sym_9362 R (Matrix.fromCols s t) = Matrix.fromCols (aux_sym_9362 R s) (aux_sym_9362 R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem eq_of_matrix_lem_925 {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    aux_sym_9362 R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (aux_sym_9362 R s) 0 0 (aux_sym_9362 R t) := by
  ext (i | i) (j | j) <;> simp [aux_sym_9362]
end Cast

private theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) := by
  simp only [aux_sym_4418, eq_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_195]
private theorem aux_eq_lem_5026 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (U : ι → M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 U = Finset.univ.inf fun j => (U j).aux_sym_254 (aux_sym_9362 K (matrixDef_26 ℤ fun _ : Unit => j)) := by
  simp only [aux_sym_9362, ← Int.coe_castRingHom, eq_of_ring_hom_lem_13, Finset.inf_univ_eq_iInf]
  rfl
private theorem aux_eq_lem_78 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    AuxStruct26.Sub.aux_decl_151 X = Finset.univ.inf fun j => (X j).aux_sym_254 (aux_sym_9362 K (matrixDef_26 ℤ fun i : ι => (i, j))) := by
  rw [finset_eq_lem_34 X]
  simp only [aux_sym_9362, ← Int.coe_castRingHom, eq_of_ring_hom_lem_13]
private theorem matrix_finset_le_lem_2 {K : Type} [Field K] {M : aux_sym_3844.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (matrixDef_26 K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).aux_sym_254 (matrixDef_26 K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine iff_of_finset_lem_65.2 fun k _ => aux_iff_lem_77.2 ?_
  by_cases h : k = j
  · subst h
    simpa [aux_sym_9294, matrixDef_26] using hx
  · simp only [aux_sym_9294, matrixDef_26, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem of_matrix_finset_lem_6 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.aux_sym_2528 ℓ (s.inf fun j => (S j).aux_sym_254 (aux_sym_9362 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.aux_sym_2528 ℓ (S j)).aux_sym_254 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.aux_sym_6286 ℓ).aux_eq_lem_9487 A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.aux_sym_4424, ih]
    ac_rfl
theorem aux_eq_lem_9487 : A.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.aux_sym_6286 ℓ).aux_eq_lem_9487 A.mass
theorem aux_eq_lem_7196 : A.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.aux_sym_6286 ℓ).aux_eq_lem_7196
theorem aux_eq_lem_9675 (S S' : A.M.Sub ι) : A.aux_sym_2528 ℓ (S ⊓ S') = A.aux_sym_2528 ℓ S ⊓ A.aux_sym_2528 ℓ S' :=
  (A.aux_sym_6286 ℓ).aux_eq_lem_9675 S S'
theorem of_matrix_lem_71 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_2528 ℓ (aux_decl_255 t S) = A.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
  change A.aux_sym_2528 ℓ (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t) ⊥) = _
  rw [A.aux_sym_4424, aux_eq_lem_7196]
theorem aux_eq_lem_6194 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.aux_sym_2528 ℓ (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = AuxStruct26.Sub.aux_decl_151 fun j => A.aux_sym_2528 ℓ (S j) := by
  classical
  rw [aux_eq_lem_78, of_matrix_finset_lem_6, finset_eq_lem_34]
  refine inf_eq_right.2 fun x hx => aux_lem_614.2 fun p => ?_
  have hj := aux_iff_lem_77.mp ((iff_of_finset_lem_65.mp hx) p.2 (Finset.mem_univ _))
  exact aux_lem_614.1 ((A.fld_288 ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem finset_lem_87 (U : ι → A.M.Sub Unit) : A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_3244 U) =
    Finset.univ.inf fun j => (A.aux_sym_2528 ℓ (U j)).aux_sym_254 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [aux_eq_lem_5026, of_matrix_finset_lem_6]
  refine inf_eq_right.2 fun x hx => aux_lem_614.2 fun j => ?_
  have hj := aux_iff_lem_77.mp ((iff_of_finset_lem_65.mp hx) j (Finset.mem_univ j))
  exact aux_lem_614.1 ((A.fld_288 ℓ (U j)).1.2.1 hj) ()
theorem eq_of_matrix_lem_125 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.aux_sym_2528 ℓ (aux_sym_4418 t S) = (A.aux_sym_2528 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.aux_sym_6195 ℓ t S)
  have hq : aux_sym_9362 ℚ s * aux_sym_9362 ℚ t = 1 := by
    rw [← eq_of_matrix_lem_2, h, matrix_eq_lem_6]
  have hsub : (1 : Matrix κ κ ℚ) - aux_sym_9362 ℚ t * aux_sym_9362 ℚ s = aux_sym_9362 ℚ (1 - t * s) := by
    rw [show aux_sym_9362 ℚ (1 - t * s) = aux_sym_9362 ℚ 1 - aux_sym_9362 ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, eq_of_matrix_lem_2,
      matrix_eq_lem_6]
  have e : aux_sym_4418 t S = ((⊤ : A.M.Sub κ) ⊓ aux_sym_254 (aux_sym_9362 ℚ s) S) ⊓ aux_sym_254 (aux_sym_9362 ℚ (1 - t * s)) ⊥ := by
    change map (aux_sym_9362 ℚ t) S = _
    rw [aux_eq_lem_11470 hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.aux_sym_4424, A.aux_sym_4424, aux_eq_lem_7196, aux_eq_lem_11470 h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem ennreal_of_matrix_lem_3 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ S).map t) ((A.pl ℓ).T.aux_sym_9569 ϑ ((A.aux_sym_2528 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)) := by
  have hX := A.fld_288 ℓ S
  have hK := A.fld_288 ℓ (aux_decl_255 t S)
  rw [of_matrix_lem_71] at hK
  have e := AuxNs2181.ennreal_of_matrix_lem t hX.1 hK.1 h
  rw [hK.2, hX.2, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _)) (mul_nonneg h (aux_sym_3844.aux_le_lem_9167 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem det_eq_of_matrix_lem_5 [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : aux_sym_4418 t S = ⊤) :
    A.matrixEnnrealNnrealDef_2 ℓ (p * t) S = A.matrixEnnrealNnrealDef_2 ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.aux_sym_2528 ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_fld_28 t _ (A.fld_288 ℓ S).1.1
  have hS' : AuxStruct26.Sub.map (aux_sym_9362 ℚ t) S = ⊤ := hS
  have hle : (A.aux_sym_2528 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.aux_sym_6195 ℓ t S).trans (by rw [hS', aux_eq_lem_9487])
  have hu : IsUnit (aux_sym_9362 ℚ p).det := by
    rw [show (aux_sym_9362 ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have aux_sym_2202 : AuxStruct26.Sub.map (aux_sym_9362 ℚ (p * t)) S = ⊤ := by
    rw [eq_of_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_195, hS']
    exact eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  unfold matrixEnnrealNnrealDef_2
  rw [aux_sym_2202, hS', aux_eq_lem_9487, ← AuxStruct26.Sub.aux_eq_lem_195, AuxNs2181.of_matrix_det_lem_5 A ℓ hp hY hle, AuxNs2181.det_of_matrix_lem_15 A ℓ hp,
      add_comm]

theorem eq_zero_of_matrix_lem_19 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 t S)) ((A.aux_sym_2528 ℓ S).map t) = 0
  rw [eq_of_matrix_lem_125 ℓ h, AuxStruct318.aux_eq_zero_lem_1373]
theorem of_matrix_lem_37 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (s * t) S + (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_decl_255 s (aux_sym_4418 t S))) ((A.aux_sym_2528 ℓ (aux_decl_255 (s * t) S)).map t) =
      A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) + A.matrixEnnrealNnrealDef_2 ℓ t S := by
  have hK : (A.aux_sym_2528 ℓ (aux_decl_255 (s * t) S)).map t = (A.aux_sym_2528 ℓ S).map t ⊓ AuxStruct26.Sub.aux_sym_254 s ⊥ := by
    rw [of_matrix_lem_71, ← AuxStruct26.Sub.aux_eq_lem_255, eq_of_matrix_lem_378]
  have htX : (A.aux_sym_2528 ℓ S).map t ≤ A.aux_sym_2528 ℓ (aux_sym_4418 t S) := A.aux_sym_6195 ℓ t S
  have hsY : (A.aux_sym_2528 ℓ (aux_sym_4418 t S)).map s ≤ A.aux_sym_2528 ℓ (aux_sym_4418 s (aux_sym_4418 t S)) := A.aux_sym_6195 ℓ s _
  unfold matrixEnnrealNnrealDef_2
  rw [show AuxStruct26.Sub.map (aux_sym_9362 ℚ (s * t)) S = aux_sym_4418 s (aux_sym_4418 t S) from aux_eq_lem_5628 s t S, hK, ←
      AuxStruct26.Sub.aux_eq_lem_195, of_matrix_lem_71,
    (A.pl ℓ).T.rel_add (aux_lem_91 s htX) hsY, AuxStruct318.eq_of_matrix_lem_835 _ s htX, add_assoc]
  congr 2
  exact AuxStruct318.aux_eq_lem_146 _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem le_of_matrix_lem_185 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (s * t) S ≤ A.matrixEnnrealNnrealDef_2 ℓ s (aux_sym_4418 t S) + A.matrixEnnrealNnrealDef_2 ℓ t S :=
  le_self_add.trans_eq (of_matrix_lem_37 ℓ s t S)
theorem ennreal_eq_of_matrix_lem {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (q • t) S = A.matrixEnnrealNnrealDef_2 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)) := by
  classical
  have hc : aux_sym_9362 ℚ (q • t) = (q : ℚ) • aux_sym_9362 ℚ t := by
    ext i j
    simp [aux_sym_9362]
  have hI : AuxStruct26.Sub.map (aux_sym_9362 ℚ (q • t)) S = AuxStruct26.Sub.map (aux_sym_9362 ℚ t) S := by
    refine le_antisymm (hc ▸ aux_le_lem_6595 _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (aux_sym_9362 ℚ t), ← hc]
    exact aux_le_lem_6595 _ _ _
  have hX : (A.aux_sym_2528 ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.matrix_fld_28 t _ (A.fld_288 ℓ S).1.1
  have hm : (A.aux_sym_2528 ℓ S).map (q • t) = (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ q) ((A.aux_sym_2528 ℓ S).map t) := by
    rw [← A.aux_sym_3447 ℓ _ hX q hq, AuxStruct26.Sub.aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul]
  unfold matrixEnnrealNnrealDef_2
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.aux_sym_2354 _ (Nat.cast_nonneg _) _ hX) (A.aux_sym_6195 ℓ t S),
    ennreal_of_matrix_lem_3 ℓ t S (Nat.cast_nonneg _)]
theorem matrix_eq_lem_135 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromBlocks t 0 0 t') (aux_decl_764 S S') = A.matrixEnnrealNnrealDef_2 ℓ t S + A.matrixEnnrealNnrealDef_2 ℓ t' S' := by
  unfold matrixEnnrealNnrealDef_2
  rw [eq_of_matrix_lem_925, matrix_eq_lem_95, A.fld_2377, A.fld_2377, matrix_eq_lem_95, AuxStruct318.aux_eq_lem_368]
theorem eq_of_matrix_lem_39 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.matrixEnnrealNnrealDef_2 ℓ (t.submatrix f.symm e.symm) (aux_decl_290 e S) = A.matrixEnnrealNnrealDef_2 ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), aux_sym_2775 ℤ g.symm * aux_sym_2775 ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [aux_sym_2775, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), aux_sym_9362 ℚ (aux_sym_2775 ℤ g) = aux_sym_2775 ℚ g := by
    intro α β g
    ext a b
    simp [aux_sym_9362, aux_sym_2775, apply_ite]
  have key : t.submatrix f.symm e.symm * aux_sym_2775 ℤ e = aux_sym_2775 ℤ f * t := by
    ext k i
    simp only [aux_sym_2775, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : aux_decl_290 e S = aux_sym_4418 (aux_sym_2775 ℤ e) S := by
    change AuxStruct26.Sub.map (aux_sym_2775 ℚ e) S = AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_sym_2775 ℤ e)) S
    rw [hc]
  unfold matrixEnnrealNnrealDef_2
  rw [show AuxStruct26.Sub.map (aux_sym_9362 ℚ (t.submatrix f.symm e.symm)) (aux_decl_290 e S) = aux_sym_4418 (aux_sym_2775 ℤ f) (aux_sym_4418 t S)
      by
      rw [hS]
      change aux_sym_4418 _ (aux_sym_4418 (aux_sym_2775 ℤ e) S) = _
      rw [← aux_eq_lem_5628, ← aux_eq_lem_5628, key],
    hS, eq_of_matrix_lem_125 ℓ (hP e) S, eq_of_matrix_lem_125 ℓ (hP f) (aux_sym_4418 t
        S), AuxStruct26.Sub.aux_eq_lem_195, key, ← AuxStruct26.Sub.aux_eq_lem_195,
    AuxStruct318.of_matrix_lem_44 _ (hP f)]
theorem eq_of_matrix_lem_625 (g : aux_sym_4202 aux_sym_247) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ t ((A.act.hom g).app ι S) = A.matrixEnnrealNnrealDef_2 ℓ t S := by
  unfold matrixEnnrealNnrealDef_2
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.aux_sym_2528 ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.fld_288 ℓ X).1.1
  rw [← (A.act.hom g).aux_sym_2216, ← A.fld_1185, ← A.fld_1185, ← (A.aux_sym_2198 ℓ).map g t _ (hC S),
    (A.aux_sym_2198 ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.matrix_fld_28 t _ (hC S))]
theorem matrix_eq_lem_88 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.auxDef_9267 ℓ S S' = A.aux_sym_9836 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 S S') := by
  simp only [auxDef_9267, aux_sym_9836, aux_decl_764, eq_of_matrix_lem_423, matrix_eq_lem_6, matrix_eq_lem_72,
    Sub.aux_lem_78, A.fld_2377]
theorem eq_of_matrix_lem_838 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.aux_sym_9836 ℓ t S = (A.matrixEnnrealNnrealDef_2 ℓ t S).toReal :=
  rfl
theorem aux_ne_lem_227 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) : A.matrixEnnrealNnrealDef_2 ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem aux_eq_lem_10292 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) : A.aux_sym_358 t S = (A.auxDef_10820 t S).toReal := by
  unfold aux_sym_279.aux_sym_358 aux_sym_279.auxDef_10820
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (aux_ne_lem_227 ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), eq_of_matrix_lem_838]
theorem log_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.auxDef_10820 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.aux_sym_9836 ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), eq_of_matrix_lem_838]
theorem log_ennreal_eq_of_matrix_lem_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 (q • t) S = A.auxDef_10820 t S + ENNReal.ofReal (aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)))
      (aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) * Real.log |(q : ℝ)|) := by
    convert (log_lem q).mul_right (aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.matrixEnnrealNnrealDef_2 ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.matrixEnnrealNnrealDef_2 ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S))) := fun ℓ => by
    rw [ennreal_eq_of_matrix_lem ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold aux_sym_279.auxDef_10820
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem le_of_matrix_lem_184 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (aux_sym_9362 ℚ t) ≤ S') : (A.red P S).map (aux_sym_9362 _ t) ≤ A.red P S' :=
  (A.aux_sym_8319 P t S).1.trans ((A.red P).monotone h)
private theorem finset_of_matrix_sum_lem {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (aux_sym_9362 ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).aux_sym_254 (aux_sym_9362 ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).aux_sym_254 (aux_sym_9362 ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).aux_sym_254 (aux_sym_9362 _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => iff_of_matrix_lem_2.1 (le_of_matrix_lem_184 P
      (iff_of_matrix_lem_2.2
    (Finset.inf_le (f := fun k => (U k).aux_sym_254 (aux_sym_9362 ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine finset_le_of_matrix_sum_lem _ (fun j => aux_sym_9362 _ (i j)) ?_ fun j => le_of_matrix_lem_184 P (hU j)
  have e := congrArg (Int.castRingHom (aux_sym_7243 P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (eq_of_matrix_lem_2 _ (i j) (p j)).symm
theorem aux_sym_8649 : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  aux_sym_3844.aux_eq_lem_8229 le_top <| by
    rw [A.aux_sym_9838, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, A.toAuxStruct53.mass, (A.res P).mass]
theorem aux_eq_lem_8812 : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (aux_sym_3844.aux_eq_lem_8229 bot_le <| by rw [A.aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398]).symm
theorem aux_eq_lem_7621 (U : ι → A.M.Sub Unit) : A.red P (aux_sym_10033.aux_sym_3244 U) = aux_sym_10033.aux_sym_3244 fun j => A.red P (U j) := by
  classical
  rw [aux_eq_lem_5026, aux_eq_lem_5026,
    finset_of_matrix_sum_lem P _ (fun j => (matrixDef_26 ℤ fun _ : Unit => j).transpose) (matrix_sum_eq_lem _ ι)]
  intro j
  simpa only [aux_sym_9362, ← Int.coe_castRingHom, Matrix.transpose_map, eq_of_ring_hom_lem_13] using matrix_finset_le_lem_2 U j
theorem aux_eq_lem_15439 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = AuxStruct26.Sub.aux_decl_151 fun j => A.red P (S j) := by
  classical
  rw [aux_eq_lem_78, aux_eq_lem_78,
    finset_of_matrix_sum_lem P _ (fun j => (matrixDef_26 ℤ fun i : ι => (i, j)).transpose) (matrix_sum_eq_lem_5 _ ι J)]
  intro j
  rw [← aux_eq_lem_78]
  simpa only [aux_sym_9362, ← Int.coe_castRingHom, Matrix.transpose_map, eq_of_ring_hom_lem_13] using matrix_le_lem_55 S j
theorem le_of_matrix_lem_131 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ t)) ≤ A.red P S ⊓ (A.red P S').aux_sym_254 (aux_sym_9362 _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (iff_of_matrix_lem_2.1 (le_of_matrix_lem_184 P (iff_of_matrix_lem_2.2 inf_le_right)))
theorem le_of_matrix_lem_45 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.matrixEnnrealNnrealDef_2 P t S ≠ ∞) :
    AuxStruct315.aux_decl_247 (A.red P (aux_sym_4418 t S)) (X.map (aux_sym_9362 _ t) : (A.res P).M.Sub κ) +
      AuxStruct315.aux_decl_247 (A.red P (aux_decl_255 t S)) (X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 _ t) ⊥) ≤
    AuxStruct315.aux_decl_247 (A.red P S) X + 2 * A.aux_sym_9836 P t S := by
  set c := aux_sym_9362 (aux_sym_7243 P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.aux_sym_8319 P t S
  have h_step_29674 : AuxStruct315.aux_decl_247 (A.red P (aux_sym_4418 t S)) (T.map c) ≤ A.aux_sym_9836 P t S := by
    rw [aux_sym_3844.aux_eq_lem_3923 hI, ← aux_sym_3844.aux_eq_lem_7888 hI, eq_of_matrix_lem_838]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (aux_decl_255 t S) ≤ T ⊓ AuxStruct26.Sub.aux_sym_254 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (iff_of_matrix_lem_2.1 ?_)
    rw [← aux_eq_lem_8812 (A := A) P]
    exact le_of_matrix_lem_184 P (iff_of_matrix_lem_2.2 inf_le_right)
  have h_step_10229 : AuxStruct315.aux_decl_247 (A.red P (aux_decl_255 t S)) (T ⊓ AuxStruct26.Sub.aux_sym_254 c ⊥) ≤ A.aux_sym_9836 P t S := by
    have := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ t) S
    have := aux_sym_3844.eq_of_matrix_lem_354 c T
    have := A.aux_sym_9838 P (aux_sym_4418 t S)
    have := A.aux_sym_9838 P (aux_decl_255 t S)
    have := A.aux_sym_9838 P S
    rw [aux_sym_3844.aux_eq_lem_3923 hI] at h_step_29674
    rw [AuxStruct315.aux_eq_lem_10867, aux_sym_3844.aux_eq_lem_3923 hK]
    simp only [aux_sym_4418, aux_decl_255] at *
    linarith
  linarith [aux_sym_3844.le_of_matrix_lem_153 c T X,
    AuxStruct315.aux_le_lem_7107 (A.red P (aux_sym_4418 t S)) (T.map c) (X.map c),
    AuxStruct315.aux_le_lem_7107 (A.red P (aux_decl_255 t S)) (T ⊓ AuxStruct26.Sub.aux_sym_254 c ⊥) (X ⊓ AuxStruct26.Sub.aux_sym_254 c ⊥)]

end aux_sym_279
end aux_sym_4249
