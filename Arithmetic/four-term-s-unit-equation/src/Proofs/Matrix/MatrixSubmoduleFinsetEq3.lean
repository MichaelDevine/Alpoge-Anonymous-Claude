module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq3
public import Proofs.Matrix.MatrixLinearMapRingHom11
public import Proofs.Matrix.MatrixEnnrealEqZero
import Proofs.Measure.MeasurePolyFilter

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs5324
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem matrix_eq_lem_6 [DecidableEq ι] : aux_sym_9362 ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem : aux_sym_9362 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem eq_of_matrix_lem_2 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s * t) = aux_sym_9362 ℚ s * aux_sym_9362 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem aux_eq_lem_103 (s t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (s - t) = aux_sym_9362 ℚ s - aux_sym_9362 ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem eq_of_matrix_lem_299 (q : ℤ) (t : Matrix κ ι ℤ) : aux_sym_9362 ℚ (q • t) = (q : ℚ) • aux_sym_9362 ℚ t := by ext; simp

theorem eq_of_matrix_lem_423 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    aux_sym_9362 ℚ (fromCols t t') = fromCols (aux_sym_9362 ℚ t) (aux_sym_9362 ℚ t') := Matrix.fromCols_map _ _ _

theorem eq_of_matrix_lem_553 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    aux_sym_9362 ℚ (fromRows t t') = fromRows (aux_sym_9362 ℚ t) (aux_sym_9362 ℚ t') := Matrix.fromRows_map _ _ _

theorem eq_of_matrix_lem_925 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    aux_sym_9362 ℚ (fromBlocks t 0 0 t') = fromBlocks (aux_sym_9362 ℚ t) 0 0 (aux_sym_9362 ℚ t') := by
  simp [aux_sym_9362, Matrix.fromBlocks_map]

theorem matrix_injective_lem : Function.Injective (aux_sym_9362 ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem lt_of_matrix_lem_8 (t : Matrix κ ι ℚ) : 0 < matrixProdDef_7 t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem eq_of_matrix_lem_804 (t : Matrix κ ι ℚ) : aux_sym_9362 ℚ (aux_sym_4669 t) = (matrixProdDef_7 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ matrixProdDef_7 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (matrixProdDef_7 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, aux_sym_4669, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem aux_lem_29426 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ aux_sym_9362 ℚ u = (q : ℚ) • t :=
  ⟨matrixProdDef_7 t, aux_sym_4669 t, by exact_mod_cast (lt_of_matrix_lem_8 t).ne', by exact_mod_cast eq_of_matrix_lem_804 t⟩

theorem matrix_ne_zero_lem_2 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ aux_sym_9362 ℚ u = (q : ℚ) • t ∧ aux_sym_9362 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := aux_lem_29426 t
  obtain ⟨q', u', hq', h'⟩ := aux_lem_29426 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [eq_of_matrix_lem_299, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [eq_of_matrix_lem_299, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem aux_eq_lem_1696 (h : X ≤ aux_sym_254 (t - t') ⊥) {x} (hx : x ∈ X.1) : aux_sym_47 M.W t x = aux_sym_47 M.W t' x := by
  have := aux_sym_334.1 (iff_of_matrix_lem.1 (h hx))
  rwa [eq_of_matrix_lem_242, sub_eq_zero] at this

theorem aux_eq_lem_31 (h : X ≤ aux_sym_254 (t - t') ⊥) : X.map t = X.map t' :=
  aux_eq_lem_16641 fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [aux_eq_lem_1696 h hx]

theorem aux_eq_lem_6030 (h : X ≤ aux_sym_254 (t - t') ⊥) : X ⊓ aux_sym_254 t ⊥ = X ⊓ aux_sym_254 t' ⊥ :=
  aux_eq_lem_16641 fun _ => and_congr_right fun hx => iff_of_matrix_lem.trans (aux_eq_lem_1696 h hx ▸ iff_of_matrix_lem.symm)

theorem matrix_lem_72 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.aux_sym_6126 X' ⊓ aux_sym_254 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ aux_sym_254 t' (X.map t) := aux_eq_lem_16641 fun y => by
  simp only [aux_sym_206, aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_sym_2933, aux_sym_324, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change aux_sym_47 M.W t (-x) + aux_sym_47 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem matrix_lem_32 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.aux_sym_6126 X' ⊓ aux_sym_254 (fromCols t t') ⊥ ⊓ aux_sym_254 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ aux_sym_254 t ⊥).aux_sym_6126 ⊥ := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_sym_2933, aux_sym_324, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem eq_of_matrix_lem_545 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.aux_sym_6126 X' ⊓ aux_sym_254 (fromBlocks t 0 0 t') ⊥ = (X ⊓ aux_sym_254 t ⊥).aux_sym_6126 (X' ⊓ aux_sym_254 t' ⊥) := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_5362, aux_sym_2933, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : aux_sym_279} {S : A.M.Sub ι}

theorem aux_lem_24248 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : aux_sym_9362 ℚ u = q • t)
    (S : A.M.Sub ι) : aux_sym_4418 u S = S.map t := by rw [aux_sym_4418, h, eq_of_matrix_lem_555 hq.isUnit]

theorem aux_lem_578 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : aux_sym_9362 ℚ u = q • t)
    (S : A.M.Sub ι) : aux_decl_255 u S = S ⊓ aux_sym_254 t ⊥ := by rw [aux_decl_255, h, eq_of_matrix_lem_911 hq.isUnit]

theorem aux_eq_lem_5628 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_sym_4418 (s * t) S = aux_sym_4418 s (aux_sym_4418 t S) := by
  rw [aux_sym_4418, eq_of_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_195]

theorem eq_of_matrix_lem_233 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_sym_4418 t (aux_decl_255 (s * t) S) = aux_decl_255 s (aux_sym_4418 t S) := by rw [aux_decl_255, eq_of_matrix_lem_2, ← aux_eq_lem_255, aux_sym_4418, eq_of_matrix_lem_378]

theorem of_matrix_lem_255 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : aux_decl_255 t (aux_decl_255 (s * t) S) = aux_decl_255 t S := by
  rw [aux_decl_255, aux_decl_255, eq_of_matrix_lem_2, ← aux_eq_lem_255, inf_assoc, ← eq_of_matrix_lem_9, inf_bot_eq]

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = fun k => x (e.symm k) :=
  eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) (fun k i h => by simp [aux_sym_2775, ← Equiv.eq_symm_apply, h]) x

theorem aux_iff_lem_1709 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [aux_eq_lem_9130] using hz
  · exact fun h => ⟨_, h, by simp [aux_eq_lem_9130]⟩

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = fun i => x (.inl i) :=
  eq_of_matrix_lem_220 Sum.inl _ (fun k => by simp [aux_sym_2340]) (fun k i h => by simp [aux_sym_2340, h]) x

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_8832]

omit [Fintype ι] [Fintype κ] in
theorem aux_eq_lem_9147 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem aux_eq_lem_6760 (X : A.M.Sub (ι ⊕ κ)) : aux_decl_255 (aux_sym_2340 ι κ) X = aux_decl_764 ⊥ (flat X) := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_iff_lem_1132, aux_sym_334, aux_eq_lem_11123, aux_eq_lem_13923]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, aux_eq_lem_9147]

theorem aux_eq_lem_961 (X : A.M.Sub κ) : aux_sym_4418 (aux_sym_8832 ι κ) X = aux_decl_764 ⊥ X := aux_eq_lem_16641 fun y => by
  simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_334, aux_eq_lem_13923]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, aux_eq_lem_9147]⟩

theorem eq_of_matrix_lem_389 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (aux_decl_290 e S).map (t.submatrix f.symm e.symm) = aux_decl_290 f (S.map t) := by
  refine Subtype.ext ?_
  simp only [eq_of_matrix_lem_4, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [aux_eq_lem_9130, aux_sym_831, Function.comp_def]

theorem eq_of_matrix_lem_257 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    aux_decl_290 e S ⊓ aux_sym_254 (t.submatrix f.symm e.symm) ⊥ = aux_decl_290 e (S ⊓ aux_sym_254 t ⊥) := aux_eq_lem_16641 fun x => by
  simp only [aux_iff_lem_49, aux_iff_lem_1709, iff_of_matrix_lem, aux_sym_334, aux_sym_831, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => aux_sym_47 A.M.W t (fun i => x (e i)) k = 0)

theorem aux_eq_lem_8528 (e : ι ≃ κ) (S : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (aux_decl_290 e S) = aux_sym_3844.aux_sym_6360 S := by
  have : S ⊓ aux_sym_254 (aux_sym_2775 ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := aux_sym_334.1 (iff_of_matrix_lem.1 hx.2)
    rw [aux_eq_lem_9130] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_2775 ℚ e) S, this, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

variable (d : AuxNs273 A)

theorem aux_eq_lem_8166 (e : ι ≃ κ) (hS : A.AuxNs457 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (aux_eq_lem_16641 fun x => (h x).trans aux_iff_lem_1709.symm)

theorem aux_eq_zero_lem_1715 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.AuxNs457 S := aux_eq_lem_13290 ⊥ S ▸ aux_sym_9692
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (aux_lem_33532 hS hS)
  rw [aux_eq_lem_13290 (aux_decl_290 _ _) S, d.aux_sym_6126 S S hS hS] at h
  linarith

theorem sum_eq_lem_175 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.AuxNs457 (S j)) →
    d.deg (aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.AuxNs457 (S j)) →
    d.deg (aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine aux_eq_lem_8166 d ((Equiv.refl ι).prodCongr e) (aux_lem_31152 fun j => hS (e j)) fun x => ?_
    rw [aux_sym_46, aux_sym_46]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (aux_eq_zero_lem_1715 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.AuxNs457 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.aux_sym_6126 _ _ (hS none) (aux_lem_31152 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine aux_eq_lem_8166 d e (aux_lem_33532 (hS none) (aux_lem_31152 hS')) fun x => ?_
    rw [aux_sym_46, aux_iff_lem_1132, aux_sym_46, Option.forall]
    rfl

theorem sum_eq_lem_266 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) : d.deg (aux_sym_10033.aux_sym_3244 U) = ∑ j, d.deg (U j) := by
  rw [← sum_eq_lem_175 d ι U h]
  refine aux_eq_lem_8166 d (Equiv.uniqueProd ι Unit) (aux_lem_31152 h) fun x => ?_
  rw [aux_sym_10033.aux_iff_lem_857, aux_sym_46]
  rfl

theorem aux_lem_32774 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ aux_sym_9692) (by
    simpa [aux_sym_3844.aux_eq_zero_lem_1398] using d.step ⊥ A.aux_mem_lem_1256)
  have e : (⊥ : A.M.Sub ι) = aux_sym_10033.aux_sym_3244 fun _ => ⊥ := aux_eq_lem_16641 fun x => by
    simp only [aux_sym_10033.aux_iff_lem_857, aux_sym_334, funext_iff, forall_const, Pi.zero_apply]
  rw [e, sum_eq_lem_266 d fun _ => aux_sym_9692, unit, Finset.sum_const_zero]

theorem aux_eq_zero_lem_858 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ aux_sym_5968) (by
    simpa [aux_sym_3844.aux_eq_lem_930, A.mass] using d.step ⊤ A.aux_mem_lem_1565)
  have e : (⊤ : A.M.Sub ι) = aux_sym_10033.aux_sym_3244 fun _ => ⊤ := aux_eq_lem_16641 fun x => by
    simp only [aux_sym_10033.aux_iff_lem_857, aux_lem_554, implies_true]
  rw [e, sum_eq_lem_266 d fun _ => aux_sym_5968, unit, Finset.sum_const_zero]

end AuxNs5324
end aux_sym_4249
