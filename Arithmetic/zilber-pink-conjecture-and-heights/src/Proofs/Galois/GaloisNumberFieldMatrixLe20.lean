module
public import Proofs.Galois.GaloisNumberFieldMatrix38
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Galois.GaloisNumberFieldPlace10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.aux_sym_9833.Field.matrix_le_lem_33 {R : Type} [CommRing R] {M : AuxStruct26 R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [AuxStruct26.Sub.aux_iff_lem_16, AuxStruct26.Sub.eq_of_matrix_lem_4]
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact A.1.smul_mem c hx

theorem eq_of_matrix_ring_hom_lem_10 (ι : 𝓞 L →+* aux_sym_7243 P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixDef_116 h.ω ι κ = matrixDef_116 h.ω ι κ' * (aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : aux_sym_7243 P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixDef_116, aux_decl_305, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem matrix_of_ring_hom_lem_3 (ι : 𝓞 L →+* aux_sym_7243 P) (a : 𝓞 L) :
    matrixDef_116 h.ω ι κ * (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P)) =
      ι a • matrixDef_116 h.ω ι κ := by
  rw [← eq_of_matrix_ring_hom_lem_10]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (aux_sym_7243 P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem matrix_le_lem_20 (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.aux_sym_8319 P (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : aux_sym_9362 ℚ (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = aux_decl_305 h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (eq_of_matrix_lem_641 h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact matrix_le_lem_33 _ _

theorem matrix_le_lem_6 {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)))).map
        ((aux_decl_305 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P))) ≤
      X.map ((aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P))) := by
  have hc : (aux_decl_305 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P)) *
      (aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)) =
      (aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)) *
        (aux_decl_305 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← aux_lem_30819, ← aux_lem_30819, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [AuxStruct26.Sub.aux_eq_lem_195, hc, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (hX a)

open Classical in
theorem matrix_eq_of_ring_hom_finset_lem (hP : aux_sym_8606 L P) (s : Finset (𝓞 L →+* aux_sym_7243 P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (aux_sym_7243 P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (aux_sym_7243 P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (lin_indep_ring_hom_lem_2 (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      finrank_ring_hom_eq_lem_6 (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let aux_sym_1603 : Matrix s s (aux_sym_7243 P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit aux_sym_1603 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (aux_sym_7243 P) (aux_sym_7243 P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have aux_sym_6395 : IsUnit aux_sym_1603.det := (Matrix.isUnit_iff_isUnit_det aux_sym_1603).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = aux_sym_1603.submatrix id eqv := by
    ext ι j
    simp [aux_sym_1603]
  refine ⟨aux_sym_1603⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ aux_sym_6395,
      Matrix.submatrix_one_equiv]

theorem sum_eq_of_matrix_ring_hom_lem (hP : aux_sym_8606 L P) (s : Finset (𝓞 L →+* aux_sym_7243 P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((aux_decl_305 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P))) ≤ Y) :
    ∑ ι ∈ s, aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) (Y.map (matrixDef_116 h.ω ι κ')) = aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.matrix_eq_of_ring_hom_finset_lem hP s hs
  let h_step_31345 : Matrix (κ' × s) (κ' × h.D) (aux_sym_7243 P) :=
    (1 : Matrix κ' κ' (aux_sym_7243 P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let aux_sym_7144 : Matrix (κ' × h.D) (κ' × s) (aux_sym_7243 P) := (1 : Matrix κ' κ' (aux_sym_7243 P)) ⊗ₖ W
  have h_step_19249 : aux_sym_7144 * h_step_31345 = 1 := by
    simp only [aux_sym_7144, h_step_31345]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have aux_sym_10077 : ∀ (p : κ' × s) q, h_step_31345 p q = matrixDef_116 h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [h_step_31345, matrixDef_116, hk]
  have hlg : aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) (Y.map h_step_31345) = aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) Y := by
    refine le_antisymm (aux_sym_3844.le_of_matrix_lem_64 _ _) ?_
    calc aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) Y = aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) ((Y.map h_step_31345).map aux_sym_7144) := by
          rw [AuxStruct26.Sub.aux_eq_lem_195, h_step_19249, AuxStruct26.Sub.aux_lem_78]
      _ ≤ _ := aux_sym_3844.le_of_matrix_lem_64 _ _
  have h_step_11812 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map h_step_31345 = AuxStruct26.Sub.aux_decl_151 fun ι : s => Y.map (matrixDef_116 h.ω ι.1 κ') := by
    apply AuxStruct26.Sub.ext
    intro y
    rw [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_46]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [AuxStruct26.Sub.aux_sym_206]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [aux_sym_9294, aux_sym_10077]
    · intro hy
      choose xs hxs hxy using fun ι : s => AuxStruct26.Sub.aux_sym_206.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (aux_sym_7243 P) := fun j =>
        (aux_decl_305 h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (aux_sym_7243 P))
      refine ⟨∑ ι : s, ∑ j, W j ι • aux_sym_47 _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact AuxStruct26.Sub.aux_iff_lem_16.mp (hY (h.ω j)) (AuxStruct26.Sub.aux_sym_206.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have h_step_49886 : ∀ j (p : κ' × s) q, (h_step_31345 * R j) p q = p.2.1 (h.ω j) * matrixDef_116 h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.matrix_of_ring_hom_lem_3 (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [aux_sym_10077, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, aux_sym_47 _ h_step_31345 (aux_sym_47 _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • aux_sym_47 _ (matrixDef_116 h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [aux_sym_2966, aux_sym_9294, aux_sym_9294, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [h_step_49886, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, h_step_11812, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, aux_sym_3844.sum_eq_lem_443]
  exact (Finset.sum_coe_sort s fun ι => aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) (Y.map (matrixDef_116 h.ω ι κ'))).symm

theorem sum_mem_of_matrix_ring_hom_lem (hP : aux_sym_8606 L P) (s : Finset (𝓞 L →+* aux_sym_7243 P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) ((h.ringHomDef_154 ι S).map (t.map ι)) =
      aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)))) := by
  have hY := h.matrix_le_lem_6 (P := P) (h.matrix_le_lem_20 (P := P) S) t
  rw [← h.sum_eq_of_matrix_ring_hom_lem hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold ringHomDef_154
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_ring_hom_lem_10]

theorem of_matrix_ring_hom_lem_5 (ι ι' : 𝓞 L →+* aux_sym_7243 P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) ((h.ringHomDef_154 ι' S).map (t.map ι')) =
      aux_sym_3844.aux_sym_6360 (M := (h.A.res P).M) ((h.ringHomDef_154 ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (aux_sym_7243 P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : aux_sym_7243 P, x ^ (P : ℕ) = frobenius (aux_sym_7243 P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (aux_sym_7243 P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : matrixDef_116 h.ω ι' κ = (matrixDef_116 h.ω ι κ).map (frobenius (aux_sym_7243 P) (P : ℕ)) := by
    ext k p
    simp only [matrixDef_116, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * matrixDef_116 h.ω ι' κ = (t.map ι * matrixDef_116 h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold ringHomDef_154
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, key]
  exact h.frob P _ _

end Ext

end aux_sym_9833.Field
