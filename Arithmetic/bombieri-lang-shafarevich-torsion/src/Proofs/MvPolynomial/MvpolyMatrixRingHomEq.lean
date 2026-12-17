module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem aeval_of_mvpoly_lem_11 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem of_mvpoly_lem_408 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) : aux_sym_388 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem eq_of_option_lem_68 (o : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) :
    localizationRingHomDef_4 g (algHomComplexOptionDef g M o) = aux_sym_10183 g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem of_matrix_complex_lem_16 {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : AuxNs4882 s M k u)
    (f : Frame g M) {F : aux_sym_765 g} (hF : ∀ x : aux_sym_1936 g, F.1 x = x.1 none ^ k * u (matrixDef_67 x.1)) :
    aux_sym_9536 s (fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) (algHomComplexDef_19 g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have aux_sym_6589 : (fun o : Option (Option (auxDef_8359 g)) =>
      o.elim (algHomComplexDef_19 g F) fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) =
      fun o => algHomComplexDef_19 g (o.elim F fun i => aux_sym_3115 M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [aux_sym_6589, ← aeval_of_mvpoly_lem_11 (algHomComplexDef_19 g)]
  convert map_zero (algHomComplexDef_19 g)
  refine Subtype.ext (funext fun x => ?_)
  change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x (aeval _ P) = 0
  rw [aeval_of_mvpoly_lem_11]
  convert hP (x.1 none, matrixDef_67 x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact aux_eq_lem_710 M (f i) x

theorem aux_lem_23108 (hR : matrixComplexDef_8 g M s) (f : Frame g M)
    (o : aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) :
    aux_sym_9536 s (fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) (aux_sym_10183 g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact of_matrix_complex_lem_16 (h1 a) f fun x => (aux_eq_lem_710 M a x).trans (by rw [pow_one])
  · exact of_matrix_complex_lem_16 (h2 f') f (aux_eq_lem_10688 M f')
  · exact of_matrix_complex_lem_16 (h3 E) f (aux_eq_lem_9482 M E)

private def auxDef_12624 (g : ℕ) :
    Option (auxDef_8359 g) ⊕ Fin (g + 2) → Option (Option (auxDef_8359 g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (auxDef_8359 g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem aux_injective_lem_354 : Function.Injective (auxDef_12624 g) := by
  rintro (i | j) (i' | j') h
  · simpa [auxDef_12624] using h
  · induction j' using Fin.lastCases <;> simp [auxDef_12624] at h
  · induction j using Fin.lastCases <;> simp [auxDef_12624] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [auxDef_12624]

theorem aux_lem_7101 (hR : matrixComplexDef_8 g M s) (f : Frame g M) (c : Fin (g + 1) → aux_sym_10374 g M)
    (a : aux_sym_10374 g M) :
    aux_sym_9536 s (Sum.elim (fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) fun j => algHomDef_256 M (c j))
      (algHomDef_256 M a) := by
  set c' : Fin (g + 2) → aux_sym_10374 g M := Fin.snoc (α := fun _ => aux_sym_10374 g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (auxDef_12624 g) P, fun h => hP0 (rename_injective _ aux_injective_lem_354 (by rw [h, map_zero])),
    of_mvpoly_lem_408 aux_injective_lem_354 hPb, ?_⟩
  let W : Option (auxDef_8359 g) ⊕ Fin (g + 2) → auxDef_10433 g :=
    Sum.elim (fun i => algHomComplexDef_21 g (aux_sym_3115 M (f i))) fun j => auxDef_6720 M (c' j)
  have aux_sym_6589 : (fun o : Option (Option (auxDef_8359 g) ⊕ Fin (g + 1)) => o.elim (algHomDef_256 M a)
      (Sum.elim (fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) fun j => algHomDef_256 M (c j))) ∘
      auxDef_12624 g = fun i => algebraMap (auxDef_10433 g) (auxDef_9557 g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [auxDef_12624, W, hc', algHomDef_256]
      | cast j => simp [auxDef_12624, W, hc', algHomDef_256]
  rw [aeval_rename, aux_sym_6589, ← aeval_of_mvpoly_lem_11 (algebraMap (auxDef_10433 g) (auxDef_9557 g))]
  convert map_zero (algebraMap (auxDef_10433 g) (auxDef_9557 g))
  refine Subtype.ext (funext fun x => ?_)
  change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x (aeval W P) = 0
  rw [aeval_of_mvpoly_lem_11]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), matrixDef_67 (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact aux_eq_lem_710 M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * matrixComplexMultisetDef_6 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, eq_of_matrix_complex_lem_196, one_smul]

end aux_sym_5167.aux_sym_6953.AuxNs5683
