module
public import Proofs.Measure.MeasurePolyZmodDefs2
public import Proofs.Matrix.MatrixFinrankSubmoduleEq5
public import Proofs.Measure.MeasureEnnrealNnreal2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_10033 AuxStruct26 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_9936 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    aux_sym_6360 (S ⊓ T) = aux_sym_6360 S * aux_sym_6360 T := by
  have e : S.aux_decl_828 T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine AuxStruct26.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨AuxStruct26.Sub.aux_sym_46.1 h1 (), ?_⟩, funext fun _ => by simp [aux_sym_9294]⟩
      simpa [aux_sym_47, Fintype.sum_prod_type] using AuxStruct26.Sub.aux_sym_46.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨AuxStruct26.Sub.aux_sym_46.2 fun _ => by simpa [aux_sym_9294] using h1,
        AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_46.2 fun _ => by simpa [aux_sym_47, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, eq_of_matrix_lem_379]
  intro x hx
  funext u
  simpa [aux_sym_9294] using congrFun hx ((), ())

theorem aux_lem_7496 (U : M.Sub Unit) : AuxNs2652 (aux_sym_6440.aux_sym_294 U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [aux_sym_6440.aux_sym_4019], by norm_num [aux_sym_6440.aux_sym_4019]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [aux_sym_6440.aux_sym_4019, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem aux_ne_zero_lem_609 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    aux_sym_47 M.W (aux_sym_8762 (aux_sym_283 v) 2) (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [aux_sym_9294, aux_sym_8762, matrixDef_277, polyMatrixDef_9, aux_sym_439, aux_sym_283, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem aux_le_lem_7502 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (aux_sym_8762 (aux_sym_283 v) 2) ≤ U) :
    X ≤ (aux_sym_3244 fun j : Fin 2 => (aux_sym_6440.aux_sym_294 U).step ((1 : ℕ) - j)).map (matrixDef_277 (aux_sym_439 v) 2) := by
  obtain ⟨c, hc, aux_sym_398⟩ := aux_ne_zero_lem_609 (M := M) v
  have hs : matrixDef_277 (aux_sym_439 v) 2 * (matrixDef_277 (aux_sym_439 v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, matrixDef_277, polyMatrixDef_9, aux_sym_439,
        Polynomial.coeff_one]
  calc X = (X.map (matrixDef_277 (aux_sym_439 v) 2)⁻¹).map (matrixDef_277 (aux_sym_439 v) 2) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, hs, AuxStruct26.Sub.aux_lem_78]
    _ ≤ _ := AuxStruct26.Sub.aux_lem_91 _ (le_iInf fun j => ?_)
  refine AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2)⁻¹ x 0 = c⁻¹ • aux_sym_47 M.W (aux_sym_8762 (aux_sym_283 v) 2) x () := by
      have e := congrFun (aux_sym_398 (aux_sym_47 M.W (matrixDef_277 (aux_sym_439 v) 2)⁻¹ x)) ()
      rw [aux_sym_2966 (matrixDef_277 (aux_sym_439 v) 2), hs, aux_sym_324] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [aux_sym_6440.aux_sym_4019]
    · funext u
      simpa [aux_sym_47, Fin.sum_univ_two] using key
  · simp [aux_sym_6440.aux_sym_4019]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem card_le_of_finset_lem_30 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (aux_sym_8762 (aux_sym_283 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (aux_sym_8762 (aux_sym_283 s) 2) ≤ (aux_sym_10283 p N (fun v => aux_sym_6440.aux_sym_294 (Λ v)) s).step (N.card - 1) := by
  let D : AuxStruct29 M N.card :=
    { g := fun i => aux_sym_439 (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [aux_sym_439,
          Matrix.det_fin_two_of]
      aux_sym_6434 := aux_ne_lem_99 N
      z := fun i => aux_sym_6440.aux_sym_294 (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => aux_lem_7496 _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun aux_sym_6589 => ⟨N.equivFin ⟨v, aux_sym_6589⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.aux_sym_378 i (aux_sym_283 (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [AuxStruct29.aux_sym_378, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [aux_sym_439, aux_sym_283]
  have hidx : D.aux_sym_204 (N.card - 1) = 2 := by
    simp [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, D]
  have hs : aux_sym_283 s ≠ 0 := by induction s using OnePoint.rec <;> simp [aux_sym_283, Prod.ext_iff]
  rw [aux_eq_lem_16461 p N _ s D _ hN hg (fun _ => rfl), AuxStruct29.aux_eq_lem_9634, hidx, AuxStruct29.aux_eq_lem_8791 D 2 hs]
  exact AuxStruct26.Sub.aux_lem_91 _ (le_trans (le_iInf fun i => aux_le_lem_7502 (h _ (N.equivFin.symm i).2)) (D.aux_le_lem_2179 le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def auxDef_10394 (M : aux_sym_3844.{0} K) : (aux_sym_3472 M).Sub (Fin 2) :=
  (flat (M := M.toAuxStruct26)).symm (Sub.aux_sym_139 (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def aux_sym_215 (M : aux_sym_3844.{0} K) (s : OnePoint K) : (aux_sym_3472 M).Sub Unit := (auxDef_10394 M).map (aux_sym_8762 (aux_sym_283 s) 2)

def aux_sym_317 (s : OnePoint K) : Fin 2 → K := ![(aux_sym_283 s).2, (aux_sym_283 s).1]

private theorem aux_lem_20719 (s : OnePoint K) : flat (aux_sym_215 M s : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).aux_sym_139 fun q : Unit × Fin 2 => aux_sym_317 s q.2 := by
  refine (AuxStruct26.aux_lem_31348 (M := M.toAuxStruct26) (aux_sym_8762 (aux_sym_283 s) 2) (auxDef_10394 M)).trans ?_
  rw [auxDef_10394, flat.apply_symm_apply, AuxStruct26.Sub.matrix_eq_lem_286]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, matrixDef_320, aux_sym_8762, aux_sym_317, Fintype.sum_prod_type]

theorem aux_iff_lem_1785 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (aux_sym_215 M s).1 ↔ ∃ w : M.W, x = fun _ k => aux_sym_317 s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (aux_sym_215 M s : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub Unit)).1 ↔ _
  rw [aux_lem_20719, AuxStruct26.Sub.aux_iff_lem_2056]
  simp [funext_iff]

theorem aux_ne_zero_lem_199 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_317 s 0 * aux_sym_317 s' 1 - aux_sym_317 s 1 * aux_sym_317 s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [aux_sym_317, aux_sym_283,
      sub_eq_zero, eq_comm]

theorem aux_eq_lem_1987 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_215 M s ⊓ aux_sym_215 M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := aux_iff_lem_1785.1 hx.1
  obtain ⟨w', hw'⟩ := aux_iff_lem_1785.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (aux_sym_317 s 0 * aux_sym_317 s' 1 - aux_sym_317 s 1 * aux_sym_317 s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (aux_sym_317 s 0), smul_comm (aux_sym_317 s 1), e0, e1,
      smul_comm (aux_sym_317 s' 1), sub_self]
  rw [smul_eq_zero_iff_right (aux_ne_zero_lem_199 h)] at hw
  exact AuxStruct26.Sub.aux_sym_334.2 (by simp [hw]; rfl)

theorem aux_eq_lem_5102 (hM : M.aux_sym_127 = 1) (s : OnePoint K) : aux_sym_6360 (aux_sym_215 M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, aux_sym_317 s k = 1 := by
    induction s using OnePoint.rec <;> simp [aux_sym_317, aux_sym_283, Fin.exists_fin_two]
  rw [show aux_sym_6360 (M := aux_sym_3472 M) (aux_sym_215 M s) = aux_sym_6360 (M := M) (flat (aux_sym_215 M s : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub Unit)) / 2
    from aux_eq_lem_15208 _, aux_lem_20719, AuxStruct26.Sub.aux_sym_139, eq_of_matrix_lem_379, aux_sym_3844.aux_eq_lem_930, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [aux_sym_9294, hk] using congrFun hx ((), k)

theorem aux_eq_lem_10617 (hM : M.aux_sym_127 = 1) : (aux_sym_3472 M).aux_sym_127 = 1 := by
  rw [aux_sym_3844.aux_sym_127, show aux_sym_6360 (M := aux_sym_3472 M) (⊤ : (aux_sym_3472 M).Sub Unit) =
    aux_sym_6360 (M := M) (flat (⊤ : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub Unit)) / 2 from aux_eq_lem_15208 _, OrderIso.map_top, aux_sym_3844.aux_eq_lem_930, hM]
  norm_num

theorem aux_lem_6437 (f : Module.End K M.W) (s : OnePoint K) : (aux_sym_215 M s).AuxNs99 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := aux_iff_lem_1785.1 hx
  exact aux_iff_lem_1785.2 ⟨f w, funext fun _ => funext fun k => map_smul f (aux_sym_317 s k) w⟩
end aux_sym_4249.aux_sym_1256.AuxNs5076
