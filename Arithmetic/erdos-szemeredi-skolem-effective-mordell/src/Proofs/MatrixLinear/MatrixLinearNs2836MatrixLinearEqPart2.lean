module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe
public import Proofs.PolynomialRings.MatrixLinearNs742ConvexMeasureStruct
public import Proofs.MatrixLinear.MatrixLinearNs742MatrixLinearExists
public import Proofs.MatrixLinear.MatrixLinearNs742MatrixDetNe
public import Proofs.MatrixLinear.MatrixLinearNs482Matrix10
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs742

theorem matrix_linear_eq_lem_6668 : FinrankSubmoduleSumStruct6 := by
  intro F V _ _ _ _ U m hm h0 supp_deg_mem_lem w hw
  classical
  obtain ⟨b, h_subset_hyp_30, h_mem_hyp_2074, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, h_mem_hyp_2074]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact supp_deg_mem_lem _ _ (h_subset_hyp_30 x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem matrix_det_eq_of_sum_lem_30 {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem polynomial_rings_prop_lem_312 {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : ConvexMeasureStruct g τ → κ) (e e' : E) :
    Bounded2 (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (wittSubspaceDef_20 t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, Bounded2 2 (mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : Bounded2 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (combinatorics_graph_eq_lem_6106 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, Bounded2 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (combinatorics_graph_eq_lem_6106 σ σ 1 2 (X v) 0).1 (by norm_num) ((combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 v)
    have h_step_hyp_30444 : ∀ v v', Bounded2 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 v)
        ((combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 v')
    unfold mvpolyPolyIdealDef
    split_ifs
    all_goals first | exact h1 | exact (combinatorics_graph_eq_lem_6106 σ σ 2 0 0 0).2.1 | exact hX _ | exact h_step_hyp_30444 _ _
  unfold wittSubspaceDef_20
  have hq : ∀ j b q, Bounded2 (Fintype.card τ * 2 + 1)
      ((∏ t, mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((combinatorics_graph_eq_lem_6106 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (combinatorics_graph_eq_lem_6106 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, Bounded2 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, mvpolyPolyIdealDef t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((combinatorics_graph_eq_lem_6106 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have h_card_le_hyp_208 : (mvpolyPolyDef_52 t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have finrank_le_lem_260 : ∀ j, Bounded2 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ mvpolyPolyDef_52 t₀ t₁, ∑ q : τ → E × E, (∏ t, mvpolyPolyIdealDef t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((combinatorics_graph_eq_lem_6106 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (mvpolyPolyDef_52 t₀ t₁) _ fun b _ => hsq j b).1
    exact (combinatorics_graph_eq_lem_6106 σ σ _ _ _ 0).1 (by omega) this
  have := ((combinatorics_graph_eq_lem_6106 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => finrank_le_lem_260 j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (combinatorics_graph_eq_lem_6106 σ σ _ _ _ 0).1 (by omega) this

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : MatrixLinearNs2320) (hsym : ∀ t, (B t).IsSymm)
    (h_step_hyp_4310 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (abelianHeightsDef_556 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (h_det_ne_zero_hyp_20 : A₀.det ≠ 0) (h_lt_hyp_224 : k ≤ g)
    (hk : 0 < k) :
    ∃ p : ConvexMeasureStruct g τ × Fin g → F, eval p (Matrix.of fun i i' => sum_eq_lem_32 H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set matrixDetMatrixDef_18 : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with h_step_hyp_18248
  have h_step_hyp_720 : ∀ t, (matrixDetMatrixDef_18 t).IsSymm := fun t => by
    show (matrixDetMatrixDef_18 t)ᵀ = matrixDetMatrixDef_18 t
    exact Matrix.ext fun i i' => by simp [h_step_hyp_18248, h_step_hyp_4310 t (H (I₀ i'))]
  have det_exists_lem_30 : ∀ x : Fin k → F, (∀ t, matrixDetMatrixDef_18 t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [h_step_hyp_18248, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => matrix_linear_eq_zero_of_submodule_lem_30 H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, abelianHeightsDef_556, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero h_det_ne_zero_hyp_20
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [h_step_hyp_4310, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have h_step_hyp_54386 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have h_step_hyp_57016 : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ h_step_hyp_57016 t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set h_matrix_eq_hyp_18 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with h_step_hyp_15150
  set h_step_hyp_2186 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with h_eq_hyp_5980
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      ConvexMeasureStruct g τ × Fin g → F := fun MatrixLinearNs2294 artinGaloisDef_1172 v =>
    (if v.1.2.2.2 then (if v.1.2.1 then artinGaloisDef_1172 v.1.1 v.1.2.2.1 else MatrixLinearNs2294 v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then artinGaloisDef_1172 v.1.1 v.1.2.2.1 else MatrixLinearNs2294 v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ MatrixLinearNs2294 artinGaloisDef_1172 j i i', eval (pt MatrixLinearNs2294 artinGaloisDef_1172) (Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      h_matrix_eq_hyp_18 (MatrixLinearNs2294 j) i i' := by
    intro MatrixLinearNs2294 artinGaloisDef_1172 j i i'
    rw [RingHom.map_det]; simp only [h_step_hyp_15150, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [polynomial_rings_eq_lem_2620, pt]
  have hβ : ∀ MatrixLinearNs2294 artinGaloisDef_1172 j i i', eval (pt MatrixLinearNs2294 artinGaloisDef_1172) (Matrix.of fun s t => coreArithmeticDef_2130 H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      h_step_hyp_2186 (artinGaloisDef_1172 j) i i' := by
    intro MatrixLinearNs2294 artinGaloisDef_1172 j i i'
    rw [RingHom.map_det]; simp only [h_eq_hyp_5980, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [polynomial_rings_eq_lem_2620, pt]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ MatrixLinearNs2294 artinGaloisDef_1172, (eval (pt MatrixLinearNs2294 artinGaloisDef_1172)).mapMatrix (Matrix.of fun i i' => sum_eq_lem_32 H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (h_matrix_eq_hyp_18 (MatrixLinearNs2294 j) + if t₁ = t₀ then 0 else h_step_hyp_2186 (artinGaloisDef_1172 j)) := fun MatrixLinearNs2294 artinGaloisDef_1172 => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold sum_eq_lem_32; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show mvpolyPolyDef_52 t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show mvpolyPolyDef_52 t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨h_step_hyp_3002, hmem, diff_det_eq_of_matrix_lem_6⟩ := hInv F τ k matrixDetMatrixDef_18 h_step_hyp_720 det_exists_lem_30
  by_cases coeff_ne_zero_of_val_lem : t₁ = t₀
  · have core_arithmetic_eq_lem_7230 : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) coeff_ne_zero_of_val_lem
    letI : Unique τ := ⟨⟨t₀⟩, core_arithmetic_eq_lem_7230⟩
    have h_step_hyp_46834 : ∀ X, h_matrix_eq_hyp_18 X = matrixDetMatrixDef_18 t₀ := fun X => Matrix.ext fun i i' => by
      simp [h_step_hyp_15150, h_step_hyp_18248, Matrix.det_unique, core_arithmetic_eq_lem_7230 default]
    have h_submodule_mem_hyp_14 : h_step_hyp_3002 ∈ Submodule.span F {matrixDetMatrixDef_18 t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [core_arithmetic_eq_lem_7230 t]; exact Submodule.subset_span rfl
      · rw [core_arithmetic_eq_lem_7230 t, core_arithmetic_eq_lem_7230 t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h_submodule_mem_hyp_14
    have hb : (matrixDetMatrixDef_18 t₀).det ≠ 0 := by intro h0; apply diff_det_eq_of_matrix_lem_6; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := mvpoly_poly_coeff_eq_lem_106 (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [coeff_ne_zero_of_val_lem, if_true, add_zero, h_step_hyp_46834, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have h_step_hyp_20712 : h_matrix_eq_hyp_18 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_step_hyp_15150, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [coeff_ne_zero_of_val_lem]
    have h_step_hyp_26708 : h_step_hyp_2186 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_eq_hyp_5980, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = h_matrix_eq_hyp_18 X + h_step_hyp_2186 Y} with hU
    have hle : Submodule.span F (Set.range matrixDetMatrixDef_18 ∪ {N | ∃ t t' C, N = matrixDetMatrixDef_18 t * C * matrixDetMatrixDef_18 t' - matrixDetMatrixDef_18 t' * C * matrixDetMatrixDef_18 t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (matrix_eq_lem_2448 F τ g k B (fun i => H (I₀ i)) t₀ h_step_hyp_54386 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [h_step_hyp_26708, add_zero]⟩
      · refine Submodule.span_mono ?_
          (submodule_matrix_mem_lem_32 F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm coeff_ne_zero_of_val_lem) hsym h_step_hyp_54386 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [h_step_hyp_20712, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul h_lt_hyp_224 h_lt_hyp_224
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [h_step_hyp_15150, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_sum_eq_of_matrix_lem_60 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [coeff_ne_zero_of_val_lem, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [h_eq_hyp_5980, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_sum_eq_of_matrix_lem_60 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [coeff_ne_zero_of_val_lem, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have h_mem_hyp_1644 : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [h_step_hyp_20712, h_step_hyp_26708, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := matrix_linear_eq_lem_6668 F _ U (g ^ 2) hdim h_mem_hyp_1644 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_3002 (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = h_matrix_eq_hyp_18 X + h_step_hyp_2186 Y := fun j => hu j
    choose MatrixLinearNs2294 artinGaloisDef_1172 h_step_hyp_23718 using hu'
    refine ⟨pt MatrixLinearNs2294 artinGaloisDef_1172, ?_⟩
    have hm := mvpoly_poly_coeff_eq_lem_106 MatrixLinearNs2294 artinGaloisDef_1172
    rw [RingHom.map_det]
    erw [hm]
    simp only [coeff_ne_zero_of_val_lem, if_false]
    have hs : ∑ j, (h_matrix_eq_hyp_18 (MatrixLinearNs2294 j) + h_step_hyp_2186 (artinGaloisDef_1172 j)) = h_step_hyp_3002 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (h_step_hyp_23718 j).symm
    rw [hs]; exact diff_det_eq_of_matrix_lem_6

end MatrixLinearNs742

open MatrixLinearNs742 in
public theorem matrix_linear_eq_lem_4456 : MatrixLinearNs742 := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have h_step_hyp_4310 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [IsSubmoduleMatrixDetExistsPred2, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have core_arithmetic_eq_lem_15176 : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => matrix_linear_eq_zero_of_submodule_lem_30 H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have artin_galois_le_lem_3434 : ∀ a, B t₀ a = 0 := fun a => matrix_linear_eq_zero_of_submodule_lem_30 H hH _ fun e' => by
        have := congrFun (core_arithmetic_eq_lem_15176 e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (artin_galois_le_lem_3434 a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := matrix_linear_exists_lem_914 E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have h_det_ne_zero_hyp_20 : A₀.det ≠ 0 := hA
  have h_lt_hyp_224 : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr h_det_ne_zero_hyp_20))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have abelianHeightsDef_556 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := matrix_linear_eq_zero_of_submodule_lem_30 H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [h_step_hyp_4310 t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [h_step_hyp_4310 t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have h_eq_hyp_5580 : Fintype.card (ConvexMeasureStruct g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le h_eq_hyp_5580
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (ConvexMeasureStruct g τ × Fin g) F) :=
    Matrix.of fun i i' => sum_eq_lem_32 H B t₀ t₁ (I₀ i) (I₀ i') with h_step_hyp_8892
  set h_eq_hyp_2736 := C ((A₀.det)⁻¹ ^ 2) * M₀.det with h_step_hyp_21684
  have artin_galois_exists_of_submodule_matrix_lem : ∀ I, IsSubmoduleMatrixDetExistsPred2 N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold IsSubmoduleMatrixDetExistsPred2; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have h_step_hyp_13536 : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (ConvexMeasureStruct g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (IsSubmoduleMatrixDetExistsPred2 N col I * IsSubmoduleMatrixDetExistsPred2 N col I') * h_eq_hyp_2736 =
      (Matrix.of fun a b => sum_eq_lem_32 H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [matrix_det_eq_of_sum_lem_30 (sum_eq_lem_32 H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => sum_eq_lem_862 H B t₀ t₁ I₀ c hleft abelianHeightsDef_556 e e')
      (fun e e' => sum_eq_lem_2128 H B t₀ t₁ I₀ c hright abelianHeightsDef_556 e e') I I']
    beta_reduce
    rw [h_step_hyp_13536, h_step_hyp_13536, h_step_hyp_21684, artin_galois_exists_of_submodule_matrix_lem, artin_galois_exists_of_submodule_matrix_lem]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ h_det_ne_zero_hyp_20, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, h_step_hyp_8892]; ring
  refine ⟨hk, rename (Prod.map ε id) h_eq_hyp_2736, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have h_step_hyp_42100 : h_eq_hyp_2736 = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 H B t₀ t₁ ht₁ hInv hsym h_step_hyp_4310 hli hH col I₀ c abelianHeightsDef_556 A₀ (fun i j => rfl) h_det_ne_zero_hyp_20 h_lt_hyp_224 hk
    apply hp
    have := congrArg (eval p) h_step_hyp_42100
    rw [h_step_hyp_21684, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero h_det_ne_zero_hyp_20))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      det_sum_prop_of_mvpoly_poly_lem_2 _ _ fun i i' => card_eq_lem_306 H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (ConvexMeasureStruct g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => wittSubspaceDef_20 t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := MatrixLinearNs366.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => wittSubspaceDef_20 t₀ t₁ ε (I a) (I' b))) fun a b => polynomial_rings_prop_lem_1560 t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have diff_det_eq_of_matrix_lem_6 := (combinatorics_graph_eq_lem_6106 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => wittSubspaceDef_20 t₀ t₁ ε (I a) (I' b)) fun a b => polynomial_rings_prop_lem_312 t₀ t₁ ε (I a) (I' b)
      have matrix_linear_eq_lem_10524 := (combinatorics_graph_eq_lem_6106 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ diff_det_eq_of_matrix_lem_6 m
      refine (combinatorics_graph_eq_lem_6106 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ matrix_linear_eq_lem_10524
      rw [Fintype.card_fin]
      have h_eq_hyp_7670 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have h_step_hyp_336 := h_eq_hyp_7670.tensor_liouville_le_lem_8 hE hE
      have hgg := h_eq_hyp_7670.tensor_liouville_le_lem_8 hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have deriv_coeff_nat_deg_le_lem_6 := h_eq_hyp_7670.artin_galois_le_of_nat_deg_lem h_step_hyp_336 hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => h_eq_hyp_7670.up hx (by norm_num)
      have hX1 := h_eq_hyp_7670.core_arithmetic_le_lem_134 s
      have h_eq_hyp_5878 := h3 _ deriv_coeff_nat_deg_le_lem_6
      have hn3 := h3 _ (h_eq_hyp_7670.up hn1 (by norm_num))
      have hg3 := h3 _ (h_eq_hyp_7670.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have prop_fld_1940 : k ≤ G^[3] s := h_lt_hyp_224.trans ((show g ≤ s by omega).trans (h_eq_hyp_7670.core_arithmetic_le_lem_262 3 s))
      have core_arithmetic_eq_lem_23628 : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have h_step_hyp_30444 := h_eq_hyp_7670.tensor_liouville_le_lem_8 (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have h_le_hyp_12644 := h_eq_hyp_7670.tensor_liouville_le_lem_8 (h_eq_hyp_7670.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) h_step_hyp_30444
      exact hG.le ((Nat.mul_le_mul prop_fld_1940 hsum).trans h_le_hyp_12644) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          mvpolyPolyDef_1212 (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (IsSubmoduleMatrixDetExistsPred2 N col I * IsSubmoduleMatrixDetExistsPred2 N col I') * aeval (mvpolyPolyDef_1212 H ε) h_eq_hyp_2736 =
          aeval (mvpolyPolyDef_1212 H ε) (C (IsSubmoduleMatrixDetExistsPred2 N col I * IsSubmoduleMatrixDetExistsPred2 N col I') * h_eq_hyp_2736) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (mvpolyPolyDef_1212 H ε)).mapMatrix (Matrix.of fun a b => sum_eq_lem_32 H B t₀ t₁ (I a) (I' b)) =
          (derivDef_96 H B).mapMatrix (Matrix.of fun a b => wittSubspaceDef_20 t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, polynomial_rings_prop_of_mvpoly_poly_lem_116]
      rw [h3, ← RingHom.map_det]
      simp only [derivDef_96, RingHom.comp_apply, coeff_map]
      rfl

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
