module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.Derivation.DerivationMatrixDetEq5
public import Proofs.MvPolynomial.MvpolyAlgHomFinset10
public import Proofs.NumberField.NumberFieldMvpolyAlgHom14
public import Proofs.General.AuxLeLemmas77
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe53
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped Pointwise

namespace AuxNs4794

theorem of_mvpoly_aeval_lem_19 (S : AuxNs1802) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : AuxNs70 σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.AuxStruct13 K₀} {h_step_30717 : Fin (S.r + 1) → K₀} (h₀ : P₀.AuxNs346 h_step_30717) (h_step_36334 : ∀ i, aeval h_step_30717 (σ i) = 0)
    {p : S.G.AuxStruct13 S.E} (hp : P₀.AuxNs3351 S.E p) : p.aux_sym_7508 σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have aux_sym_5060 : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : AuxNs70 fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact h_step_36334 j) i
  have h2 := hp _ e aux_sym_5060 h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_6400 {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, h]

theorem aux_sym_10227 {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [aux_sym_6400 zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', aux_sym_6400 zp (hu j)]

theorem aux_lem_530 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := aux_sym_10227 zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem aux_lem_585 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := aux_sym_10227 zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem aux_lem_432 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := aux_sym_10227 zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem aux_sym_290 : zp.val 0 = 0 := by
  have := (aux_sym_10227 zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem aux_lem_319 : zp.val 1 = 1 := by
  have := (aux_sym_10227 zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem aux_sym_63 {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, aux_sym_290]
  · have h := (aux_lem_585 zp ha hi).2
    rw [mul_inv_cancel₀ h0, aux_lem_319] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem sum_lem_4 {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [aux_sym_290] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := aux_lem_530 zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem det_eq_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [aux_sym_6400 zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, aux_sym_6400 zp (hM i j)]
  rfl

end Val

theorem mvpoly_lem_255 {σ : Type} (i : σ) : aux_sym_388 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have aux_sym_8036 : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair aux_sym_8036]
  simp [coeff_sub, coeff_X', coeff_one, aux_sym_8036, Ne.symm aux_sym_8036]

theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 0 :=
  ⟨X none, X_ne_zero _, aux_lem_27466 (mvpoly_lem_226 none) hg, by simp⟩

theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, aux_lem_27466 (mvpoly_lem_255 none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem eq_of_finset_lem_215 {K F : Type} [Field K] [Field F] (zp : aux_sym_5167.V.AuxStruct13 K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    aux_sym_3112 Λ b ξ cf D ∈ zp.A ∧
      zp.val (aux_sym_3112 Λ b ξ cf D) = aux_sym_3112 Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← aux_sym_63 zp (hξ b) hb]
    exact aux_lem_585 zp (hξ l) hb
  have h_step_12338 : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, h_step_38058⟩ := hD _ (hq l).1
    split_ifs with h_step_19986
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h_step_2835 : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (aux_lem_585 zp (hξ b) (hl l h_step_19986)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(aux_lem_585 zp hDA h_step_2835).1, ?_⟩
      rw [(aux_lem_585 zp hDA h_step_2835).2, aux_sym_63 zp (hq l).1 h_step_2835, h_step_38058, (hq l).2]
    · exact ⟨hDA, by rw [h_step_38058, (hq l).2]⟩
  unfold aux_sym_3112
  have hs := sum_lem_4 zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (aux_lem_585 zp (hc l) (h_step_12338 l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(aux_lem_585 zp (hc l) (h_step_12338 l).1).2, (h_step_12338 l).2]

end AuxNs4794

open AuxNs4794 in
theorem aux_lem_18433 : AuxNs4794 := by
  intro hSI G G' G'' aux_sym_5952 hJ' hT h_step_18731 h_step_2868 S g p ι' _ σ c hσ h_step_40647 hcard h_step_24356 hdc z P hPz h_step_20619
  classical
  obtain ⟨o, h_step_6787, h_step_49849⟩ := hPz.aux_lem_175
  have h_step_31968 : z o ≠ 0 := fun h => h_step_49849 (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun h_step_48262 => c h_step_48262.1 h_step_48262.2.1 h_step_48262.2.2
  have h_step_9263 : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact h_step_24356 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let aux_sym_9789 : mvpolyDef_208 π → S.E := fun j => algebraMap S.k S.E (coeffDef_31 π j)
  let h_step_15380 : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have aux_sym_5406 : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, h_step_30717, D, D₀, zp, hgm, h_step_40784, hgen, hind, hsize, hD, hspec, h_step_7366,
      hadj, aux_sym_8993, h_step_53691, aux_sym_1439, h_step_33580, h_step_11302, h_step_19002⟩ :=
    h_step_18731 (Fintype.card (mvpolyDef_208 π) + g + (g + 2) ^ (g + 2)) (mvpolyDef_208 π) (Fin (S.r + 1)) S.E aux_sym_9789 h_step_15380
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_48755 : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨hlt, -, -, hmono, h_step_14142, h_step_42554, -⟩ := aux_lem_6251 G h_step_48755
  have h_step_13316 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have h_step_40153 : ∀ i, W i ∈ zp.A := fun i => (h_step_19002 _ (aux_lem_3156 (hsize i) h_step_13316)).1
  have h_step_7449 : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (aux_sym_9789 j)) h_step_30717 i := by
    rintro (j | l)
    exacts [aux_sym_1439 j, h_step_33580 l]
  have aux_sym_6647 : ∀ h, aux_sym_388 (G^[30] m) h → aeval (Sum.elim aux_sym_9789 h_step_15380) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun aux_sym_8036 => h_step_7366 h hb aux_sym_8036 h0
  have hxE : P.AuxNs346 h_step_15380 := by
    have h := hPz.smul (inv_ne_zero h_step_49849)
    convert h using 1
    funext l
    simp [h_step_15380, x, div_eq_inv_mul]
  have h_step_3716 : h_step_15380 o = 1 := by simp [h_step_15380, x, h_step_31968]
  have h_step_25623 : ∀ i, aeval h_step_15380 (σ i) = 0 := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hxE).1 h_step_20619
  have h_step_18102 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have h_step_47391 : S.r ≤ g := by omega
  have hbu : ∀ i, aux_sym_388 m (aux_sym_10631 π i) := fun i =>
    aux_lem_27466 (of_mvpoly_lem_227 π h_step_9263 i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have h_step_52872 : W (.inr o) = 1 := by
    have h := aux_sym_6647 (X (.inr o) - 1) (aux_lem_27466 (mvpoly_lem_255 _) (h_step_18102 (by omega))) (by simp [h_step_3716])
    simpa [sub_eq_zero] using h
  have h_step_27321 : ∀ i, aeval W (aux_sym_10631 π (.inl i)) = 0 := fun i => by
    refine aux_sym_6647 _ (aux_lem_27466 (hbu _) (h_step_18102 le_rfl)) ?_
    · rw [show Sum.elim aux_sym_9789 h_step_15380 = Sum.elim (fun j => algebraMap S.k S.E (coeffDef_31 π j)) h_step_15380 from rfl,
        aeval_eq_of_mvpoly_lem_84]
      exact h_step_25623 i
  have h_step_19157 : ∀ i, zp.val (aeval W (aux_sym_10631 π i)) = aeval h_step_30717 (π i) := fun i => by
    rw [(aux_sym_10227 zp _ h_step_40153).2, ← aeval_eq_of_mvpoly_lem_84 π i K₀ h_step_30717]
    congr 2
    funext j
    rcases j with j | l
    · rw [h_step_7449]; rfl
    · rw [h_step_7449]; rfl
  have h_step_42692 : h_step_30717 o = 1 := by rw [← h_step_33580 o, h_step_52872, aux_lem_319]
  have h_step_36334 : ∀ i, aeval h_step_30717 (σ i) = 0 := fun i => by
    have h := h_step_19157 (.inl i)
    rw [h_step_27321 i, aux_sym_290] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := h_step_40647
  have h_step_4308 := hμ K₀ o h_step_30717 h_step_6787 h_step_42692 h_step_36334
  obtain ⟨P₀, hP₀⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous h_step_4308.1.2.2 ⟨o, h_step_6787, by rw [h_step_42692]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      AuxNs2099 (fun D : Derivation S.E K₀ K₀ => S.derivationDef_128 D (P₀ : S.G.AuxStruct13 K₀)) D'
  · left
    obtain ⟨D', h_step_485, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, h_step_30717, h_step_4308.1, hP₀, hadj⟩ D' h_step_485 hD'
    refine ⟨S.aux_sym_9847 P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.aux_sym_2671 P₀ := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 hP₀ hxE h_step_42692 h_step_3716).2 h_step_53691
    have h : b +ᵥ P ∈ S.aux_sym_2671 P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact of_mvpoly_aeval_lem_19 S hσ hP₀ h_step_36334 h
  · right
    push_neg at hst
    have h_step_35907 : ∀ t t' : T, D₀ t (h_step_30717 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (h_step_11302 t (W (.inr t')) (h_step_40153 _)).2
      rw [h_step_33580, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact aux_lem_319 zp
      · exact aux_sym_290 zp
    have aux_sym_6395 : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (h_step_30717 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := aux_sym_8993.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval h_step_30717 (c i o l)
    have aux_sym_4336 : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.aux_sym_42 a o h_step_30717 D' = ∑ i, μ a i • ∑ l, V i l * D' (h_step_30717 l) :=
      fun D' a => (h_step_4308.2 D').1 a
    have h_step_48668 : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.derivationDef_128 D' (P₀ : S.G.AuxStruct13 K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (h_step_30717 l) :=
      fun D' a => (S.G.aux_lem_11449 S.homogeneous a (D'.restrictScalars S.k) hP₀ h_step_4308.1).trans (aux_sym_4336 D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (h_step_30717 l) = 0) → D' = 0 := by
      intro D' h0
      refine aux_sym_6395 D' fun t => ?_
      exact S.spanning K₀ o h_step_30717 h_step_4308.1 (D'.restrictScalars S.k) (fun a => (aux_sym_4336 D' a).trans (by simp [h0])) t
    have h_step_48534 : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (h_step_30717 l)) = ∑ l, V i l * s (h_step_30717 l)) → D' = 0 := by
      intro D' h
      by_contra aux_sym_8036
      refine hst D' aux_sym_8036 fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.derivationDef_128 u (P₀ : S.G.AuxStruct13 K₀) a) = S.derivationDef_128 s (P₀ : S.G.AuxStruct13 K₀) a
      rw [h_step_48668, h_step_48668, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, h_step_35628, h_step_42791⟩ := matrix_det_ne_zero_of_derivation_lem_2 (fun t : T => h_step_30717 t) D₀ h_step_35907 aux_sym_6395 V h_step_30717 hinj h_step_48534
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (mvpolyDef_208 π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => aux_sym_10631 π (.inr (i, b, l))
    obtain ⟨⟨h_step_32240, h_step_50180, -, -, -, -, -, h_step_10585, -⟩, -⟩ := hT
    let B : AuxNs1828 :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have h_step_55692 : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (mvpolyDef_208 π ⊕ Fin (S.r + 1)) ⊕ (T × (mvpolyDef_208 π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have h_step_22569 : ∀ i, AuxNs6360 1 w (W i) := fun i => by
      simpa [w] using aeval_lem_77 (w := w) (mvpoly_lem_226 (Sum.inl i))
    have h_step_55642 : ∀ (t : T) i, AuxNs6360 1 w (D t (W i)) := fun t i => by
      simpa [w] using aeval_lem_77 (w := w) (mvpoly_lem_226 (Sum.inr (t, i)))
    have h_step_16560 : ∀ j, aux_sym_9536 (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact aux_lem_3156 (hsize i) (hlt m).le
      · refine h_step_10585 B m (D t) (W i) ⟨h_step_55692, h_step_55692, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact aux_lem_19447 _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [aux_lem_12297 _ hm1, aux_lem_19447 _ hm1]
    have h_step_51441 : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have h_step_39017 : ∀ e N, N ≤ G^[8] m → AuxNs6360 N w e → aux_sym_9536 (G (G^[9] m)) B.y e := fun e N hN hq =>
      (h_step_50180 B (G^[9] m) _).1 w e (fun j => aux_lem_3156 (h_step_16560 j) (hlift (i := 1) (by omega) le_rfl))
        (aux_sym_3880 hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, aux_sym_9536 (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      h_step_19002 e (aux_lem_3156 he (h_step_51441 (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have aux_sym_3389 : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (h_step_14142 0 m m m a0 a0).2.2.2.1
      have h_step_17768 : m + m ≤ G^[1] m := (h_step_14142 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (h_step_14142 1 m _ _ h_step_17768 (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (h_step_14142 2 m _ 1 a2 (hlift (by norm_num) aux_sym_3389)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have aux_sym_6438 : C₁ ≤ G^[4] m := (h_step_14142 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have aux_sym_6135 : C₁ + 10 ≤ G^[5] m :=
        (h_step_14142 4 m _ _ aux_sym_6438 (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (h_step_42554 m)))).1
      have aux_sym_1912 : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans h_step_17768)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (h_step_14142 5 m _ _ aux_sym_1912 aux_sym_6135).2.1
      have aux_sym_10581 : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (h_step_14142 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (h_step_14142 7 m _ 1 aux_sym_10581 (hlift (by norm_num) aux_sym_3389)).1
    have h_step_13138 : ∀ (P : MvPolynomial (mvpolyDef_208 π ⊕ Fin (S.r + 1)) ℤ), aux_sym_388 m P →
        ∀ u : mvpolyDef_208 π ⊕ Fin (S.r + 1) → K, (∀ j, AuxNs6360 2 w (u j)) → AuxNs6360 C₁ w (aeval u P) :=
      fun P hP u hu => aeval_of_mvpoly_lem_50 hP u hu
    have h_step_41405 : ∀ i (t : T), AuxNs6360 ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := sum_lem_247 (N := C₁ + 9) Finset.univ
        (fun l => aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          aux_sym_3880 (aux_lem_33085 (h_step_13138 _ (hbu _) W fun j => aux_sym_3880 (h_step_22569 j) (by norm_num))
            (h_step_55642 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (h_step_30717 l) := fun i t => by
      have hm : ∀ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (h_step_30717 l) := fun l => by
        have h1 := (aux_sym_10227 zp (aux_sym_10631 π (.inr (i, o, l))) h_step_40153).1
        have h2 := h_step_11302 t _ (h_step_40153 (.inr l))
        refine ⟨(aux_lem_585 zp h1 h2.1).1, ?_⟩
        rw [(aux_lem_585 zp h1 h2.1).2, h2.2, h_step_33580, h_step_19157]
        rfl
      have hs := sum_lem_4 zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let aux_sym_4889 : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (aux_sym_10631 π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (h_step_30717 l)).det
    have hfA : ∀ s, aux_sym_4889 s ∈ zp.A ∧ zp.val (aux_sym_4889 s) = f₀ s := fun s => by
      have h := det_eq_of_matrix_lem_29 zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have aux_sym_706 : aux_sym_4889 none ≠ 0 := fun h0 => h_step_35628 ((hfA none).2.symm.trans (by rw [h0, aux_sym_290]))
    have h_step_55331 : (aux_sym_4889 none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, aux_sym_9536 (G (G^[9] m)) B.y
          (∑ l, aeval W (aux_sym_10631 π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        h_step_39017 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (h_step_41405 _ _)
      have aux_sym_6395 := (h_step_50180 B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (aux_sym_10631 π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (h_step_32240 B _ _ _ aux_sym_6395 aux_sym_6395).2.2.2.1
      exact (h_step_19002 _ (aux_lem_3156 hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have h_step_4656 : (Matrix.of fun s t : T => D t (aux_sym_4889 (some s) / aux_sym_4889 none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (aux_sym_4889 (some s) / aux_sym_4889 none) ∈ zp.A ∧
          zp.val (D t (aux_sym_4889 (some s) / aux_sym_4889 none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : aux_sym_4889 (some s) / aux_sym_4889 none ∈ zp.A ∧ zp.val (aux_sym_4889 (some s) / aux_sym_4889 none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← aux_sym_63 zp (hfA none).1 h_step_55331]
          exact aux_lem_585 zp (hfA _).1 h_step_55331
        have h2 := h_step_11302 t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (det_eq_of_matrix_lem_29 zp (Matrix.of fun s t : T => D t (aux_sym_4889 (some s) / aux_sym_4889 none)) fun s t => (hq s t).1).2
      rw [h0, aux_sym_290] at h2
      refine h_step_42791 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have h_step_56079 : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l)) =
          aux_sym_3112 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (aux_sym_10631 π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have aux_sym_989 : h_step_30717 b ≠ 0 := by
        rw [← h_step_33580 b]
        exact (h_step_19002 _ (aux_lem_3156 (hsize _) h_step_13316)).2 hb
      have hunit := S.ω.unit K₀ h_step_30717 h_step_4308.1.2.2 ⟨o, h_step_6787, by rw [h_step_42692]; exact one_ne_zero⟩ b aux_sym_989
      have h_step_17229 : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← h_step_33580 l, h0, aux_sym_290])
      have h_step_18306 : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (h_step_19002 _ (aux_lem_3156 (h_step_32240 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨h_step_17229, fun i t => ?_⟩
      by_contra aux_sym_8036
      have h_step_54585 : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (aux_sym_10631 π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (aux_sym_10631 π (.inr (i, b, l)))) = aeval (fun j => h_step_30717 j / h_step_30717 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (coeffDef_31 π j)) (fun j => h_step_30717 j / h_step_30717 b) j := by
          rintro (j | j)
          · exact ⟨h_step_40153 _, by rw [Sum.elim_inl, aux_sym_1439]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← h_step_33580, ← h_step_33580, ← aux_sym_63 zp (h_step_40153 _) (h_step_18306 b)]
            exact aux_lem_585 zp (h_step_40153 _) (h_step_18306 b)
        have h := aux_sym_10227 zp (aux_sym_10631 π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (coeffDef_31 π j)) (fun j => h_step_30717 j / h_step_30717 b) from funext fun j => (hu j).2]
        exact aeval_eq_of_mvpoly_lem_84 π _ K₀ _
      have h_step_11615 := eq_of_finset_lem_215 zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => h_step_40153 _)
        (h_step_18306 b) (fun l _ => h_step_18306 l) (fun l => (h_step_54585 l).1) (fun a ha => h_step_11302 t a ha)
      have h_step_22731 := hentry i t
      have h_step_8070 : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (aux_sym_10631 π (.inr (i, b, l)))) = aeval (fun j => h_step_30717 j / h_step_30717 b) (c i b l) := fun l => (h_step_54585 l).2
      have aux_sym_1515 : zp.val ((∑ l, aeval W (aux_sym_10631 π (.inr (i, o, l))) * D t (W (.inr l))) -
          aux_sym_3112 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (aux_sym_10631 π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(aux_lem_432 zp h_step_22731.1 h_step_11615.1).2, h_step_22731.2, h_step_11615.2]
        simp only [h_step_33580, h_step_8070]
        rw [sub_eq_zero]
        exact (h_step_4308.2 (D₀ t)).2 i b aux_sym_989
      have h_step_8192 : ∀ l, AuxNs6360 2 w (W (.inr l) / W (.inr b)) := fun l => aux_lem_26012 (h_step_22569 _) (h_step_22569 _) hb
      have h_step_45902 : ∀ l, AuxNs6360 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact aux_lem_26012 (aux_lem_9051 (aux_lem_33085 (h_step_22569 _) (h_step_55642 t _)) (aux_lem_33085 (h_step_22569 _) (h_step_55642 t _)))
          (by simpa [pow_two] using aux_lem_33085 (h_step_22569 (.inr b)) (h_step_22569 (.inr b))) (pow_ne_zero 2 hb)
      have h2 : AuxNs6360 ((S.r + 1) * (C₁ + 10)) w (aux_sym_3112 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (aux_sym_10631 π (.inr (i, b, l)))) (D t)) := by
        have h_step_12338 : ∀ l, AuxNs6360 (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (aux_sym_10631 π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine aux_lem_33085 (h_step_13138 _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact aux_sym_3880 (h_step_22569 _) (by norm_num)
            · exact h_step_8192 j
          · split_ifs with hl
            · exact aux_lem_26012 (h_step_45902 l) (h_step_8192 l) (div_ne_zero (h_step_17229 l hl) hb)
            · exact aux_sym_3880 (h_step_45902 l) (by norm_num)
        have h := sum_lem_247 Finset.univ _ fun l _ => h_step_12338 l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact aux_sym_3880 h (le_of_eq (by ring))
      have hq := aux_sym_3880 (aux_lem_9051 (h_step_41405 i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (h_step_39017 _ _ hN hq)).2 (sub_ne_zero.2 aux_sym_8036) aux_sym_1515
    have key := h_step_2868 m S.r p (mvpolyDef_208 π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, h_step_28942, h_step_10539, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) h_step_52872 h_step_56079 aux_sym_706 h_step_4656
    have hcomp : ∀ f : MvPolynomial (mvpolyDef_208 π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim aux_sym_9789 h_step_15380) f = algebraMap S.k S.E (aeval (Sum.elim (coeffDef_31 π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (coeffDef_31 π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have h_step_33702 : AuxNs3351 W (Sum.elim (coeffDef_31 π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have h_step_26618 : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have h_step_34578 : aeval (Sum.elim (coeffDef_31 π) x) h ≠ 0 := by
      intro h0
      exact h_step_7366 h ⟨h_step_28942.1.trans h_step_26618, h_step_28942.2.trans (Nat.pow_le_pow_right two_pos h_step_26618)⟩ h_step_10539
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, h_step_29619, hV⟩ := place_ideal_le_of_number_field_lem S.ω z h_step_6787 h_step_31968
    have hb := hbound S.k (coeffDef_31 π) x h_step_33702 h_step_34578 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero h_step_31968)).symm
    have hsum : ∑ j, logHeight₁ (coeffDef_31 π j) =
        ∑ i, aux_decl_970 (σ i) + ∑ a, ∑ b, ∑ l, aux_decl_970 (c a b l) := by
      rw [sum_eq_of_number_field_mvpoly_lem, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨aux_sym_4939, aux_sym_7803⟩ := aux_le_lem_1876 (d := finrank ℚ S.k) aux_sym_5952 hJ' (aux_le_lem_5483 hcard (by
      have := card_le_of_mvpoly_lem π h_step_9263
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) h_step_40784
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ aux_decl_970 q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, aux_decl_970 (σ i) + ∑ a, ∑ b, ∑ l, aux_decl_970 (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := le_of_number_field_lem_72 S.ω z
    have hd := log_le_lem_338 S.k
    rw [hz, add_assoc (S.ω.aux_sym_2182 z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.aux_sym_2182 z + (∑ i, aux_decl_970 (σ i) + ∑ a, ∑ b, ∑ l, aux_decl_970 (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add h_step_29619 le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_4939) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_7803) hd

end AuxNs3019.AuxNs3294
