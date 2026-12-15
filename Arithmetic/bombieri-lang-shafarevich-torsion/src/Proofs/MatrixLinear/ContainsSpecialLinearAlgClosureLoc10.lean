import Proofs.PolynomialRings.ContainsSpecialLinearMatrixDetCoeff
import Proofs.PolynomialRings.PolynomialRingsNs2312MatrixLinearNs812
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisNs2378
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open ArtinGaloisNs2890 MvPolynomial Module IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal
noncomputable section
variable {ν : ℕ}

structure AlgClosureLoc10 : Type 1 where
  σ : CoreArithmeticNs3364
  K : σ.I → WittSubspaceNs70
  neg : ∀ c : ℕ, (σ.convexMeasureDef_2 fun i => (finrank ℚ (K i).F : ℝ) ^ c * (1 + discrLogAbsDef_2 (K i).F)) = 0
def AlgClosureLoc10.ArtinGaloisNs846 (F : AlgClosureLoc10) (a : F.σ.Q) : Prop := (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F) ∧ F.σ.artinGaloisDef_1432 ![1, a] ≠ ⊤
theorem AlgClosureLoc10.val_iff_lem_32 (F : AlgClosureLoc10) : ∃ E : Subfield F.σ.Q, ∀ a, a ∈ E ↔ F.ArtinGaloisNs846 a := by
  have k : ∀ {a b c g : F.σ.Q}, F.ArtinGaloisNs846 a → F.ArtinGaloisNs846 b → (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F → F.σ.rep b i ∈ (F.K i).F →
      F.σ.rep c i ∈ (F.K i).F) → g ≠ 0 → (∀ O : ValuationSubring F.σ.Q, O.valuation g * max 1 (O.valuation c) ≤
        max 1 (O.valuation a) * max 1 (O.valuation b)) → F.ArtinGaloisNs846 c := fun ha hb h matrixLinearDef_936 core_arithmetic_eq_lem_15176 =>
    ⟨by filter_upwards [ha.1, hb.1, h] with i h1 h2 h3 using h3 h1 h2,
      ne_top_of_le_ne_top (add_ne_top.2 ⟨ha.2, hb.2⟩) (F.σ.artin_galois_le_of_val_lem_4 matrixLinearDef_936 fun O _ => core_arithmetic_eq_lem_15176 O)⟩
  have c : ∀ q : ℤ, F.ArtinGaloisNs846 q := fun q => by
    rw [← map_intCast (algebraMap ArtinGaloisStruct462 F.σ.Q)]
    exact ⟨(F.σ.artin_galois_eventually_lem_128 _).mono fun i h => h ▸ intCast_mem _ q, (F.σ.artin_galois_eventually_lem_100 _).2.2⟩
  have m : ∀ {a b}, F.ArtinGaloisNs846 a → F.ArtinGaloisNs846 b → F.ArtinGaloisNs846 (a * b) := fun ha hb =>
    k ha hb ((F.σ.combinatorics_graph_eventually_lem_20 _ _).mono fun i h => h ▸ mul_mem) one_ne_zero fun O => by
      rw [map_one, one_mul, map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
  refine ⟨{ carrier := {a | F.ArtinGaloisNs846 a}, mul_mem' := m, one_mem' := by simpa using c 1, zero_mem' := by simpa using c 0
            add_mem' := fun ha hb => ?_, neg_mem' := fun ha => by simpa using m (c (-1)) ha
            inv_mem' := fun a ha => ?_ }, fun _ => Iff.rfl⟩
  · refine k ha hb ((F.σ.artin_galois_eventually_lem_68 _ _).mono fun i h => h ▸ add_mem) one_ne_zero fun O => ?_
    rw [map_one, one_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add _ _).trans (max_le
      ((le_max_right _ _).trans (le_mul_of_one_le_right' (le_max_left _ _)))
      ((le_max_right _ _).trans (le_mul_of_one_le_left' (le_max_left _ _)))))
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [_root_.inv_zero]; exact ha
    refine k ha ha ((F.σ.artin_galois_eventually_lem_58 _).mono fun i h h1 _ => h ▸ inv_mem h1) a0 fun O => ?_
    refine le_trans ?_ (le_mul_of_one_le_right' (le_max_left _ _))
    rcases max_choice 1 (O.valuation a⁻¹) with e | e <;> rw [e]
    · rw [mul_one]; exact le_max_right _ _
    · rw [← map_mul, mul_inv_cancel₀ a0, map_one]; exact le_max_left _ _
theorem AlgClosureLoc10.artin_galois_ne_lem_78 (F : AlgClosureLoc10) {ι : Type} [Fintype ι] (a : ι → F.σ.Q) (h : ∀ i, F.ArtinGaloisNs846 (a i)) : F.σ.artinGaloisDef_1432 a ≠ ⊤ := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact (F.σ.val_eq_zero_lem 0).trans_ne zero_ne_top
  have := F.σ.artin_galois_le_of_val_lem a (fun o : Option ι => o.elim 1 a) a0 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact CoreArithmeticNs3364.artin_galois_le_of_val_lem_2 O a id rfl fun i => CoreArithmeticNs3364.val_exists_lem_64 O (fun o : Option ι => o.elim 1 a) (some i)
  rw [Nat.cast_one, one_mul, one_mul] at this
  exact ne_top_of_le_ne_top (F.σ.artin_galois_ne_lem_26 a fun j => (h j).2) this
theorem AlgClosureLoc10.frames (hV : ArtinGaloisStruct196) (F : AlgClosureLoc10) (Ω : IntermediateField ArtinGaloisStruct462 F.σ.Q) {B : Type} [Fintype B] {n : ℕ}
    (D : Fin n → Derivation ArtinGaloisStruct462 Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω)
    (hu : ∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range y)) (u β i)) (h1 : ∀ a, F.ArtinGaloisNs846 (y a))
    (h2 : ∀ β i, F.ArtinGaloisNs846 (u β i)) : F.σ.IsArtinGaloisEventuallyPred4 (fun β => (IsInfPlaceFinPlaceExistsPred4 D (u β)).1) (fun β i => (u β i : F.σ.Q)) 0 := by
  obtain ⟨E, hE⟩ := F.val_iff_lem_32
  let z : Arithmetic2.V.CoreArithmeticNs62 Ω F.σ.Q := ⟨⊤, Ω.val.toRingHom.comp (Subring.subtype ⊤)⟩
  have artinGaloisDef_98 : ∀ g : Ω, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.ArtinGaloisNs846 (IsMatrixLinearExistsPred634 y u o : Ω) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 b, h2 p.1 p.2]
  have hT : ArtinGaloisNs2378 F.σ F.K := fun C => by
    have := F.σ.artin_galois_le_lem_10 (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + discrLogAbsDef_2 (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + discrLogAbsDef_2 (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  refine F.σ.artin_galois_prop_lem_912 (F.artin_galois_ne_lem_78 _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := ArtinGaloisNs3144.artin_galois_mem_lem_976 hV D y hy u hu alg ε hε
  simpa only [artinGaloisDef_98] using h F.σ z F.K hT (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
    rw [artinGaloisDef_98]
    exact ((hE _).1 ((Subfield.closure_le (t := E.comap Ω.val.toRingHom)).2
      (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

def MatrixLinearNs796 (σ : CoreArithmeticNs3364) (f : ∀ O : ValuationSubring σ.Q, O.ValueGroup) (c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → σ.Q), b ≠ 0 ∧ (∀ O, valDef_34 O b = f O) ∧ σ.artinGaloisDef_1432 b ≤ c
theorem val_eq_lem_184 {L ι ι' : Type} [Field L] [Fintype ι] [Fintype ι'] (O : ValuationSubring L) (a : ι → L) (b : ι' → L) :
    valDef_34 O (fun p : ι × ι' => a p.1 * b p.2) = valDef_34 O a * valDef_34 O b :=
  le_antisymm (Finset.sup_le fun p _ => (map_mul _ _ _).trans_le (mul_le_mul' (CoreArithmeticNs3364.val_exists_lem_64 O a p.1) (CoreArithmeticNs3364.val_exists_lem_64 O b p.2)))
    (CoreArithmeticNs3364.artin_galois_le_of_val_lem_2 O a (· * valDef_34 O b) (zero_mul _) fun i => CoreArithmeticNs3364.artin_galois_le_of_val_lem_2 O b (O.valuation (a i) * ·) (mul_zero _) fun j =>
      (map_mul _ _ _).ge.trans (CoreArithmeticNs3364.val_exists_lem_64 O (fun p : ι × ι' => a p.1 * b p.2) (i, j)))
theorem matrix_linear_ne_zero_lem_586 {L ι ι' : Type} [Field L] {a : ι → L} {b : ι' → L} (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun p : ι × ι' => a p.1 * b p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  exact fun e => mul_ne_zero hi hj (congrFun e (i, j))
theorem SumProdStruct18 (σ : CoreArithmeticNs3364) {ι : Type} {τ : ι → Type} [∀ i, Fintype (τ i)] (b : ∀ i, τ i → σ.Q) (h : ∀ i, b i ≠ 0)
    (s : Finset ι) : ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ.Q), a ≠ 0 ∧ (∀ O, valDef_34 O a = ∏ i ∈ s, valDef_34 O (b i)) ∧
      σ.artinGaloisDef_1432 a = ∑ i ∈ s, σ.artinGaloisDef_1432 (b i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun e => one_ne_zero (congrFun e ()), fun O => by simp [valDef_34],
      σ.val_eq_zero_lem 1⟩
  | cons i s hi ih =>
    obtain ⟨κ, _, a, h1, h2, h3⟩ := ih
    exact ⟨_, inferInstance, _, matrix_linear_ne_zero_lem_586 (h i) h1, fun O => by rw [val_eq_lem_184, h2, Finset.prod_cons], by
      rw [σ.artin_galois_eq_lem_646 (h i) h1, h3, Finset.sum_cons]⟩
theorem MatrixLinearNs796.mul {σ : CoreArithmeticNs3364} {f f' c c'} (h : MatrixLinearNs796 σ f c) (h' : MatrixLinearNs796 σ f' c') : MatrixLinearNs796 σ (fun O => f O * f' O) (c + c') := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨ι', _, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h'
  exact ⟨_, inferInstance, _, matrix_linear_ne_zero_lem_586 a1 mvpoly_poly_eq_lem_1986, fun O => by rw [val_eq_lem_184, a2, polynomial_rings_eq_lem_4406], (σ.artin_galois_eq_lem_646 a1 mvpoly_poly_eq_lem_1986).trans_le (add_le_add a3 polynomial_rings_eq_lem_3516)⟩
theorem MatrixLinearNs796.pow {σ : CoreArithmeticNs3364} {f c} (h : MatrixLinearNs796 σ f c) (n : ℕ) : MatrixLinearNs796 σ (fun O => f O ^ n) (n * c) := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨κ, _, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := SumProdStruct18 σ (fun _ : Fin n => a) (fun _ => a1) Finset.univ
  exact ⟨κ, inferInstance, b, mvpoly_poly_eq_lem_1986, fun O => by simp [polynomial_rings_eq_lem_4406, a2], by
    rw [polynomial_rings_eq_lem_3516, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_right a3 _⟩
theorem MatrixLinearNs796.sum_prod_mem_of_mvpoly_poly_lem {σ : CoreArithmeticNs3364} {ι : Type} [Fintype ι] {f : ι → ∀ O : ValuationSubring σ.Q, O.ValueGroup} {c}
    (h : ∀ i, MatrixLinearNs796 σ (f i) c) : MatrixLinearNs796 σ (fun O => ∏ i, f i O) (Fintype.card ι * c) := by
  choose τ _ a a1 a2 a3 using h
  obtain ⟨κ, _, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := SumProdStruct18 σ a a1 Finset.univ
  exact ⟨κ, inferInstance, b, mvpoly_poly_eq_lem_1986, fun O => by simp [polynomial_rings_eq_lem_4406, a2], polynomial_rings_eq_lem_3516.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a3 i).trans_eq
    (nsmul_eq_mul _ _))⟩
theorem matrix_linear_eq_lem_10208 {ι Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] {t : ι → Φ} (hb : IsTranscendenceBasis ArtinGaloisStruct462 t) (x : ι → Φ) :
    ∃ D : Derivation ArtinGaloisStruct462 Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Φ := aeval t
  let g : MvPolynomial ι ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom ArtinGaloisStruct462 Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι ArtinGaloisStruct462) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι ArtinGaloisStruct462) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι ArtinGaloisStruct462) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι ArtinGaloisStruct462) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι ArtinGaloisStruct462) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι ArtinGaloisStruct462)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι ArtinGaloisStruct462)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι ArtinGaloisStruct462)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι ArtinGaloisStruct462) (FractionRing (MvPolynomial ι ArtinGaloisStruct462)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι ArtinGaloisStruct462] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom ArtinGaloisStruct462 Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap ArtinGaloisStruct462 _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))


theorem AlgClosureLoc10.matrix_linear_eq_of_matrix_det_lem_34 (hV : ArtinGaloisStruct196) (F : AlgClosureLoc10) {B τ : Type} [Fintype B] [Fintype τ] [DecidableEq τ]
    (D : τ → Derivation ArtinGaloisStruct462 F.σ.Q F.σ.Q) (y : τ → F.σ.Q) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → τ → F.σ.Q) (j : B → F.σ.Q) (hj : ∀ β, (Matrix.of fun a i => D a (u β i) / u β i).det = j β)
    (ideal_zmod_eventually_lem : ∀ β, j β ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range y)) (u β i)) (h1 : ∀ a, F.ArtinGaloisNs846 (y a))
    (h2 : ∀ β i, F.ArtinGaloisNs846 (u β i)) : F.σ.IsArtinGaloisEventuallyPred4 j (fun β i => u β ((Fintype.equivFin τ).symm i)) 0 := by
  obtain ⟨E, hE⟩ := F.val_iff_lem_32
  generalize (Fintype.equivFin τ).symm = e
  let z : Arithmetic2.V.CoreArithmeticNs62 F.σ.Q F.σ.Q := ⟨⊤, Subring.subtype ⊤⟩
  have artinGaloisDef_98 : ∀ g, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.ArtinGaloisNs846 (IsMatrixLinearExistsPred634 (y ∘ e) (fun β => u β ∘ e) o) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 _, h2 _ _]
  have hT : ArtinGaloisNs2378 F.σ F.K := fun C => by
    have := F.σ.artin_galois_le_lem_10 (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + discrLogAbsDef_2 (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + discrLogAbsDef_2 (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  have e1 : ∀ β, IsInfPlaceFinPlaceExistsPred4 (D ∘ e) (u β ∘ e) = j β := fun β =>
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun a i => D a (u β i) / u β i)).trans (hj β)
  refine F.σ.artin_galois_prop_lem_912 (F.artin_galois_ne_lem_78 _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := ArtinGaloisNs3144.artin_galois_mem_lem_976 hV (D ∘ e) (y ∘ e) (fun a b => (hy _ _).trans (by simp)) (fun β => u β ∘ e)
    (fun β => e1 β ▸ ideal_zmod_eventually_lem β) (fun β i => by rw [e.surjective.range_comp]; exact alg β _) ε hε
  simpa only [artinGaloisDef_98, e1, Function.comp_apply] using h F.σ z F.K hT (fun _ _ => trivial)
    ((eventually_all_finset G).2 fun g hg => by
      rw [artinGaloisDef_98]
      exact ((hE _).1 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

theorem matrix_linear_eq_lem_8850 {R Q ι : Type} [CommRing R] [Field Q] [Algebra R Q] {κ : Subfield Q} {y : ι → Q} (𝒟 : Derivation R Q Q)
    (D : Derivation κ (adjoin κ (Set.range y)) (adjoin κ (Set.range y))) (h0 : ∀ x ∈ κ, 𝒟 x = 0)
    (h1 : ∀ b, 𝒟 (y b) = D ⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩) (w : adjoin κ (Set.range y)) : 𝒟 w = D w := by
  obtain ⟨w, hw⟩ := w
  induction hw using adjoin_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h1 b
  | algebraMap x => exact (h0 x x.2).trans (congrArg Subtype.val (D.map_algebraMap x)).symm
  | add x y hx hy a b =>
    refine (𝒟.map_add x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.map_add ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (· + ·) a b
  | inv x hx a =>
    refine (𝒟.leibniz_inv x).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz_inv ⟨x, hx⟩)).symm)
    exact congrArg (-x⁻¹ ^ 2 * ·) a
  | mul x y hx hy a b =>
    refine (𝒟.leibniz x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (fun p q => x * p + y * q) b a

theorem val_le_lem_280 {Q : Type} [Field Q] (O : ValuationSubring Q) {τ : Q} (h0 : τ ≠ 0) {m : O.ValueGroup} (h1 : 1 ≤ m)
    (h2 : O.valuation τ ≤ m) : ∃ k : Fin 3, O.valuation (![τ, 1 + τ, 1 + τ⁻¹] k) = 1 ∧
      1 ≤ O.valuation (![1, 1, -τ⁻¹ ^ 2] k / ![τ, 1 + τ, 1 + τ⁻¹] k) * m ^ 2 := by
  have k : ∀ w : Q, O.valuation w = 1 → O.valuation w = 1 ∧ 1 ≤ O.valuation (1 / w) * m ^ 2 := fun w h =>
    ⟨h, by rw [map_div₀, h, map_one, div_one, one_mul]; exact one_le_pow_of_one_le' h1 2⟩
  rcases lt_trichotomy (O.valuation τ) 1 with h | h | h
  · exact ⟨1, k _ (O.valuation.map_one_add_of_lt h)⟩
  · exact ⟨0, k _ h⟩
  · have e := O.valuation.map_one_add_of_lt (x := τ⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    refine ⟨2, e, ?_⟩
    show 1 ≤ O.valuation (-τ⁻¹ ^ 2 / (1 + τ⁻¹)) * m ^ 2
    rw [map_div₀, e, div_one, Valuation.map_neg, map_pow, ← mul_pow]
    refine one_le_pow_of_one_le' (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)) 2
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]

theorem AlgClosureLoc10.power_2 {ν : ℕ} (hV : ArtinGaloisStruct196) (F : AlgClosureLoc10) (s : Finset F.σ.Q) (hs : ∀ a ∈ s, F.ArtinGaloisNs846 a) (κ : Subfield F.σ.Q)
    (hκ : κ = Subfield.closure s) : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ ∀ (n : ℕ) (y : Fin n → Fin ν → F.σ.Q), (∀ i a, F.ArtinGaloisNs846 (y i a)) →
    AlgebraicIndependent κ (fun p : Fin n × Fin ν => y p.1 p.2) →
    ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range (y i))) (adjoin κ (Set.range (y i))))
      (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range (y i)))),
    (∀ i a b, D i a ⟨y i b, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) → (∀ i, ∀ u ∈ U i, IsInfPlaceFinPlaceExistsPred4 (D i) u ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (a : ι → F.σ.Q) (g : Fin n → F.σ.Q) (p r : ℕ) (f : Fin n → ∀ O : ValuationSubring F.σ.Q, O.ValueGroup)
      (c : ℝ≥0∞), a ≠ 0 → (∀ i, g i ≠ 0 ∧ MatrixLinearNs796 F.σ (f i) c) → (∀ O, Over ArtinGaloisStruct462 O → ∀ i, ∃ u ∈ U i,
        (∀ b, O.valuation (u b : F.σ.Q) = 1) ∧
          O.valuation (g i) * valDef_34 O a ^ p ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (D i) u).1 ^ r * f i O) →
      n * (p * F.σ.artinGaloisDef_1432 a) ≤ n * c + r * c₀ := by
  classical
  obtain ⟨E, hE⟩ := F.val_iff_lem_32
  obtain ⟨t, -, hm⟩ := exists_maximal_algebraicIndependent (R := ArtinGaloisStruct462) ∅ (s : Set F.σ.Q) (Set.empty_subset _)
    algebraicIndependent_empty
  haveI : Fintype t := (s.finite_toSet.subset hm.prop.2).fintype
  have convexMeasureDef_126 : AlgebraicIndependent ArtinGaloisStruct462 ((↑) : t → F.σ.Q) := hm.prop.1
  have h_step_hyp_2486 : ∀ l : t, l.1 ∈ κ := fun l => hκ ▸ Subfield.subset_closure (hm.prop.2 l.2)
  have h_le_hyp_12714 : κ ≤ E := hκ ▸ Subfield.closure_le.2 fun a ha => (hE a).2 (hs a ha)
  have halg : ∀ S, t ⊆ S → ∀ a ∈ κ, IsAlgebraic (adjoin ArtinGaloisStruct462 S) a := fun S hS a ha => by
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le
      (t := (algebraicClosure (adjoin ArtinGaloisStruct462 S) F.σ.Q).toSubfield)).2 (fun a ha => ?_) (hκ ▸ ha))
    refine mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (IsAlgebraic.tower_top_of_subalgebra_le
      (Algebra.adjoin_mono ((Set.image_id t).trans_subset hS)) (by_contra fun hc => hc ?_)))
    exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ⟨a, hm.le_of_ge ⟨hm.prop.1.insert hc,
      Set.insert_subset ha hm.prop.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩⟩ : Algebra.adjoin ArtinGaloisStruct462 (id '' t))
  let T : Option t → F.σ.Q := fun o => o.elim 1 (↑)
  have hT : MatrixLinearNs796 F.σ (fun O => valDef_34 O T) (F.σ.artinGaloisDef_1432 T) :=
    ⟨_, inferInstance, T, fun e => one_ne_zero (congrFun e none), fun _ => rfl, le_rfl⟩
  refine ⟨(2 * Fintype.card t : ℕ) * F.σ.artinGaloisDef_1432 T, mul_ne_top (natCast_ne_top _) (F.artin_galois_ne_lem_78 T (by
    rintro (_ | l); exacts [(hE _).1 E.one_mem, (hE _).1 (h_le_hyp_12714 (h_step_hyp_2486 l))])),
    fun n y hy ind D U hD hU ι _ a g p r f c a0 hg loc => ?_⟩
  have hQ : ∀ c, algebraMap ArtinGaloisStruct462 F.σ.Q c ∈ (algebraicClosure κ F.σ.Q).toSubfield := fun c => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq (Rat.castHom κ) (algebraMap ArtinGaloisStruct462 F.σ.Q)
      (RingHom.injective _) (RingHom.ext_rat _ _))
  have hY := convexMeasureDef_126.sumElim_of_tower (S := (algebraicClosure κ F.σ.Q).toSubfield.toIntermediateField hQ)
    (Set.range_subset_iff.2 fun l => ⟨⟨l, (algebraicClosure κ F.σ.Q).algebraMap_mem ⟨l, h_step_hyp_2486 l⟩⟩, rfl⟩)
    ind.algebraicClosure
  obtain ⟨Y, zmodDef_270⟩ : ∃ Y, Y = Sum.elim (fun p : Fin n × Fin ν => y p.1 p.2) ((↑) : t → F.σ.Q) := ⟨_, rfl⟩
  rw [← zmodDef_270] at hY
  have core_arithmetic_le_lem_1694 : ∀ i b, y i b = Y (.inl (i, b)) := fun _ _ => zmodDef_270 ▸ rfl
  have y2 : ∀ l : t, l.1 = Y (.inr l) := fun _ => zmodDef_270 ▸ rfl
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := exists_isTranscendenceBasis_superset (R := ArtinGaloisStruct462) (s := Set.range Y) hY.to_subtype_range
  choose 𝒟 h_step_hyp_27998 using fun q => matrix_linear_eq_lem_10208 complexAnalyticDef_38 fun w => if Y q = w then 1 else 0
  have dual : ∀ q q', 𝒟 q (Y q') = if q = q' then 1 else 0 := fun q q' =>
    (h_step_hyp_27998 q ⟨_, abelianHeightsDef_260 ⟨q', rfl⟩⟩).trans (if_congr hY.injective.eq_iff rfl rfl)
  have linear_recurrence_eq_lem_486 : ∀ q, ∀ x ∈ κ, 𝒟 (.inl q) x = 0 := fun q x hx => (Submodule.mem_bot _).1
    (artin_galois_mem_lem_154 (𝒟 (.inl q)) t ⊤ (fun _ _ => mem_top) ⊥ (fun l hl => (Submodule.mem_bot _).2
      ((congrArg _ (y2 ⟨l, hl⟩)).trans ((dual _ _).trans (if_neg Sum.inl_ne_inr)))) mem_top (halg t le_rfl x hx))
  have linear_recurrence_eq_lem_500 : ∀ i b (w : adjoin κ (Set.range (y i))), 𝒟 (.inl (i, b)) w = D i b w := fun i b =>
    matrix_linear_eq_lem_8850 _ _ (linear_recurrence_eq_lem_486 _) fun b' => by
      rw [hD, core_arithmetic_le_lem_1694, dual]
      by_cases e : b = b' <;> simp [e]
  have linear_recurrence_eq_lem_320 : ∀ i i' b, i ≠ i' → ∀ w : adjoin κ (Set.range (y i')), 𝒟 (.inl (i, b)) w = 0 := fun i i' b e =>
    matrix_linear_eq_lem_8850 _ 0 (linear_recurrence_eq_lem_486 _) fun b' => by rw [Derivation.zero_apply, core_arithmetic_le_lem_1694, dual]; simp [e]
  have t0 : ∀ l : t, l.1 ≠ 0 := convexMeasureDef_126.ne_zero
  have t1 : ∀ l : t, 1 + l.1 ≠ 0 := fun l e => convexMeasureDef_126.transcendental l (by
    rw [eq_neg_of_add_eq_zero_right e]; exact isAlgebraic_one.neg)
  let w : Fin 3 → t → F.σ.Q := fun k l => ![l.1, 1 + l.1, 1 + l.1⁻¹] k
  let d : Fin 3 → t → F.σ.Q := fun k l => ![1, 1, -l.1⁻¹ ^ 2] k
  have h_mem_hyp_4224 : ∀ k l, w k l ∈ κ := fun k l => by
    fin_cases k
    exacts [h_step_hyp_2486 l, add_mem κ.one_mem (h_step_hyp_2486 l), add_mem κ.one_mem (inv_mem (h_step_hyp_2486 l))]
  have wd : ∀ q k l, 𝒟 q (w k l) = d k l * 𝒟 q l := fun q k l => by
    fin_cases k <;> simp [w, d, Derivation.leibniz_inv]
  have polynomial_rings_lt_lem_158 : ∀ k l, d k l / w k l ≠ 0 := fun k l => by
    fin_cases k
    exacts [div_ne_zero one_ne_zero (t0 l), div_ne_zero one_ne_zero (t1 l),
      div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (t0 l)))) fun e => t1 l (by
        have e' : 1 + l.1⁻¹ = 0 := e
        linear_combination l.1 * e' - mul_inv_cancel₀ (t0 l))]
  have sub : ∀ (L : Subfield F.σ.Q) (h : κ ≤ L) i, (∀ b, y i b ∈ L) → ∀ x : adjoin κ (Set.range (y i)), x.1 ∈ L :=
    fun L h i h' x => (adjoin_le_iff (T := L.toIntermediateField fun c => h c.2)).2 (Set.range_subset_iff.2 h') x.2
  have hb := F.matrix_linear_eq_of_matrix_det_lem_34 hV (B := (∀ i, U i) × (t → Fin 3)) 𝒟 Y dual
    (fun β => Sum.elim (fun q => ((β.1 q.1).1 q.2).1) fun l => w (β.2 l) l)
    (fun β => (∏ i, (IsInfPlaceFinPlaceExistsPred4 (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) (fun β => ?_)
    (fun β => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => hU i _ (β.1 i).2 (Subtype.ext e))
      (Finset.prod_ne_zero_iff.2 fun l _ => polynomial_rings_lt_lem_158 _ l)) ?_ ?_ ?_
  rotate_left
  · have matrixLinearDef_486 : ∀ A : Matrix (Fin n × Fin ν ⊕ t) (Fin n × Fin ν ⊕ t) F.σ.Q, (∀ q l, A (.inl q) (.inr l) = 0) →
        A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := fun A h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₁₂ = 0 from Matrix.ext h]
      exact Matrix.det_fromBlocks_zero₁₂ _ _ _
    rw [matrixLinearDef_486 _ fun q l => _root_.div_eq_zero_iff.2 (.inl (linear_recurrence_eq_lem_486 q _ (h_mem_hyp_4224 (β.2 l) l))), ← Matrix.det_diagonal (n := t)]
    congr 1
    · have e : ∀ i, (IsInfPlaceFinPlaceExistsPred4 (D i) (β.1 i).1).1 =
          (Matrix.of fun b b' => (D i b ((β.1 i).1 b')).1 / ((β.1 i).1 b').1).det := fun i =>
        (adjoin κ (Set.range (y i))).val.toRingHom.map_det
          (Matrix.of fun b b' => D i b ((β.1 i).1 b') / (β.1 i).1 b')
      rw [Finset.prod_congr rfl fun i _ => e i, ← Matrix.det_blockDiagonal,
        ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine congrArg _ (Matrix.ext fun ⟨i, b⟩ ⟨i', b'⟩ => ?_)
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      show 𝒟 (.inl (i, b)) ((β.1 i').1 b').1 / ((β.1 i').1 b').1 = _
      by_cases h : i = i'
      · subst h
        rw [Matrix.blockDiagonal_apply_eq, linear_recurrence_eq_lem_500]; rfl
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, linear_recurrence_eq_lem_320 i i' b h, zero_div]
    · refine congrArg _ (Matrix.ext fun l l' => ?_)
      show 𝒟 (.inr l) (w (β.2 l') l') / w (β.2 l') l' = _
      rw [wd, show 𝒟 (.inr l) l' = _ from (congrArg _ (y2 l')).trans (dual _ _), Matrix.diagonal_apply]
      by_cases h : l = l' <;> simp [h]
  · have h1 := halg (Set.range Y) fun l hl => ⟨_, (y2 ⟨l, hl⟩).symm⟩
    rintro β (q | l)
    · exact mem_algebraicClosure_iff.1 (sub (algebraicClosure (adjoin ArtinGaloisStruct462 (Set.range Y)) F.σ.Q).toSubfield
        (fun x hx => mem_algebraicClosure_iff.2 (h1 x hx)) q.1 (fun b => IntermediateField.algebraMap_mem _
          (⟨y q.1 b, subset_adjoin _ _ ⟨_, (core_arithmetic_le_lem_1694 _ b).symm⟩⟩ : adjoin ArtinGaloisStruct462 (Set.range Y))) _)
    · exact h1 _ (h_mem_hyp_4224 _ l)
  · rintro (q | l)
    exacts [core_arithmetic_le_lem_1694 q.1 q.2 ▸ hy q.1 q.2, y2 l ▸ (hE _).1 (h_le_hyp_12714 (h_step_hyp_2486 l))]
  · rintro β (q | l)
    exacts [(hE _).1 (sub E h_le_hyp_12714 q.1 (fun b => (hE _).2 (hy _ b)) _), (hE _).1 (h_le_hyp_12714 (h_mem_hyp_4224 _ l))]
  obtain ⟨ι₁, _, b, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (MatrixLinearNs796.sum_prod_mem_of_mvpoly_poly_lem fun i => (hg i).2).mul ((hT.pow (2 * Fintype.card t)).pow r)
  obtain ⟨ι₂, _, a', a1, a2, -⟩ := F.σ.ArtinGaloisStruct116 a (p * n)
  have key : ∀ O : ValuationSubring F.σ.Q, Over ArtinGaloisStruct462 O → ∃ β : (∀ i, U i) × (t → Fin 3),
      (∀ q, O.valuation (Sum.elim (fun q : Fin n × Fin ν => ((β.1 q.1).1 q.2).1) (fun l => w (β.2 l) l) q) = 1) ∧
      O.valuation (∏ i, g i) * valDef_34 O a' ≤
        O.valuation ((∏ i, (IsInfPlaceFinPlaceExistsPred4 (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) ^ r * valDef_34 O b ^ 1 := by
    intro O hO
    choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using loc O hO
    choose k c1 c2 using fun l : t => val_le_lem_280 O (t0 l) (m := valDef_34 O T)
      ((map_one O.valuation).ge.trans (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ none)))
      (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ (some l)))
    refine ⟨(fun i => ⟨u i, u1 i⟩, k), by rintro (q | l); exacts [core_arithmetic_eq_lem_20322 _ _, c1 l], ?_⟩
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => wittMvpolyPolyDef_84 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => c2 l) r
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] at h1 h2
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Fintype.card_fin] at h1
    rw [a1, mvpoly_poly_eq_lem_1986, pow_one, map_mul, map_prod, map_prod, map_prod, mul_pow, mul_mul_mul_comm, ← mul_pow]
    exact h1.trans (le_mul_of_one_le_right' h2)
  have m1 := F.σ.artin_galois_prop_of_val_lem_30 b (a2 a0) hb r 0 1 (Finset.prod_ne_zero_iff.2 fun i _ => (hg i).1) ∅ ∅
    (fun O h => (key O h).imp fun _ h => h.2) (fun q _ => (key _ (F.σ.val_iff_lem_408 q)).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩)
    fun _ h => h.elim
  have log_sum_prod_exists_lem := F.σ.artin_galois_le_of_val_lem a a' a0 (p * n) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
  simp only [F.σ.artin_galois_eq_zero_lem_528, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 log_sum_prod_exists_lem
  rw [Fintype.card_fin] at polynomial_rings_eq_lem_4406
  rw [← mul_assoc, mul_comm (n : ℝ≥0∞), ← Nat.cast_mul]
  exact log_sum_prod_exists_lem.trans (m1.trans polynomial_rings_eq_lem_4406)


structure Data2 (ν s : ℕ) (η : ℝ) extends AlgClosureLoc10 where
  Φ : Fin (ν + 1) → MatrixLinearNs70 σ.Q ν
  hom : ∀ a, (Φ a).IsHomogeneous s
  matrix_linear_eq_zero_lem_812 : ∀ x : ArtinGaloisStruct14 σ.Q ν, (∀ a, eval x (Φ a) = 0) → x = 0
  coef : ∀ a α, toAlgClosureLoc10.ArtinGaloisNs846 ((Φ a).coeff α)
  pick : ∀ E : Subfield σ.Q, (E : Set σ.Q).Countable → (∀ a ∈ E, toAlgClosureLoc10.ArtinGaloisNs846 a) → ∀ u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) σ.Q,
    (∀ a b, u a b ∈ E) → u.det ≠ 0 → ∃ z : ArtinGaloisStruct14 σ.Q ν, z 0 = 1 ∧ (∀ a, toAlgClosureLoc10.ArtinGaloisNs846 (z a)) ∧ IsMatrixDetCoeffEqZeroPred E z ∧ σ.artinGaloisDef_1432 z ≤ 1 ∧
      σ.artinGaloisDef_1432 (fun a => eval z (Φ a)) ≤ 1 ∧ ENNReal.ofReal η ≤ σ.artinGaloisDef_1432 (u.mulVec z)
theorem finrank_iff_lem_8 (K : Type) [Field K] [NumberField K] : ∃ (K' : WittSubspaceNs70) (ι : K →+* ArtinGaloisStruct462), (∀ x, x ∈ K'.F ↔ ∃ y, ι y = x) ∧
    finrank ℚ K'.F = finrank ℚ K ∧ discrLogAbsDef_2 K'.F = discrLogAbsDef_2 K ∧
    ∀ (τ : Type) [Fintype τ] (x : τ → K), affineHeight (fun j => ι (x j)) = logHeightFinrankDef_2 x := by
  let ι : K →ₐ[ℚ] ArtinGaloisStruct462 := IsAlgClosed.lift
  obtain ⟨K', e⟩ : ∃ K' : WittSubspaceNs70, Nonempty (K ≃ₐ[ℚ] K'.F) := ⟨⟨ι.fieldRange,
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional⟩, ⟨AlgEquiv.ofInjectiveField ι⟩⟩
  obtain ⟨e⟩ := e
  refine ⟨K', K'.F.val.toRingHom.comp e.toRingEquiv.toRingHom, fun x => ⟨fun h => ⟨e.symm ⟨x, h⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩, fun ⟨y, h⟩ => h ▸ (e y).2⟩, e.toLinearEquiv.finrank_eq.symm, ?_,
    fun τ _ x => ?_⟩
  · rw [discrLogAbsDef_2, discrLogAbsDef_2, NumberField.discr_eq_discr_of_algEquiv K e]
  · exact (matrix_linear_exists_lem_724 K' fun j => e (x j)).trans (log_height_eq_zero_lem_26 e.toRingEquiv.toRingHom x)

theorem mvpoly_poly_sum_exists_lem_6 {L : Type} [Field L] (f : ℚ →+* L) (N m : ℕ) (μ) : MvPolynomial.map f (mvpolyPolySumDef_62 ℚ N m μ) = mvpolyPolySumDef_62 L N m μ := by
  unfold mvpolyPolySumDef_62
  split_ifs <;> simp

theorem sum_exists_lem_216 {K : Type} [Field K] [NumberField K] {s : ℕ} (Φ : ArtinGaloisNs82 K ν s) {X Y : Set (ArtinGaloisStruct14 K ν)} {U : ℝ} (IsArtinGaloisEqPred1428 : 0 ≤ U)
    (g : GeneralPosition (2 * s) X) (h : Φ.PolynomialRingsNs4 X Y) (hX : AbelianHeightsNs112 U X) (hY : AbelianHeightsNs112 U Y) :
    ∃ (c : Fin (ν + 1) × (Fin (ν + 1) → Fin (s + 1)) → K) (r : K), r ≠ 0 ∧ (∀ i, ∑ μ, C (c (i, μ)) * mvpolyPolySumDef_62 K ν s μ = C r * Φ.F i) ∧
      ∀ q, logHeightFinrankDef_2 ![1, c q] ≤ ((ν + 1) * (s + 1) ^ (ν + 1) * (1 + s)) * U + ((ν + 1) * (s + 1) ^ (ν + 1)) ^ 2 := by
  obtain ⟨c, r, abelianHeightsDef_526, e, b⟩ := rel Φ (mvpolyPolySumDef_62 K ν s) abelian_heights_eq_lem_2062 (fun i => submodule_deg_sum_eq_lem (Φ.hom i)) g (J := (1 + s) * U) (by positivity)
    fun x hx => by
      have := (abelian_heights_le_lem_738 (m := s) x (hX x hx).1).trans (mul_le_mul_of_nonneg_left (hX x hx).2 s.cast_nonneg)
      linarith [AbelianHeightsNs112.arithmeticAction h hY x hx]
  obtain ⟨q₀, h0⟩ : ∃ q, c q ≠ 0 := by
    by_contra hc
    push Not at hc
    refine one_ne_zero ((eval_X (f := fun _ => (1 : K)) 0).symm.trans (Φ.polynomial_rings_eq_zero_of_mvpoly_poly_lem (eval fun _ => 1) (fun i => ?_) 0))
    have := e i
    simp only [hc, zero_smul, Finset.sum_const_zero] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 abelianHeightsDef_526), map_zero]
  refine ⟨(c q₀)⁻¹ • c, (c q₀)⁻¹ * r, mul_ne_zero (inv_ne_zero h0) abelianHeightsDef_526, fun i => ?_, fun q => ?_⟩
  · rw [C_mul, mul_assoc, ← e i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]
  · refine (abelian_heights_exists_lem_170 (x := (c q₀)⁻¹ • c) fun a => .inr ?_).trans ((log_height_eq_lem_22 c (inv_ne_zero h0)).trans_le (b.trans_eq ?_))
    · fin_cases a
      exacts [⟨q₀, .inl (inv_mul_cancel₀ h0).symm⟩, ⟨q, .inl rfl⟩]
    · simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast; ring

theorem matrix_linear_eq_lem_10356 (h : ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, IsEmpty (Data2 ν s η)) : PolynomialRingsNs2312.IsFinrankExistsPred134 ν := by
  classical
  intro η hη
  obtain ⟨s₀, h⟩ := h η hη
  refine ⟨s₀, fun s hs => by_contra fun hc => not_nonempty_iff.2 (h s hs) ?_⟩
  have ex : ∀ b : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Φ : ArtinGaloisNs82 K ν s) (X Y : Set (ArtinGaloisStruct14 K ν)) (U : ℝ),
      ((b + 2 * s : ℕ) : ℝ) * (finrank ℚ K : ℝ) ^ (b + 2 * s) * (1 + discrLogAbsDef_2 K) ≤ U ∧ Φ.PolynomialRingsNs4 X Y ∧ AbelianHeightsNs112 U X ∧ AbelianHeightsNs112 U Y ∧
        ∀ u : GL (Fin (ν + 1)) K, ¬MatrixLinearNs2764 (b + 2 * s) X fun x => ht (u.1.mulVec x) ≤ η * U := fun b => by
    by_contra h1
    exact hc ⟨b + 2 * s, fun K _ _ Φ X Y U a1 a2 a3 polynomial_rings_le_lem_1128 => by_contra fun h2 =>
      h1 ⟨K, _, inferInstance, Φ, X, Y, U, a1, a2, a3, polynomial_rings_le_lem_1128, fun u hu => h2 ⟨u, hu⟩⟩⟩
  choose K h_step_hyp_48996 iN Φ S Y U a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using ex
  choose K' ι m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 using fun b => finrank_iff_lem_8 (K b)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ c n b : ℕ, c ≤ b → n ≤ b → n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + discrLogAbsDef_2 (K b))) ≤ U b ∧ n ≤ U b :=
    fun c n b h1 h2 => by
    have d1 : (1 : ℝ) ≤ finrank ℚ (K b) := Nat.one_le_cast.2 finrank_pos
    have convexMeasureDef_642 : 0 ≤ discrLogAbsDef_2 (K b) := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _))
    have k : n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + discrLogAbsDef_2 (K b))) ≤ U b := by
      refine le_trans ?_ (a1 b)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (by omega)) (pow_le_pow_right₀ d1 (by omega))
        (by positivity) (by positivity)) (by linarith)
    exact ⟨k, (le_mul_of_one_le_right n.cast_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d1) (by linarith))).trans k⟩
  have ge : ∀ n : ℕ, ∀ᶠ b in (hyperfilter ℕ : Filter ℕ), n ≤ b := fun n =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  let σ : CoreArithmeticNs3364 := ⟨ℕ, hyperfilter ℕ, U, (tendsto_atTop_mono (fun b => (matrix_linear_mem_of_mvpoly_poly_lem_134 0 b b b.zero_le le_rfl).2)
    tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop⟩
  let F : AlgClosureLoc10 := ⟨σ, K', fun c => by
    by_contra l
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l ENNReal.one_ne_top
    have := σ.artin_galois_le_lem_10 (f := fun i => (finrank ℚ (K' i).F : ℝ) ^ c * (1 + discrLogAbsDef_2 (K' i).F)) (g := σ.J) (C := 0)
      n.cast_nonneg zero_le_one (((ge c).and (ge n)).mono fun b hb => by
        rw [log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, one_mul, add_zero]; exact (matrix_linear_mem_of_mvpoly_poly_lem_134 c n b hb.1 hb.2).1)
    rw [σ.artin_galois_eventually_lem_118, ofReal_one, mul_one, ofReal_natCast] at this
    exact hn.not_ge this⟩
  obtain ⟨E₀, hE⟩ := F.val_iff_lem_32
  let ρ : (ℕ → ArtinGaloisStruct462) →+* σ.Q := Germ.coeRingHom (σ.U : Filter ℕ)
  let ι' : (∀ b, K b) →+* ℕ → ArtinGaloisStruct462 := Pi.ringHom fun b => (ι b).comp (Pi.evalRingHom K b)
  let π : (∀ b, K b) →+* σ.Q := ρ.comp ι'
  have r1 : ∀ x, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), σ.rep (π x) i = ι i (x i) := fun x => σ.artin_galois_iff_lem_880 (ι' x)
  have r2 : ∀ x, π x ≠ 0 ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x i ≠ 0 := fun x =>
    (not_congr (Germ.coe_eq (f := ι' x) (g := 0))).trans (Ultrafilter.eventually_not.symm.trans
      (eventually_congr (.of_forall fun i => map_ne_zero (ι i))))
  have matrix_linear_le_lem_238 : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b), σ.artinGaloisDef_1432 (fun j => π (x j)) = σ.convexMeasureDef_2 fun i => logHeightFinrankDef_2 fun j => x j i :=
    fun x => σ.artin_galois_eventually_lem_74 ((eventually_all.2 fun j => r1 (x j)).mono fun i h => by rw [_root_.funext h, val_fld_1812])
  have matrix_linear_le_lem_1950 : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b) (p q : ℝ), 0 ≤ p →
      (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), logHeightFinrankDef_2 (fun j => x j i) ≤ p * U i + q) →
      σ.artinGaloisDef_1432 (fun j => π (x j)) ≤ ENNReal.ofReal p := fun x p q p0 h => by
    have := σ.artin_galois_le_lem_10 (f := fun i => logHeightFinrankDef_2 fun j => x j i) (g := σ.J) zero_le_one p0 (h.mono fun i h => (one_mul _).trans_le h)
    rwa [σ.artin_galois_eventually_lem_118, ofReal_one, one_mul, mul_one, ← matrix_linear_le_lem_238] at this
  have val_fld_864 : ∀ (x : ∀ b, K b) (p q : ℝ), 0 ≤ p → (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), logHeightFinrankDef_2 ![1, x i] ≤ p * U i + q) →
      F.ArtinGaloisNs846 (π x) := fun x p q p0 h => ⟨(r1 x).mono fun i e => (m1 i _).2 ⟨_, e.symm⟩, by
    have := matrix_linear_le_lem_1950 ![1, x] p q p0 (h.mono fun i h => le_trans (le_of_eq (congrArg logHeightFinrankDef_2 (by funext j; fin_cases j <;> rfl))) h)
    refine ne_top_of_le_ne_top ofReal_ne_top (le_trans (le_of_eq (congrArg σ.artinGaloisDef_1432 ?_)) this)
    funext j
    fin_cases j
    exacts [π.map_one.symm, rfl]⟩
  have prop_fld_2136 : ∀ a, F.ArtinGaloisNs846 a → ∃ x, π x = a := fun a ha => by
    have : ∀ i, ∃ y, σ.rep a i ∈ (K' i).F → ι i y = σ.rep a i := fun i => by
      by_cases h : σ.rep a i ∈ (K' i).F
      exacts [((m1 i _).1 h).imp fun _ e _ => e, ⟨0, fun h' => absurd h' h⟩]
    choose x hx using this
    exact ⟨x, (Germ.coe_eq.2 (ha.1.mono hx)).trans (σ.artin_galois_eventually_lem_144 a)⟩
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Fin (ν + 1) → A) (P : MvPolynomial (Fin (ν + 1)) A),
      eval (fun a => f (x a)) (MvPolynomial.map f P) = f (eval x P) := fun f x P => by
    rw [eval_map, eval₂_comp]; rfl
  choose c r c0 c1 c2 using fun b => sum_exists_lem_216 (Φ b) (by simpa using (matrix_linear_mem_of_mvpoly_poly_lem_134 0 0 b b.zero_le b.zero_le).2)
    (fun h => polynomial_rings_le_lem_1056 b 1 (h.mono (Nat.le_add_left _ _) le_rfl fun _ _ h => h.elim)) (a2 b) (a3 b) (polynomial_rings_le_lem_1128 b)
  let P : Fin (ν + 1) → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun a =>
    ∑ μ, C (fun b => c b (a, μ)) * MvPolynomial.map (algebraMap ℚ _) (mvpolyPolySumDef_62 ℚ ν s μ)
  have p1 : ∀ a i, MvPolynomial.map (Pi.evalRingHom K i) (P a) = C (r i) * (Φ i).F a := fun a i => by
    rw [← c1, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, map_C, MvPolynomial.map_map, mvpoly_poly_sum_exists_lem_6]; rfl
  refine ⟨⟨F, fun a => MvPolynomial.map π (P a), fun a => IsHomogeneous.map
    (IsHomogeneous.sum _ _ _ fun μ _ => ((abelian_heights_eq_lem_2062 μ).map _).C_mul _) _, fun x hx => ?_, fun a α => ?_,
    fun E IsSumEqPred54 h_step_hyp_43428 u hu u0 => ?_⟩⟩
  · have h1 : ∀ a, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), eval₂Hom (ι i) (fun j => σ.rep (x j) i) ((Φ i).F a) = 0 := fun a => by
      have h2 := ev ρ (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))
      rw [MvPolynomial.map_map, show (fun j => ρ (σ.rep (x j))) = x from _root_.funext fun j => σ.artin_galois_eventually_lem_144 _] at h2
      refine (Germ.coe_eq.1 (h2.symm.trans (hx a))).mono fun i h3 => ?_
      have h4 := (ev (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))).trans h3
      rw [MvPolynomial.map_map, show (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i).comp ι' = (ι i).comp (Pi.evalRingHom K i) from rfl,
        ← MvPolynomial.map_map, p1, map_mul, map_mul, map_C, eval_C, eval_map] at h4
      exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 (c0 i))
    funext j
    obtain ⟨i, h2, h3⟩ := ((eventually_all.2 h1).and (σ.abs_iff_lem_24 (x j))).exists
    exact h3.1 ((eval₂Hom_X' _ _ j).symm.trans ((Φ i).polynomial_rings_eq_zero_of_mvpoly_poly_lem _ h2 j))
  · rw [← hE, coeff_map, coeff_sum, map_sum]
    refine sum_mem fun μ _ => ?_
    rw [coeff_C_mul, map_mul, coeff_map]
    refine mul_mem ((hE _).2 (val_fld_864 _ _ _ (by positivity) (.of_forall fun i => c2 i (a, μ)))) ?_
    rw [← RingHom.comp_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  choose l hl using fun a : E => prop_fld_2136 a (h_step_hyp_43428 a a.2)
  haveI : Countable E := IsSumEqPred54.to_subtype
  obtain ⟨en, abs_exists_lem_488⟩ := exists_surjective_nat (((Fin (ν + 1) →₀ ℕ) →₀ E) × ℕ)
  let G : ℕ → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun k =>
    homogeneousComponent (en k).2 (∑ α ∈ (en k).1.support, monomial α (l ((en k).1 α)))
  let v : Matrix (Fin (ν + 1)) (Fin (ν + 1)) (∀ b, K b) := Matrix.of fun a b => l ⟨u a b, hu a b⟩
  have v1 : π.mapMatrix v = u := Matrix.ext fun a b => hl _
  obtain ⟨x, hx⟩ := σ.prod_eq_lem_8 (X := ∀ b, ArtinGaloisStruct14 (K b) ν) (fun n i x => (x i ∈ S i ∧ x i 0 ≠ 0 ∧
      η * U i < ht (((Pi.evalRingHom K i).mapMatrix v).mulVec (x i))) ∧ ∀ k ∈ Finset.range n,
        MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 → eval (x i) (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0)
    (fun n n' i x le h => ⟨h.1, fun k hk => h.2 k (Finset.range_mono le hk)⟩) fun n => by
      filter_upwards [(r2 v.det).1 (by rw [π.map_det, v1]; exact u0),
        ge (1 + (Finset.range n).card * ∑ k ∈ Finset.range n, (en k).2)] with i h1 h2
      have matrix_linear_le_lem_2040 : MatrixLinearNs2764 1 (S i) fun x => x 0 ≠ 0 :=
        ⟨X 0, 1, X_ne_zero 0, isHomogeneous_X _ 0, le_rfl, fun x _ h => by rwa [eval_X] at h⟩
      have polynomial_rings_le_lem_1078 := MatrixLinearNs2764.all (X := S i) (k := ∑ k ∈ Finset.range n, (en k).2) (Finset.range n)
        (p := fun k x => MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 →
          eval x (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0) fun k hk => by
          by_cases h : MvPolynomial.map (Pi.evalRingHom K i) (G k) = 0
          · exact matrix_linear_eq_lem_10792 fun _ _ h' => absurd h h'
          · exact ⟨_, _, h, (homogeneousComponent_isHomogeneous _ _).map _,
              Finset.single_le_sum (f := fun k => (en k).2) (fun _ _ => Nat.zero_le _) hk, fun _ _ h' _ => h'⟩
      by_contra h3
      refine polynomial_rings_le_lem_1056 i (Matrix.GeneralLinearGroup.mkOfDetNeZero ((Pi.evalRingHom K i).mapMatrix v)
        (by rw [← RingHom.map_det]; exact h1)) ((matrix_linear_le_lem_2040.core_arithmetic_eq_lem_264 polynomial_rings_le_lem_1078).mono (h2.trans (Nat.le_add_right _ _)) le_rfl
          fun x h4 h5 => not_lt.1 fun core_arithmetic_eq_lem_23628 => h3 ⟨Pi.single i x, ?_⟩)
      rw [Pi.single_eq_same]
      exact ⟨⟨h4, h5.1, core_arithmetic_eq_lem_23628⟩, h5.2⟩
  let z : Fin (ν + 1) → ∀ b, K b := fun a i => ((x i i 0)⁻¹ • x i i) a
  have matrix_linear_mem_lem_1776 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), z 0 i = 1 ∧ logHeightFinrankDef_2 (fun a => z a i) ≤ 1 * U i + 0 := (hx 0).mono fun i h =>
    ⟨inv_mul_cancel₀ h.1.2.1, (log_height_eq_lem_22 _ (inv_ne_zero h.1.2.1)).trans_le (by
      rw [one_mul, add_zero]; exact (a3 i _ h.1.1).2)⟩
  have matrix_linear_ne_zero_lem_38 : ∀ (Q : MvPolynomial (Fin (ν + 1)) (∀ b, K b)) i, eval z Q i =
      eval ((x i i 0)⁻¹ • x i i) (MvPolynomial.map (Pi.evalRingHom K i) Q) := fun Q i => (ev (Pi.evalRingHom K i) z Q).symm
  refine ⟨fun a => π (z a), Germ.coe_eq.2 (matrix_linear_mem_lem_1776.mono fun i h => (congrArg (ι i) h.1).trans (map_one _)),
    fun a => val_fld_864 _ 1 0 zero_le_one (matrix_linear_mem_lem_1776.mono fun i h => le_trans (abelian_heights_exists_lem_170 fun j => .inr ?_) h.2), fun Q m witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 => ?_,
    (matrix_linear_le_lem_1950 z 1 0 zero_le_one (matrix_linear_mem_lem_1776.mono fun _ h => h.2)).trans_eq ofReal_one, ?_, ?_⟩
  · fin_cases j
    exacts [⟨0, .inl h.1.symm⟩, ⟨a, .inl rfl⟩]
  · obtain ⟨k, hk⟩ := abs_exists_lem_488 (⟨Q.support, fun α => ⟨_, core_arithmetic_exists_lem_182 α⟩, fun α => by simp [Subtype.ext_iff]⟩, m)
    have e : MvPolynomial.map π (G k) = Q := by
      ext α
      rw [coeff_map, coeff_homogeneousComponent, hk, coeff_sum]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h1 h2
      exacts [hl _, (map_zero π).trans (notMem_support_iff.1 h2).symm, (map_zero π).trans (witt_subspace_eq_lem_336.coeff_eq_zero h1).symm]
    by_contra q0
    obtain ⟨α, hα⟩ := ne_zero_iff.1 q0
    rw [← e, coeff_map] at hα
    rw [← e, ev] at matrix_linear_ne_zero_lem_334
    refine (r2 _).2 ?_ matrix_linear_ne_zero_lem_334
    filter_upwards [(r2 _).1 hα, hx (k + 1)] with i h1 h2
    rw [matrix_linear_ne_zero_lem_38, matrix_linear_eq_lem_136 ((homogeneousComponent_isHomogeneous _ _).map _)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2.1.2.1)) (h2.2 k (Finset.self_mem_range_succ k)
      (ne_zero_iff.2 ⟨α, by rwa [coeff_map]⟩))
  · simp only [ev]
    refine (matrix_linear_le_lem_1950 (fun a => eval z (P a)) 1 0 zero_le_one ((hx 0).mono fun i h => ?_)).trans_eq ofReal_one
    rw [show (fun a => eval z (P a) i) = (r i * (x i i 0)⁻¹ ^ s) • (Φ i).arithmeticAction (x i i) from _root_.funext fun a => by
      rw [matrix_linear_ne_zero_lem_38, p1, map_mul, eval_C, matrix_linear_eq_lem_136 ((Φ i).hom a), ← mul_assoc]; rfl,
      log_height_eq_lem_22 _ (mul_ne_zero (c0 i) (pow_ne_zero _ (inv_ne_zero h.1.2.1))), one_mul, add_zero]
    exact AbelianHeightsNs112.arithmeticAction (a2 i) (polynomial_rings_le_lem_1128 i) _ h.1.1
  · have := σ.artin_galois_le_lem_10 (f := σ.J) (g := fun i => logHeightFinrankDef_2 fun a => v.mulVec z a i) (C := 0) hη.le zero_le_one
      ((hx 0).mono fun i h => by
        rw [show (fun a => v.mulVec z a i) = (x i i 0)⁻¹ • ((Pi.evalRingHom K i).mapMatrix v).mulVec (x i i) from by
          rw [← Matrix.mulVec_smul]
          exact _root_.funext fun a => (Pi.evalRingHom K i).map_mulVec v z a,
          log_height_eq_lem_22 _ (inv_ne_zero h.1.2.1), one_mul, add_zero]
        exact h.1.2.2.le)
    rw [σ.artin_galois_eventually_lem_118, mul_one, ofReal_one, one_mul, ← matrix_linear_le_lem_238] at this
    refine this.trans_eq (congrArg σ.artinGaloisDef_1432 (_root_.funext fun a => ?_))
    rw [← v1]
    exact π.map_mulVec v z a


end
end PolynomialRingsNs2312.ContainsSpecialLinear
