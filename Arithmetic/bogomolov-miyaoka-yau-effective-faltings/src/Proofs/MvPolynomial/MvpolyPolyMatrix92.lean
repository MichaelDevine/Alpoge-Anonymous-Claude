module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq31
public import Proofs.Matrix.MatrixSubmoduleRingHomEq6
public import Proofs.Derivation.DerivationMvpolyPolyEq19
public import Proofs.MvPolynomial.MvpolyPolyRingHom49
public import Proofs.Polynomial.PolyRingHomCardEq
public import Proofs.MvPolynomial.MvpolyPolyIdealEq14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Galois.GaloisIntermediateFieldDerivationEq3
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomNeZero2
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.IntermediateField.IntermediateFieldSubalgebraFinset
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037


private theorem aux_lem_8610 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  exact ⟨H, h_step_8519, h_step_53716.mono h, h_step_39941⟩

private theorem aeval_of_mvpoly_lem_11 {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_eval_eq_of_mvpoly_lem_23 {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem aux_eq_lem_13203 {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [AuxNs2606.eq_of_ring_hom_lem_256]
  exact Function.iterate_fixed h c

private theorem of_alg_hom_lem_186 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : AuxNs2546 E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, ZeroMemClass.coe_zero]
    exact hp
  rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem aux_lem_29187 {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, aux_sym_3171, -⟩ := AuxNs4688.aux_lem_5432 (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have h_step_5858 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 h_step_5858.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [h_step_5858.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := aux_sym_3171 x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem card_ne_zero_of_mvpoly_matrix_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_8240 : matrixSubmoduleRingHomDef_2 G) (S : AuxNs1802)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (aux_sym_7894 : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, aux_sym_9536 m (fun t : T' => W t) (W i))
    (hspec : AuxNs2546 S.E W aux_sym_7894)
    (h_step_7366 : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval W h ≠ 0 → aeval aux_sym_7894 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, aux_sym_7894 (b j) = σ (aux_sym_7894 (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (h_step_16659 : Fin q → N) (h_step_36868 : ∀ t, e t ∈ V)
    (h_step_42657 : ∀ t t', e t (h_step_16659 t') = if t = t' then 1 else 0) (h_step_26873 : ∀ v ∈ V, v = ∑ t, v (h_step_16659 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, aux_sym_388 (G^[20] m) A ∧ aux_sym_388 (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (h_step_22518 : Fin (S.r + 1) → ι) (h_step_42550 : S.G.AuxStruct13 Ω₁) (h_step_55213 : h_step_42550.AuxNs346 fun l => W (h_step_22518 l)) {o : Fin (S.r + 1)}
    (h_step_565 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.AuxStruct13 Ω₁) (h_step_38679 : Q₀.AuxNs346 h_step_565) (h_step_25532 : S.ω.auxDef_5983 o h_step_565)
    (H : AddSubgroup (S.G.AuxStruct13 S.E)) (h_step_47954 : S.aux_sym_2671 (h_step_42550 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (h_step_7201 : AlgebraicIndependent ℚ fun t : T₀ => W (h_step_22518 t)) {g : ℕ} (hgm : g ≤ m)
    (h_step_15757 : ∀ l, aux_sym_9536 g (fun t : T₀ => W (h_step_22518 t)) (h_step_565 l))
    (h_step_19592 : ∀ l, IsAlgebraic (gen fun aux_sym_1530 : Fin q × N => e aux_sym_1530.1 aux_sym_1530.2) (h_step_565 l)) (x : S.G.AuxStruct13 S.E)
    (hx : x.AuxNs346 fun l => aux_sym_7894 (h_step_22518 l)) :
    ∃ (aux_sym_2079 : S.G.AuxStruct13 S.E) (M : ℕ), x - aux_sym_2079 ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.aux_sym_47 σ ^ M) aux_sym_2079 = aux_sym_2079 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let h_step_18752 := A
  choose A B h_step_51502 h_step_16121 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun aux_sym_1530 => e aux_sym_1530.1 aux_sym_1530.2
  have h_step_44249 : ∀ aux_sym_1530, aux_sym_9536 (G^[21] m) y (Z aux_sym_1530) := by
    intro aux_sym_1530
    have h := AuxNs1802.aux_lem_29283 h_step_50180 hind (W ∘ a) (fun j => aux_lem_8610 (hG.aux_sym_582 20 m) (hsize (a j)))
      (h_step_51502 aux_sym_1530.1 aux_sym_1530.2) (h_step_16121 aux_sym_1530.1 aux_sym_1530.2) (hB0 aux_sym_1530.1 aux_sym_1530.2)
    have he : Z aux_sym_1530 = aeval (W ∘ a) (A aux_sym_1530.1 aux_sym_1530.2) / aeval (W ∘ a) (B aux_sym_1530.1 aux_sym_1530.2) :=
      eq_div_of_mul_eq (hB0 aux_sym_1530.1 aux_sym_1530.2) (by rw [mul_comm]; exact hAB aux_sym_1530.1 aux_sym_1530.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have h_step_32854 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have h_step_3863 : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have h_step_12795 : ∀ l, aux_sym_9536 (G^[21] m) y (h_step_565 l) := by
    intro l
    have h := aux_lem_19073 hG hT y hind (fun t : T₀ => W (h_step_22518 t)) h_step_7201 (m := 2 * m) (by omega)
      (fun t => aux_lem_8610 (by omega) (hsize (h_step_22518 t))) (h_step_565 l) (h_step_15757 l)
    refine aux_lem_8610 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.aux_sym_266 (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.aux_le_lem_9759 4 h2).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  obtain ⟨t, htcard, aux_sym_3171⟩ := aux_lem_29187 y Z fun aux_sym_1530 =>
    AuxNs2489.aux_sym_6781 (E := ℚ) hind (h_step_44249 aux_sym_1530)
  have h_step_7816 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.aux_sym_117 m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.aux_sym_266 h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.aux_sym_3857 (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 h_step_51560 hRb h_step_54679 h_step_24044 using fun l => mvpoly_poly_ne_zero_of_card_lem_2 hT (κ := t) y hind (G^[21] m) h_step_7816
    (fun s : t => Z s) (fun s => h_step_44249 s) (h_step_565 l) (h_step_12795 l) (aux_sym_3171 (h_step_565 l) (h_step_19592 l))
  have h_step_42629 : ∀ p : MvPolynomial κ ℤ, aeval (aux_sym_7894 ∘ b) p = σ (aeval (aux_sym_7894 ∘ a) p) := fun p => by
    rw [aeval_of_mvpoly_lem_11 σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [aeval_of_mvpoly_lem_11 s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have h_step_37978 : ∀ t i, aeval (aux_sym_7894 ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact h_step_7366 _ (((h_step_16121 t i).rename a).mono (hG.aux_sym_3857 (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun aux_sym_1530 => rename a (A aux_sym_1530.1 aux_sym_1530.2)) fun aux_sym_1530 => rename b (A aux_sym_1530.1 aux_sym_1530.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun aux_sym_1530 => rename a (B aux_sym_1530.1 aux_sym_1530.2)) fun aux_sym_1530 => rename b (B aux_sym_1530.1 aux_sym_1530.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun aux_sym_1530 => s (Z aux_sym_1530)
  have hb : ∀ j, aeval aux_sym_7894 (b' j) ≠ 0 := by
    rintro (aux_sym_1530 | aux_sym_1530)
    · change aeval aux_sym_7894 (rename a _) ≠ 0
      rw [aeval_rename]
      exact h_step_37978 _ _
    · change aeval aux_sym_7894 (rename b _) ≠ 0
      rw [aeval_rename, h_step_42629]
      exact (map_ne_zero σ).2 (h_step_37978 _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (aux_sym_1530 | aux_sym_1530)
    · change aeval W (rename a _) * e aux_sym_1530.1 aux_sym_1530.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e aux_sym_1530.1 aux_sym_1530.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have h_step_5881 : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have h_step_45669 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have h_step_41701 : G^[20] m ≤ G^[22] m := hG.aux_sym_3857 (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (h_step_32854.trans (hG.aux_sym_582 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [h_step_45669]
      exact hG.aux_sym_266 h_step_41701 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.aux_sym_266 h1 hc
    exact (hG.aux_le_lem_6 h2).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  have h_step_41003 : ∀ l, aeval (fun s : t => aeval aux_sym_7894 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval aux_sym_7894 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    AuxNs5908.aeval_ne_zero_of_mvpoly_card_lem hG hMb W aux_sym_7894 h_step_7366 _ _
      (fun s => ⟨(h_step_51502 _ _).rename a, (h_step_16121 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (h_step_24044 l)
  have hlead : ∀ l, aeval (fun j => aeval aux_sym_7894 (a' j) / aeval aux_sym_7894 (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [h_step_5881, aeval_rename]
    exact h_step_41003 l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (h_step_565 l) = 0 := fun l => by
    rw [aeval_eval_eq_of_mvpoly_lem_23]
    exact h_step_54679 l
  obtain ⟨A', φ, h_step_40153, h_step_3140, h_step_19991, h_step_28984, hφw, h_step_4402⟩ :=
    AuxNs5908.aux_lem_29186 (E := S.E) W aux_sym_7894 hspec a' b' w hb hw h_step_565 R' hR' hlead
  have h_step_50237 : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, h_step_14654⟩ := AuxNs2606.ne_zero_of_alg_hom_lem_2 σ z
    exact ⟨j, hj, by rw [AuxNs2606.eq_of_ring_hom_lem_256]; exact h_step_14654⟩
  have aux_sym_1515 : ∀ aux_sym_1530, φ ⟨Z aux_sym_1530, h_step_3140 (Sum.inl aux_sym_1530)⟩ =
      aeval (aux_sym_7894 ∘ a) (A aux_sym_1530.1 aux_sym_1530.2) / aeval (aux_sym_7894 ∘ a) (B aux_sym_1530.1 aux_sym_1530.2) := fun aux_sym_1530 => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl aux_sym_1530)
  have h_step_11377 : ∀ aux_sym_1530, φ ⟨s (Z aux_sym_1530), h_step_3140 (Sum.inr aux_sym_1530)⟩ = σ (φ ⟨Z aux_sym_1530, h_step_3140 (Sum.inl aux_sym_1530)⟩) := fun aux_sym_1530 => by
    rw [aux_sym_1515, map_div₀, ← h_step_42629, ← h_step_42629, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr aux_sym_1530)
  have hfix : ∀ aux_sym_1530, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z aux_sym_1530, h_step_3140 (Sum.inl aux_sym_1530)⟩) =
      φ ⟨Z aux_sym_1530, h_step_3140 (Sum.inl aux_sym_1530)⟩ := fun aux_sym_1530 => by
    exact card_eq_of_matrix_submodule_lem h_step_8240 σ.toRingEquiv h_step_50237 s h_step_18752 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e h_step_16659
      h_step_36868 h_step_42657 h_step_26873 (fun t i => h_step_3140 (Sum.inl (t, i))) (fun t i => h_step_3140 (Sum.inr (t, i))) (fun t i => h_step_11377 (t, i))
      aux_sym_1530.1 aux_sym_1530.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, h_step_3140 (Sum.inl s)⟩
  have h_step_40957 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨h_step_565 l, h_step_19991 l⟩) = φ ⟨h_step_565 l, h_step_19991 l⟩ := by
    intro l
    set aux_sym_3505 := (R l).map (aeval c).toRingHom with h_step_24145
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval aux_sym_7894 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval aux_sym_7894 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact h_step_41003 l
    have h_step_35566 : aux_sym_3505 ≠ 0 := fun h => hlc (by
      have h' : aux_sym_3505.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have aux_sym_5102 : aux_sym_3505.IsRoot (φ ⟨h_step_565 l, h_step_19991 l⟩) := by
      have h := h_step_4402 l
      rw [aeval_eval_eq_of_mvpoly_lem_23] at h
      rw [Polynomial.IsRoot, h_step_24145, Polynomial.eval_map]
      exact h
    have h_step_36023 : ∀ k, (σ.toRingEquiv ^ J) (aux_sym_3505.coeff k) = aux_sym_3505.coeff k := fun k => by
      rw [h_step_24145, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [aeval_of_mvpoly_lem_11]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := poly_eq_of_ring_hom_coeff_lem (σ.toRingEquiv ^ J) aux_sym_3505 h_step_35566 h_step_36023 aux_sym_5102
    have hd : aux_sym_3505.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((h_step_51560 l).trans ?_)
      exact (hG.aux_le_lem_6 (le_refl (G^[21] m))).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact aux_eq_lem_13203 _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨h_step_565 l, h_step_19991 l⟩
  have hξ : S.ω.auxDef_5983 o ξ := aux_lem_5089 S h_step_25532 (of_alg_hom_lem_186 A' φ h_step_565 h_step_19991)
  obtain ⟨aux_sym_2079, h_step_23629⟩ : ∃ P : S.G.AuxStruct13 S.E, P.AuxNs346 ξ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.aux_sym_47 σ ^ (J * F)) aux_sym_2079 = aux_sym_2079 := by
    rw [aux_lem_631]
    have h := of_alg_hom_lem_151 S (σ ^ (J * F)) h_step_23629
    have h_step_44027 : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := h_step_40957 l
      rw [AuxNs2606.eq_of_ring_hom_lem_256] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [h_step_44027] at h
    exact AuxNs3590.AuxStruct13.AuxNs346.ext h h_step_23629
  obtain ⟨aux_sym_8064, h_step_34109, -⟩ := AuxNs1802.aux_lem_8981 S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (h_step_42550, x) ∈ aux_sym_8064 := by
    refine (h_step_34109 _ _).2 ⟨fun l => ⟨W (h_step_22518 l), h_step_40153 (h_step_22518 l)⟩, h_step_55213, ?_⟩
    have hXs : (fun l => φ ⟨W (h_step_22518 l), h_step_40153 (h_step_22518 l)⟩) = fun l => aux_sym_7894 (h_step_22518 l) := funext fun l => h_step_28984 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, aux_sym_2079) ∈ aux_sym_8064 := (h_step_34109 _ _).2 ⟨fun l => ⟨h_step_565 l, h_step_19991 l⟩, h_step_38679, h_step_23629⟩
  have h3 : (h_step_42550 - Q₀, x - aux_sym_2079) ∈ aux_sym_8064 := aux_sym_8064.sub_mem h1 h2
  obtain ⟨z, aux_sym_10234, hz2⟩ := (h_step_34109 _ _).1 h3
  have aux_sym_2720 := AuxNs3590.AuxStruct13.aux_sym_1130 (E := S.E) A'.val Subtype.val_injective φ z aux_sym_10234 hz2
  have hmem : x - aux_sym_2079 ∈ H := by
    rw [← SetLike.mem_coe, ← h_step_47954]
    exact aux_sym_2720
  exact ⟨aux_sym_2079, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end AuxNs3019.AuxNs3294.AuxNs4625
