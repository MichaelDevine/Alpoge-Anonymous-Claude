module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly70
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_23777 {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    aux_sym_9536 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (mvpoly_lem_226 _).aux_sym_60 (mvpoly_lem_66 c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem aux_sym_8037 {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem aux_lem_44 {G : ℕ → ℕ} (hG : AuxNs32.auxDef_230 G) (hG' : aux_sym_8606 G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, aux_sym_9536 m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, aux_sym_9536 (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra aux_sym_6778
    have h_step_35346 : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h_step_35346⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((mvpoly_lem_226 _).aux_sym_60 (mvpoly_lem_226 _)).mono (hG'.aux_le_lem_2123 m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem aux_lem_11435 (S : AuxNs1802) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have h_step_33993 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, h_step_19176⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (K := gen u) h_step_33993
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [aux_sym_6589]
    have h := hD ⟨u t', hF t'⟩
    rw [h_step_19176] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [aux_sym_6589]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem sum_eq_lem_245 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem sum_eq_lem_664 (S : AuxNs1802) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (AuxStruct54 : T₀ → Derivation S.E Ω₁ Ω₁) (h_step_21322 : ∀ t t' : T₀, AuxStruct54 t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * AuxStruct54 t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 ((D - ∑ t : T₀, D (u t) • AuxStruct54 t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_eq_lem_245, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_eq_lem_245, sub_eq_zero]
    simp [h_step_21322]

private theorem mvpoly_aeval_eq_of_alg_hom_lem_3 (S : AuxNs1802) {g : ℕ} {θ : S.k} (hc : ∀ a b l, AuxNs302 g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (h_step_39204 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (h_step_3085 : κ)
    (h_step_29051 : u h_step_3085 = algebraMap S.k Ω₁ θ) {p : ℕ} (h_step_4183 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, aux_sym_388 (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (h_step_4183 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq h_step_12378 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl h_step_3085) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (h_step_4183 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, aux_sym_388 (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (h_step_4183 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := aux_sym_388.aux_sym_39 Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (mvpoly_lem_226 _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (mvpoly_lem_226 _).mul this
    have := aux_sym_388.aux_sym_39 Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← h_step_12378 a o l, AuxNs4389.aeval_eq_of_mvpoly_alg_hom_lem_7 θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, h_step_29051])]
    rfl

theorem derivation_mvpoly_ne_zero_of_alg_hom_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, aux_sym_9536 m y (u j)) (h_step_3085 : κ) (h_step_29051 : u h_step_3085 = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (h_step_4183 : Fin p → Fin S.ω.g → κ)
    (h_step_5314 : ∀ b a, u (h_step_4183 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (aux_sym_3628 : Fin n → S.G.AuxStruct13 Ω₁) (aux_sym_2944 : Fin n → Fin (S.r + 1) → κ)
    (h_step_26073 : ∀ i, (aux_sym_3628 i).AuxNs346 fun l => u (aux_sym_2944 i l)) (ho : ∀ i, S.ω.auxDef_5983 o fun l => u (aux_sym_2944 i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (h_step_16659 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a)) ∧
      (∀ t t', e t (h_step_16659 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a), v = ∑ t, v (h_step_16659 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, aux_sym_388 (G^[20] m) A ∧ aux_sym_388 (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, h_step_50180, h_step_29959, -, h_step_20468, -, -, h_step_10585, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, aux_sym_2965⟩ := aux_lem_44 h_step_29959 hG u hy hcard hsize
  choose AuxStruct54 h_step_21322 h_step_14629 using aux_lem_11435 S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : AuxNs1828 := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a
  have h_step_1308 : ∀ D ib, vec D ib = ∑ a, u (h_step_4183 ib.2 a) *
      ∑ l, aeval (fun l => u (aux_sym_2944 ib.1 l)) (S.ω.c a o l) * D (u (aux_sym_2944 ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AuxNs3388.AuxNs5888.eq_of_derivation_lem_555 S (h_step_26073 ib.1) (ho ib.1) D a, Algebra.smul_def, h_step_5314]
    rfl
  have h_step_50466 : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (AuxStruct54 t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, h_step_1308]
    simp only [Pi.smul_apply, smul_eq_mul, h_step_1308]
    calc ∑ a, u (h_step_4183 ib.2 a) * ∑ l, aeval (fun l => u (aux_sym_2944 ib.1 l)) (S.ω.c a o l) * D (u (aux_sym_2944 ib.1 l))
        = ∑ a, u (h_step_4183 ib.2 a) * ∑ l, aeval (fun l => u (aux_sym_2944 ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * AuxStruct54 t (u (aux_sym_2944 ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [sum_eq_lem_664 S u halg AuxStruct54 h_step_21322 D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_26873 : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (AuxStruct54 t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨AuxStruct54 t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [h_step_50466 D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have h_step_25411 : ∀ j, aux_sym_9536 (G (G m)) B.y (u j) := fun j => (aux_sym_2965 j).mono (hG.aux_sym_117 _).le
  have h_step_52361 : ∀ (t : T₀) j, aux_sym_9536 (G (G m)) B.y (AuxStruct54 t (u j)) := by
    intro t j
    refine h_step_10585 B (G m) ((AuxStruct54 t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.aux_sym_582 1 m), hT₀.trans (hG.aux_sym_582 1 m),
      fun s => ?_⟩ (aux_sym_2965 j)
    have h2 : 2 ≤ G m := (hG.aux_le_lem_2123 m).trans' (by omega)
    change aux_sym_9536 (G m) B.y (AuxStruct54 t (u s))
    rw [h_step_21322]
    split_ifs
    · exact (by simpa using aux_lem_23777 B.y 1 (by norm_num) : aux_sym_9536 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using aux_lem_23777 B.y 0 (by norm_num) : aux_sym_9536 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (AuxStruct54 t) ib ∈ gen u ∧ aux_sym_9536 (G^[3] m) B.y (vec (AuxStruct54 t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := mvpoly_aeval_eq_of_alg_hom_lem_3 S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u h_step_3085 h_step_29051 h_step_4183 o
      (aux_sym_2944 ib.1) ib.2
    have hx : vec (AuxStruct54 t) ib = aeval (Sum.elim u fun j => AuxStruct54 t (u j)) P := (h_step_1308 (AuxStruct54 t) ib).trans (hPe fun j => AuxStruct54 t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ aux_sym_8037 _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact h_step_14629 t _ (hmem j)
    · have hPb : aux_sym_388 (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.aux_sym_117 _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (h_step_50180 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => AuxStruct54 t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, aux_sym_413 _, by simp, by simp⟩
      rcases i with j | j
      · exact h_step_25411 j
      · exact h_step_52361 t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (AuxStruct54 t) (e' k)
  obtain ⟨q, e, σ, he, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, aux_sym_2136⟩ := AuxNs3388.sum_eq_of_intermediate_field_submodule_lem hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.aux_sym_582 3 m)) (fun t k => hW t (e' k)) e σ he hδ aux_sym_2720
  let aux_sym_4950 : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let aux_sym_929 : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have h_step_16382 : (Submodule.span Ω₁ (Set.range W)).map aux_sym_4950 = Submodule.span Ω₁ (Set.range vec) := by
    rw [h_step_26873, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [aux_sym_4950, W, LinearMap.funLeft_apply]
  have h_step_51123 : (Submodule.span Ω₁ (Set.range vec)).map aux_sym_929 = Submodule.span Ω₁ (Set.range W) := by
    rw [h_step_26873, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => aux_sym_4950 (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v aux_sym_6589 => ?_, fun s ib => ?_⟩
  · rw [← h_step_16382]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [aux_sym_4950, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : aux_sym_929 v ∈ Submodule.span Ω₁ (Set.range W) := h_step_51123 ▸ Submodule.mem_map_of_mem aux_sym_6589
    funext ib
    have := congrFun (aux_sym_2720 _ hv') (e'.symm ib)
    simpa [aux_sym_929, aux_sym_4950, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := aux_sym_2136 s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := h_step_20468 B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.aux_sym_582 _ m), (Nat.le_of_add_right_le hcard).trans (hG.aux_sym_582 _ m),
        fun j => (aux_sym_2965 j).mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.aux_sym_3857 (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end AuxNs3019.AuxNs3294.AuxNs4625
