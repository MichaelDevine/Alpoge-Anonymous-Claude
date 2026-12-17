module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq46
public import Proofs.General.AuxLeLemmas21
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4688
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3590

variable (S : AuxNs1802) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def intermediateFieldAlgHomDef_21 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem aux_iff_lem_1607 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ intermediateFieldAlgHomDef_21 S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem intermediate_field_lem_3 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (aux_sym_6589 : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (aux_sym_6589.option_iff_transcendental x).2 hx
  have h2 := (AuxNs1802.aux_iff_lem_1309 S (L := Ω) _).2 h1
  exact ((((AuxNs1802.aux_iff_lem_1309 S (L := Ω) v).2 aux_sym_6589).option_iff_transcendental x).1 h2) h

theorem aux_sym_5402 {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem aeval_eq_of_ring_hom_lem_3 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 f.toIntAlgHom x p).symm

theorem mvpoly_poly_eq_lem_69 {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aux_lem_31119 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_15831 : AuxNs3687 G) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) (δ : S.G.AuxStruct13 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.AuxNs3565 g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (aux_sym_10735 : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 aux_sym_10735) (hxo : aux_sym_10735 h_step_41578 = 1)
    (h_step_7928 : AuxNs2546 S.E ζ aux_sym_10735) (h_step_48369 : AuxNs2546 S.E aux_sym_10735 ζ) (h_step_55072 : t ⊆ T₀)
    (h_step_41242 : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => aux_sym_10735 s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.AuxStruct13 C)
      (aux_sym_5653 : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.AuxNs346 aux_sym_5653 ∧ aux_sym_5653 h_step_41578 = 1 ∧ (∀ l, AuxNs4315 (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval aux_sym_10735).toRingHom (algebraMap C Ω (aux_sym_5653 l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (aux_sym_5653 '' ↑(T₀ \ t))) (aux_sym_5653 l)) ∧
      δ.AuxNs3351 S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := aux_sym_5944.1
  have h_step_4945 := aux_sym_5944.2.1
  have h_step_12450 := aux_sym_5944.2.2.1
  have hbc := hδ.1
  have h_step_29025 := hδ.2.1
  have h_step_47391 : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H h_step_8519 h_step_53716 h_step_21811 using aux_sym_5944.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have h_step_41003 : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => h_step_8519 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have h_step_10383 : ∀ l, aux_sym_388 g (lead l) := fun l => (h_step_53716 l).coeff_of_mvpoly_option_lem_3 _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have h_step_22330 : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := aeval_ne_zero_of_mvpoly_lem_10 h_step_12450 (h_step_41003 l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => aux_sym_10735 s
  have hxi : AlgebraicIndependent S.E u₀ := h_step_41242.comp Sum.inl Sum.inl_injective
  have h_step_26216 : AlgebraicIndependent ℚ u₀ := (AuxNs1802.aux_iff_lem_1309 S u₀).1 hxi
  have hxs : ∀ l, aux_sym_9536 g u₀ (aux_sym_10735 l) := fun l => by
    refine ⟨H l, h_step_8519 l, h_step_53716 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_step_7928 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_step_21811 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e aux_sym_10735] at h1
    exact h1
  let aux_sym_2554 : IntermediateField S.E Ω := intermediateFieldAlgHomDef_21 S u₀
  haveI aux_sym_7198 : IsScalarTower S.k aux_sym_2554 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, aux_sym_10735 l ∈ aux_sym_2554 := fun l => (aux_iff_lem_1607 S u₀ _).2 (aux_sym_6781 h_step_26216 (hxs l))
  let u : T₀ → aux_sym_2554 := fun s => ⟨aux_sym_10735 s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have h_step_6599 : AlgebraicIndependent ℚ y := (AuxNs1802.aux_iff_lem_1309 S y).1 hyi
  obtain ⟨h_step_22281, aux_sym_6682, aux_sym_10903, h_step_50176⟩ := of_alg_hom_finset_lem_3 S hG hT hS Z h_step_41578 ζ T₀ aux_sym_5944 δ o b T hδ i₀ i₁ aux_sym_10735 hxh hxo h_step_6599
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap aux_sym_2554 Ω (u s)) tt
  have h_step_41411 : AlgebraicIndependent ℚ v := (AuxNs1802.aux_iff_lem_1309 S v).1 h_step_41242
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have h_step_13241 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.aux_le_lem_4309 g
    have h2 := hG.aux_sym_582 2 g
    have := hG.aux_sym_351 (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, aux_sym_9536 (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact aux_sym_10903 s
    · exact h_step_22281 s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact aux_sym_5402 (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have aux_sym_2965 : ∀ j, aux_sym_9536 (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact of_intermediate_field_card_lem hT.1.2.2.1 h_step_6599 hσ hτ hvs (h_step_22281 l) (intermediate_field_lem_3 S h_step_41411 (hwa (.inl l)))
    · exact of_intermediate_field_card_lem hT.1.2.2.1 h_step_6599 hσ hτ hvs (aux_sym_6682 l) (intermediate_field_lem_3 S h_step_41411 (hwa (.inr (.inl l))))
    · exact of_intermediate_field_card_lem hT.1.2.2.1 h_step_6599 hσ hτ hvs (h_step_50176 (lead l) (h_step_10383 l) (h_step_22330 l))
        (intermediate_field_lem_3 S h_step_41411 (hwa (.inr (.inr l))))
  have h_step_12753 : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.aux_sym_117 (G^[4] g)
    omega
  have h_step_38448 : ∀ z, z ∈ (algebraMap aux_sym_2554 Ω).range ↔ IsAlgebraic (gen fun i => algebraMap aux_sym_2554 Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (aux_iff_lem_1607 S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (aux_iff_lem_1607 S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, h_step_13811, h_step_27836⟩ := h_step_15831 (G (G^[4] g)) Ω aux_sym_2554 T₀ t _ u tt w h_step_12753 h_step_41411 h_step_38448 aux_sym_2965
  obtain ⟨c, hcle, hc0⟩ := eval_ne_zero_lem_2 ha0
  obtain ⟨w', h_step_8428, hspec⟩ := h_step_27836 (G (G (G^[4] g))) c (hG.aux_sym_117 _).le (fun i => (hcle i).trans h_step_13811) hc0
  let aux_sym_8248 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let h_step_1969 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap aux_sym_2554 Ω (Sum.elim (fun i => (c i : aux_sym_2554)) w' j)
  have h_step_26869 : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) aux_sym_2554, aeval aux_sym_8248 q = 0 → aeval h_step_1969 q = 0 := by
    intro q hq
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom aux_sym_2554 aux_sym_2554 Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := aux_sym_2554) aux_sym_8248 h_step_1969 h_step_26869
  let A : Subalgebra aux_sym_2554 Ω :=
    (aeval aux_sym_8248 : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) aux_sym_2554 →ₐ[aux_sym_2554] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨aux_sym_8248 j, X j, aeval_X aux_sym_8248 j⟩
  let h_step_38355 : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let h_step_9124 : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have h_step_36107 : Function.Injective h_step_38355 := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_6212 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let aux_sym_8738 : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let aux_sym_5653 : Fin (S.r + 1) → aux_sym_2554 := fun l => w' (.inl l)
  have h_step_18826 : ∀ l, φ (h_step_6212 l) = algebraMap aux_sym_2554 Ω (aux_sym_5653 l) := fun l => hφ _
  have h_step_8811 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (h_step_9124.restrictScalars S.k) e p).symm
  have h_step_15494 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (h_step_38355.restrictScalars S.k) e p).symm
  have h_step_52930 : ∀ i, aeval h_step_6212 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_step_15494]
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have h_step_39271 : ∀ i, aeval aux_sym_8738 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_step_15494]
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have h_step_34656 : ∀ i, aeval aux_sym_5653 (S.ρ i) = 0 := fun i => by
    apply (algebraMap aux_sym_2554 Ω).injective
    rw [map_zero]
    refine (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.k aux_sym_2554 Ω) aux_sym_5653 (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k aux_sym_2554 Ω (aux_sym_5653 l)) = fun l => φ (h_step_6212 l) :=
      funext fun l => (h_step_18826 l).symm
    rw [e, ← h_step_8811, h_step_52930 i, map_zero]
  have h_step_10069 : h_step_6212 h_step_41578 = 1 := Subtype.ext (by show i₀ (ζ h_step_41578) = 1; rw [hZc.2.1, map_one])
  have h_step_43452 : aux_sym_5653 h_step_41578 = 1 := (algebraMap aux_sym_2554 Ω).injective (by rw [← h_step_18826, h_step_10069, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.AuxStruct13 aux_sym_2554, κ.AuxNs346 aux_sym_5653 :=
    AuxStruct13.aux_sym_4080 S.homogeneous h_step_34656 ⟨h_step_41578, hZc.1, by rw [h_step_43452]; exact one_ne_zero⟩
  have h_step_11486 : aux_sym_8738 o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨h_step_29387, h_step_32449⟩ : ∃ p : S.G.AuxStruct13 Ω, p.AuxNs346 fun l => φ (aux_sym_8738 l) :=
    AuxStruct13.aux_sym_4080 S.homogeneous (fun i => by rw [← h_step_8811, h_step_39271 i, map_zero])
      ⟨o, hbc.1, by show φ (aux_sym_8738 o) ≠ 0; rw [h_step_11486, map_one]; exact one_ne_zero⟩
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 h_step_38355 h_step_36107 h_step_9124
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).AuxNs346 fun l => h_step_38355 (h_step_6212 l) :=
    S.G.aux_lem_17408 S.homogeneous _ h_step_4945
  have aux_sym_5513 : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 fun l => h_step_38355 (aux_sym_8738 l) :=
    S.G.aux_lem_17408 S.homogeneous _ h_step_29025
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k aux_sym_2554 Ω) κ).AuxNs346 fun l => h_step_9124 (h_step_6212 l) := by
    have e : (fun l => h_step_9124 (h_step_6212 l)) = fun l => IsScalarTower.toAlgHom S.k aux_sym_2554 Ω (aux_sym_5653 l) := funext h_step_18826
    rw [e]
    exact S.G.aux_lem_17408 S.homogeneous _ hκ
  have h1 := J.add_mem ((aux_sym_5952 _ _).2 ⟨h_step_6212, hZ', hka⟩) ((aux_sym_5952 _ _).2 ⟨aux_sym_8738, aux_sym_5513, h_step_32449⟩)
  obtain ⟨z₂, hz₂, h_step_19480⟩ := (aux_sym_5952 _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap aux_sym_2554 A ⟨aux_sym_10735 l, hxC l⟩
  have h_step_28786 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 fun l => h_step_38355 (z₃ l) := hxh
  have h_step_49098 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs346 fun l => h_step_9124 (z₃ l) := by
    have e : (fun l => h_step_9124 (z₃ l)) = aux_sym_10735 := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := eq_of_mvpoly_alg_hom_lem_4 (h_step_38355.restrictScalars S.k) h_step_36107 (h_step_9124.restrictScalars S.k) z₂ z₃ hz₂ h_step_28786 h_step_19480 h_step_49098
  have aux_sym_7550 : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), aux_sym_5653 s = (c ⟨s, hs⟩ : aux_sym_2554) := fun s hs => by
    apply (algebraMap aux_sym_2554 Ω).injective
    rw [← h_step_18826]
    have e : h_step_6212 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have h_step_6339 : ∀ l, aeval (fun o : Option T₀ => o.elim (h_step_6212 l) fun s : T₀ => h_step_6212 s) (H l) = 0 := fun l => by
    apply h_step_36107
    rw [map_zero]
    refine (aeval_eq_of_ring_hom_lem_3 h_step_38355.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => h_step_38355.toRingHom (o.elim (h_step_6212 l) fun s : T₀ => h_step_6212 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← aeval_eq_of_ring_hom_lem_3, h_step_21811 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (aux_sym_5653 '' ↑(T₀ \ t))) (aux_sym_5653 l) := by
    intro l
    refine aux_lem_23396 _ (fun s : T₀ => aux_sym_5653 s) (fun s => ?_) (aux_sym_5653 l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [aux_sym_7550 s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap aux_sym_2554 Ω).injective
      rw [map_zero, aeval_eq_of_ring_hom_lem_3]
      have e : (fun o : Option T₀ => algebraMap aux_sym_2554 Ω (o.elim (aux_sym_5653 l) fun s : T₀ => aux_sym_5653 s)) =
          fun o => φ.toRingHom (o.elim (h_step_6212 l) fun s : T₀ => h_step_6212 s) := by
        funext o
        cases o <;> simp [h_step_18826]
      rw [e, ← aeval_eq_of_ring_hom_lem_3, h_step_6339 l, map_zero]
    · intro h0
      have aux_sym_6589 : aeval (fun s : T₀ => h_step_6212 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply h_step_36107
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (h_step_22330 l))
        congr 1
        exact (aeval_eq_of_ring_hom_lem_3 h_step_38355.toRingHom _ _)
      have h2 := congrArg φ aux_sym_6589
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => h_step_6212 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => h_step_6212 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => h_step_6212 s) (lead l)) from rfl,
          aeval_eq_of_ring_hom_lem_3]
        have e : (fun s : T₀ => φ.toRingHom (h_step_6212 s)) = fun s : T₀ => algebraMap aux_sym_2554 Ω (aux_sym_5653 s) :=
          funext fun s => h_step_18826 s
        rw [e, ← aeval_eq_of_ring_hom_lem_3, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' aux_sym_2871 h_step_34113 h_step_23789 using fun l => h_step_8428 (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.aux_sym_3857 (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, AuxNs4315 (G^[40] g) (R l) := fun l => by
    have hb := (h_step_34113 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.coeff_of_mvpoly_option_lem_3 k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have h_step_24145 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have h_step_17229 : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => aux_sym_2871 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, mvpoly_poly_eq_lem_69]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact aeval_ne_zero_of_mvpoly_lem_10 h_step_12450 h_step_17229
  have hR : ∀ l, (R l).eval₂ (aeval aux_sym_10735).toRingHom (algebraMap aux_sym_2554 Ω (aux_sym_5653 l)) = 0 := fun l => by
    simp only [R]
    rw [aeval_eval_of_mvpoly_lem_8, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap aux_sym_2554 Ω (aux_sym_5653 l)) aux_sym_10735) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap aux_sym_2554 Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← aeval_eq_of_ring_hom_lem_3, h_step_23789 l, map_zero]
  have hδδ' : δ.AuxNs3351 S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_29025 (S.G.aux_lem_17408 S.homogeneous _ h_step_29025) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 i₁ b q).trans (by rw [hq, map_zero])
  have h_step_30312 := AuxStruct13.aux_sym_1130 h_step_38355 h_step_36107 h_step_9124 aux_sym_8738 aux_sym_5513 h_step_32449
  refine ⟨aux_sym_2554, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, aux_sym_7198, κ, aux_sym_5653,
    R, hκ, h_step_43452, hRb, h_step_24145, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans h_step_30312

end AuxNs3019.AuxNs3294.AuxNs4688
