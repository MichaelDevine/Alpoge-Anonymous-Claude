import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq31
import Proofs.MvPolynomial.MvpolyPolyRingHomEq24
import Proofs.Galois.GaloisIntermediateFieldMvpolyLe
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial Module aux_sym_5167.V.aux_sym_7037 AuxNs2938
private theorem iff_of_intermediate_field_lem_4 {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : aux_sym_3292 K M)
    (E : IntermediateField F M) : ∃ z' : aux_sym_3292 K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let h_step_23937 : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have aux_sym_1515 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [aux_sym_3292.val, hy]
  refine ⟨⟨B.map z.A.subtype, h_step_23937.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [aux_sym_1515 b.2]
      simpa [B] using hb
    · rintro ⟨hy, h_step_40408⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [aux_sym_1515 hy] at h_step_40408
      exact h_step_40408
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, h_step_23937.comp e.symm.toRingHom⟩ : aux_sym_3292 K E).val y = h_step_23937 (e.symm ⟨y, hy⟩) := by
      simp [aux_sym_3292.val, hy]
    rw [h1, aux_sym_1515 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 a P) (hab : a ≤ b) :
    aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem aux_lem_7501 {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : aux_sym_6190 a t)
    (hab : a ≤ b) : aux_sym_6190 b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, aux_sym_6714 hb hab, hz⟩

private theorem aux_sym_10705 {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : aux_sym_9536 a y x)
    (hab : a ≤ b) : aux_sym_9536 b y x :=
  aux_lem_7501 h hab

private theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_mem_of_mvpoly_subring_lem {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem aux_lem_624 {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : aux_sym_6190 a (f ∘ t)) : aux_sym_6190 a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← aeval_eq_of_mvpoly_ring_hom_lem_9, hz, map_zero]

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => aux_sym_5016 hG x) k b : b ≤ G^[k] b)

private theorem aux_eq_zero_lem_1261 {K M : Type} [Field K] [Field M] (z : aux_sym_3292 K M) : z.val 0 = 0 := by
  simp only [aux_sym_3292.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem aux_lem_13177 : auxDef_12081 := by
  intro hD hE h_step_25143 G G' hL hS hC hV s e n F _ _ t hns aux_sym_7598 hex
  have hG := hL.1
  have aux_sym_8526 : ∀ b, b ≤ G b := aux_sym_5016 hG
  have h_step_25556 : ∀ b, b ≤ G' b := fun b =>
    (aux_le_lem_5421 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have h_step_1831 : G (G e) ≤ G' e := (aux_le_lem_5421 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (aux_le_lem_5421 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have h_step_17077 : G s ≤ G e := hG.1 aux_sym_7598
  set e' := max e (G s) with aux_sym_7719
  have h_step_38066 : e' ≤ G e := max_le (aux_sym_8526 e) h_step_17077
  have h_step_29788 : G e' ≤ G' e := (hG.1 h_step_38066).trans h_step_1831
  have hee' : e ≤ e' := le_max_left _ _
  have h_step_41427 : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have aux_sym_4939 : G 1 ≤ e' := (hG.1 hs1).trans h_step_41427
  have h_step_51597 : s ≤ e' := aux_sym_7598.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, h_step_7725, hgen, hlift⟩ := IntermediateFieldMvpolyNs59.intermediate_field_ring_hom_le_lem G hC s n hns.le
  obtain ⟨aux_sym_4569, h_step_13557⟩ := AuxNs3759.aux_lem_33423 hD hE τ hτ
  let X : aux_sym_6047 n := ⟨K, τ, aux_sym_4569, hτ, h_step_13557, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have h_step_16883 : ∀ a ≤ G' e, ¬ aux_sym_6190 a t' := fun a ha h =>
    hex (aux_lem_7501 (aux_lem_624 (algebraMap F Ω) h) ha)
  obtain ⟨z', h_step_25136, h_step_5611⟩ := h_step_25143 n K Ω τ t' hτ.1
  have h_step_17875 : ∀ a ≤ G' e, ∀ f, aux_sym_9536 a τ f → f ∈ z'.A := fun a ha f hf => h_step_5611 a (h_step_16883 a ha) f hf
  have h0 : aux_sym_9536 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have h_step_52148 : ∀ l, aux_sym_9536 (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, h_step_6005⟩ := hV e' n X Ω z' (hns.le.trans h_step_51597) (fun f hf => h_step_17875 _ h_step_29788 f hf)
  have h_step_52559 : z'.val ∘ τ = t' := funext fun l => (h_step_25136 l).2
  have aux_sym_1515 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((h_step_6005 (Fin n) τ fun l => aux_sym_10705 (h_step_52148 l) aux_sym_4939).1 P).1]
    exact congrArg (fun u => aeval u P) h_step_52559
  have hle : s ≤ G' e := aux_sym_7598.trans (h_step_25556 e)
  have h_step_14244 : ∀ x : Ω, aux_sym_9536 s t' x → ∃ a, aux_sym_9536 s τ a ∧ z'.val a = x :=
    MvpolyPolyNs70.aux_lem_26475 τ z' s t' hlift (fun f hf => h_step_17875 s hle f hf) aux_sym_1515 (h_step_16883 s hle)
  let h_step_348 : Set Ω := Set.range (fun i => z'.val (w i))
  have h_step_31578 : ∀ i, aux_sym_9536 s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, h_step_8519, hb, hz⟩ := hw i
    refine ⟨H, h_step_8519, hb, ?_⟩
    have aux_sym_9871 : ∀ o : Option (Fin n), aux_sym_9536 e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact aux_sym_10705 (hw i) h_step_51597
      | some l => exact aux_sym_10705 (h_step_52148 l) aux_sym_4939
    have key := ((h_step_6005 (Option (Fin n)) (fun o => o.elim (w i) τ) aux_sym_9871).1 H).1
    have h_step_55675 : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (h_step_25136 l).2.symm
    rw [h_step_55675, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, aux_eq_zero_lem_1261]
  have aux_sym_5102 : ∀ v ∈ h_step_348, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ h_step_348 := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, aux_sym_2439, h_step_8192, hqv, h_step_31961⟩ :=
      MvpolyPolyNs70.poly_alg_hom_ne_zero_lem_3 t (fun h => hex (aux_lem_7501 h hle)) _ (h_step_31578 i)
    refine ⟨q, aux_sym_2439, h_step_8192, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := h_step_14244 y (h_step_31961 y hy)
    obtain ⟨j, rfl⟩ := h_step_7725 a ha
    exact ⟨j, rfl⟩
  obtain ⟨h_step_10328, h_step_50758, aux_sym_8921⟩ := GaloisIntermediateFieldNs2.galois_intermediate_field_le_of_poly_lem h_step_348 (Set.finite_range _) s aux_sym_5102
  set E := IntermediateField.adjoin F h_step_348 with h_step_41183
  have := h_step_10328
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, h_step_1400⟩ := iff_of_intermediate_field_lem_4 z' E
  have h_step_38448 : ∀ f, aux_sym_9536 e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (h_step_6005 (Fin r) w (fun i => aux_sym_10705 (hw i) h_step_51597)).2 (by simpa using hr.trans h_step_41427) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F h_step_348 ⟨i, rfl⟩)
    exact hsub hc
  have h_step_36471 : ∀ f, aux_sym_9536 e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨h_step_17875 e (h_step_25556 e) f hf, h_step_38448 f (aux_sym_10705 hf hee')⟩
  have h_step_18860 : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(h_step_25136 l).1, by rw [(h_step_25136 l).2]; exact E.algebraMap_mem (t l)⟩
  have h_step_20004 : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, h_step_1400 _ (h_step_18860 l), (h_step_25136 l).2]; rfl)
  have h_step_21783 : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    aeval_eq_of_mvpoly_ring_hom_lem_9 (algebraMap F Ω) t P
  have h_step_15426 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨aeval_mem_of_mvpoly_subring_lem z'.A τ (fun l => (h_step_25136 l).1) P,
      by rw [aux_sym_1515, h_step_21783]; exact E.algebraMap_mem _⟩
  have h_step_10322 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [h_step_1400 _ (h_step_15426 P), aux_sym_1515, h_step_21783]; rfl)
  have h_step_35042 : h_step_348.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h_step_30953 : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ h_step_348.ncard := aux_sym_8921
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 h_step_35042
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [aux_sym_8526 s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have h_step_3140 : ∀ i, w i ∈ z.A := fun i => h_step_36471 _ (aux_sym_10705 (hw i) aux_sym_7598)
  have himage : E.val '' Set.range (z.val ∘ w) = h_step_348 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h_step_1400 _ (h_step_3140 i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, h_step_1400 _ (h_step_3140 i)⟩
  have aux_sym_3171 : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (h_step_25556 s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((aux_sym_8526 (G s)).trans h2s), fun i => aux_sym_10705 (hw i) (h_step_25556 s)⟩, hgen, ?_⟩
    · exact (congrFun h_step_20004 l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have h_step_17684 : X.aux_sym_57 z.val s := by
    intro L _ ρ x hx
    let h_step_30034 : aux_sym_3292 K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, h_step_30034.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [aux_sym_3292.val, hy, h_step_30034]
      · simp [aux_sym_3292.val, hy, h_step_30034]
    have h_step_52297 : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [h_step_20004]
      rfl
    obtain ⟨a, ha, hax⟩ := MvpolyPolyNs70.aux_lem_26475 τ h_step_30034 s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => h_step_36471 f (aux_sym_10705 hf aux_sym_7598))
      (fun P => by rw [hzρ, h_step_10322, h_step_52297, aeval_eq_of_mvpoly_ring_hom_lem_9]; rfl)
      (by rw [h_step_52297]; exact fun h => hex (aux_lem_7501 (aux_lem_624 _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, h_step_50758, h_step_30953, aux_sym_3171, h_step_36471, h_step_20004,
    fun L _ ρ x hx => hlift L ρ x hx, h_step_17684⟩

end aux_sym_5167.aux_sym_7962.Cone
