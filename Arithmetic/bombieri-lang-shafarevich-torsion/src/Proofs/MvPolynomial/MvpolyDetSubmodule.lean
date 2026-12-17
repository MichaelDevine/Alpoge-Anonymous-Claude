import Proofs.General.AuxDefs6

noncomputable section

open MvPolynomial

namespace aux_sym_7646.aux_sym_10729

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (finsetSumDef_19 s N d) ℤ

def aux_sym_251 {A : Type} [CommRing A] (F : aux_sym_6570 s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def aux_sym_6710 (s N d : ℕ) : aux_sym_6570 s N (U s N d) := sumDef_192 (d := d) (X : finsetSumDef_19 s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := AuxStruct7 s N d ⊕ ((Fin c → AuxStruct7 s N d) × (Fin c → Fin N))

def aux_sym_4202 {A : Type} [CommRing A] (c d : ℕ) (F : aux_sym_6570 s N A) : J s N c d → aux_sym_123 N A :=
  Sum.elim (aux_sym_6351 d F) fun p : (Fin c → AuxStruct7 s N d) × (Fin c → Fin N) => aux_sym_14 (aux_sym_6351 d F) p.1 p.2

theorem eq_of_ring_hom_lem_190 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : finsetSumDef_19 s N d → A) :
    map f (sumDef_192 x) = sumDef_192 (f ∘ x) := by
  simp only [sumDef_192, map_sum, map_monomial, Function.comp]

theorem aux_lem_9780 {A : Type} [CommRing A] (F : aux_sym_6570 s N A) (α : finsetSumDef_19 s N d) : aux_sym_251 F (X α) = F.coeff α.1 := by
  simp [aux_sym_251]

theorem aux_lem_22712 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : aux_sym_6570 s N A) :
    aux_sym_251 (d := d) (map f F) = f.comp (aux_sym_251 F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [aux_sym_251, coeff_map]

theorem aux_eq_lem_4050 (k : AuxStruct206) {A : Type} [CommRing A] (F : aux_sym_6570 s N A) (hF : auxDef_4469 d F) :
    map (aux_sym_251 F) (aux_sym_6710 s N d) = F := by
  rw [aux_sym_6710, eq_of_ring_hom_lem_190]
  have : (aux_sym_251 (d := d) F) ∘ (X : finsetSumDef_19 s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => aux_lem_9780 F α
  rw [this]
  exact ((k.aux_sym_6299 s N A F).2.2.2.1 d hF).2.2.2

theorem aux_lem_16952 (k : AuxStruct206) : auxDef_4469 d (aux_sym_6710 s N d) :=
  ((k.aux_sym_6299 s N (U s N d) 0).2.2.2.2.1 d (X : finsetSumDef_19 s N d → U s N d)).1

theorem eq_of_ring_hom_lem_275 (k : AuxStruct206) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : aux_sym_6570 s N A)
    (β : AuxStruct7 s N d) : aux_sym_6351 d (map f F) β = map f (aux_sym_6351 d F β) := by
  obtain ⟨e, -, he⟩ := (k.aux_sym_6351 s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem eq_of_ring_hom_lem_346 (k : AuxStruct206) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : aux_sym_6570 s N A) :
    aux_sym_10091 f (aux_sym_4202 c d F) = aux_sym_4202 c d (map f F) := by
  have ht : aux_sym_6351 d (map f F) = aux_sym_10091 f (aux_sym_6351 d F) := funext fun β => eq_of_ring_hom_lem_275 k f F β
  funext j
  rcases j with β | p
  · exact (eq_of_ring_hom_lem_275 k f F β).symm
  · show map f (aux_sym_14 (aux_sym_6351 d F) p.1 p.2) = aux_sym_14 (aux_sym_6351 d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (AuxStruct7 s N d) (aux_sym_6351 d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem aux_eq_lem_9993 (k : AuxStruct206) {A : Type} [CommRing A] (F : aux_sym_6570 s N A) (hF : auxDef_4469 d F) :
    aux_sym_4202 c d F = aux_sym_10091 (aux_sym_251 F) (aux_sym_4202 c d (aux_sym_6710 s N d)) := by
  rw [eq_of_ring_hom_lem_346 k, aux_eq_lem_4050 k F hF]

theorem eval_iff_of_ring_hom_lem_2 (k : AuxStruct206) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : aux_sym_6570 s N A) (x : Fin N → K) :
    aux_sym_7508 (gen (aux_sym_4202 c d F)) φ x ↔ aux_sym_7508 (gen (aux_sym_6351 d F)) φ x ∧ ∀ (ι : Fin c → AuxStruct7 s N d) (κ : Fin c → Fin N), eval₂ φ x (aux_sym_14 (aux_sym_6351 d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (aux_sym_4202 c d F)).1 K φ x).1, ((k.gen N A (AuxStruct7 s N d) (aux_sym_6351 d F)).1 K φ x).1]
  simp only [aux_sym_4202, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem iff_of_ring_hom_lem_9 (k : AuxStruct206) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : aux_sym_6570 s N A) (hF : auxDef_4469 d F)
    (x : Fin N → K) : aux_sym_7508 (gen (aux_sym_4202 c d (aux_sym_6710 s N d))) (φ.comp (aux_sym_251 F)) x ↔ aux_sym_7508 (gen (aux_sym_4202 c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (aux_sym_4202 c d (aux_sym_6710 s N d))).1 K (φ.comp (aux_sym_251 F)) x).1,
    ((k.gen N A (J s N c d) (aux_sym_4202 c d F)).1 K φ x).1, aux_eq_lem_9993 k F hF]
  simp only [aux_sym_10091, eval₂_map]

theorem det_eq_lem_67 (k : AuxStruct206) {A : Type} [CommRing A] (F : aux_sym_6570 s N A) (hF : auxDef_4469 d F)
    (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ) : aux_sym_251 F (aux_decl_537 I (aux_sym_6710 s N d)).det = (aux_decl_537 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.aux_sym_6299 s N (U s N d) (aux_sym_6710 s N d)).2.2.2.2.2.1 A (aux_sym_251 F)).2.2.1 I, aux_eq_lem_4050 k F hF]

theorem aux_eq_lem_1447 {A : Type} [CommRing A] (F : aux_sym_6570 s N A) (w : U s N d) :
    mvpolyRingHomCoeffDef F (rename Subtype.val w) = aux_sym_251 F w := by
  simp only [mvpolyRingHomCoeffDef, aux_sym_251, coe_eval₂Hom, eval₂_rename]
  rfl

def aux_sym_8460 (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : aux_sym_123 N (U s N d)) * X l ^ e ∈ gen (aux_sym_4202 c d (aux_sym_6710 s N d))}

theorem aux_iff_lem_281 {u : U s N d} : u ∈ aux_sym_8460 s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : aux_sym_123 N (U s N d)) * X l ^ e ∈ gen (aux_sym_4202 c d (aux_sym_6710 s N d)) := Iff.rfl

def aux_sym_5898 (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (aux_decl_537 I (aux_sym_6710 s N d)).det = u}

theorem det_iff_lem_4 {u : U s N d} : u ∈ aux_sym_5898 s N d ↔ ∃ I, (aux_decl_537 I (aux_sym_6710 s N d)).det = u := Iff.rfl

theorem ideal_finset_eq_lem (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem aux_sym_357 {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev AuxNs1888 (aux_sym_3156 aux_sym_2849 : Finset (U s N d)) : Type := {x // x ∈ aux_sym_3156} × {x // x ∈ aux_sym_2849}

def aux_sym_207 (s N : ℕ) (f : aux_sym_6570 s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : aux_sym_6570 s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem aux_sym_207.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem aux_sym_207.add {f g : aux_sym_6570 s N ℂ → (Fin N → ℂ) → ℂ} (hf : aux_sym_207 s N f) (hg : aux_sym_207 s N g) :
    aux_sym_207 s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (aux_sym_207.mono hR hC le_rfl (Nat.le_add_right _ _)) (aux_sym_207.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem aux_sym_207.mul {f g : aux_sym_6570 s N ℂ → (Fin N → ℂ) → ℂ} (hf : aux_sym_207 s N f) (hg : aux_sym_207 s N g) :
    aux_sym_207 s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem aux_sym_207.const (a : ℂ) : aux_sym_207 s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem aux_sym_207.coeff (α : aux_sym_384 s N →₀ ℕ) : aux_sym_207 s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem aux_sym_207.aux_sym_353 (i : Fin N) : aux_sym_207 s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem aux_sym_207.spec (w : U s N d) : aux_sym_207 s N fun F _ => aux_sym_251 F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [aux_sym_251] using aux_sym_207.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, aux_lem_9780] using hp.mul (aux_sym_207.coeff α.1)

theorem aux_sym_207.ev (q : aux_sym_123 N (U s N d)) : aux_sym_207 s N fun F x => eval x (map (aux_sym_10729.aux_sym_251 F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using aux_sym_207.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (aux_sym_207.aux_sym_353 i)

theorem aux_sym_207.aux_sym_4795 {ι : Type} [Fintype ι] (f : ι → aux_sym_6570 s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, aux_sym_207 s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (aux_sym_207.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end aux_sym_7646.aux_sym_10729

namespace aux_sym_7646

open aux_sym_10729

theorem aux_lem_10537 : AuxStruct206 → auxDef_9113 := by
  intro k s N c d
  obtain ⟨aux_sym_3156, h_step_31216, h_step_69⟩ := ideal_finset_eq_lem (aux_sym_8460 s N c d)
  obtain ⟨aux_sym_2849, h_step_44532, h_step_54821⟩ := ideal_finset_eq_lem (aux_sym_5898 s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : aux_sym_6570 s N L), auxDef_4469 d F →
      (AuxNs6688 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : AuxNs1888 aux_sym_3156 aux_sym_2849, O.valuation (aux_sym_251 F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : auxDef_4469 d F₀ := by
        have := hF
        rwa [auxDef_4469, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (aux_sym_4202 c d (aux_sym_6710 s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.aux_sym_6351 s N d).2 (U s N d) (aux_sym_6710 s N d) (aux_lem_16952 k)).1 β
        · exact (k.gen N (U s N d) (AuxStruct7 s N d) (aux_sym_6351 d (aux_sym_6710 s N d))).2.2.1 d c
            ((k.aux_sym_6351 s N d).2 (U s N d) (aux_sym_6710 s N d) (aux_lem_16952 k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.aux_sym_8135 N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (aux_sym_4202 c d (aux_sym_6710 s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (aux_sym_251 F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (eval_iff_of_ring_hom_lem_2 k _ F₀ x).1 ((iff_of_ring_hom_lem_9 k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, aux_sym_8036⟩ := hR K _ x hx'.1
          exact aux_sym_8036 (hx'.2 ι κ))
      obtain ⟨ta, aux_sym_7163, h_step_8479⟩ := aux_sym_357 ((IsLocalRing.residue O).comp (aux_sym_251 F₀)) h_step_69
        (aux_iff_lem_281.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, aux_sym_8993, htb'⟩ := aux_sym_357 ((IsLocalRing.residue O).comp (aux_sym_251 F₀)) h_step_54821 (det_iff_lem_4.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, det_eq_lem_67 k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, aux_sym_7163⟩, ⟨tb, aux_sym_8993⟩), ?_⟩
      show O.valuation (aux_sym_251 (map O.subtype F₀) (ta * tb)) = 1
      rw [aux_lem_22712, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (aux_sym_251 F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h_step_8479).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, aux_sym_7163⟩, ⟨tb, aux_sym_8993⟩⟩, aux_sym_6589⟩
      have hv' : O.valuation (aux_sym_251 F (ta * tb)) = 1 := aux_sym_6589
      obtain ⟨-, m, hm⟩ := aux_iff_lem_281.1 (h_step_31216 aux_sym_7163)
      obtain ⟨I, rfl⟩ := det_iff_lem_4.1 (h_step_44532 aux_sym_8993)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : aux_sym_6570 s N O, map O.subtype F₀ = F ∧ auxDef_4469 d F₀ :=
        ⟨sumDef_192 (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [eq_of_ring_hom_lem_190]
          exact ((k.aux_sym_6299 s N L F).2.2.2.1 d hF).2.2.2, ((k.aux_sym_6299 s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [aux_lem_22712, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (aux_sym_251 F₀ (ta * (aux_decl_537 I (aux_sym_6710 s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold AuxNs6688 AuxNs257
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have h_step_23016 := (iff_of_ring_hom_lem_9 k φ F₀ h₀ x).2 ((eval_iff_of_ring_hom_lem_2 k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := h_step_23016.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← det_eq_lem_67 k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : AuxNs1888 aux_sym_3156 aux_sym_2849) (F : aux_sym_6570 s N ℂ) (R : ℝ), auxDef_4469 d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ aux_decl_194 (aux_sym_6351 d F), ‖x‖ = 1 → ∃ (ι : Fin c → AuxStruct7 s N d) (κ : Fin c → Fin N),
        ‖aux_sym_251 F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (aux_sym_14 (aux_sym_6351 d F) ι κ)‖ := by
    have h_step_49188 : ∀ p : AuxNs1888 aux_sym_3156 aux_sym_2849, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : aux_sym_123 N (U s N d)) * X l ^ m ∈ gen (aux_sym_4202 c d (aux_sym_6710 s N d)) := fun p => aux_iff_lem_281.1 (h_step_31216 p.1.2)
    choose aux_sym_8036 m hm using h_step_49188
    choose q hq using fun (p : AuxNs1888 aux_sym_3156 aux_sym_2849) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := aux_sym_207.aux_sym_4795 (ι := AuxNs1888 aux_sym_3156 aux_sym_2849 × Fin N × J s N c d)
      (fun t F x => eval x (map (aux_sym_251 F) (q t.1 t.2.1 t.2.2))) fun t => aux_sym_207.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := aux_sym_207.aux_sym_4795 (ι := AuxNs1888 aux_sym_3156 aux_sym_2849) (fun p F _ => aux_sym_251 F p.2.1) fun p => aux_sym_207.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have h_step_12408 : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : aux_sym_251 F p.1.1 * x i ^ m p = ∑ j, eval x (map (aux_sym_251 F) (q p i j)) * eval x (aux_sym_4202 c d F j) := by
      have := congrArg (fun w => eval x (map (aux_sym_251 F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, aux_eq_lem_9993 k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → AuxStruct7 s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact aux_sym_8036 p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → AuxStruct7 s N d) × (Fin c → Fin N) => ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (aux_sym_4202 c d F j)‖ ≤ ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (aux_sym_4202 c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖aux_sym_251 F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖ := by
        calc ‖aux_sym_251 F p.1.1‖ ≤ ‖aux_sym_251 F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (aux_sym_251 F) (q p i j)) * eval x (aux_sym_4202 c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (aux_sym_251 F) (q p i j))‖ * ‖eval x (aux_sym_4202 c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg h_step_12408 _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖aux_sym_251 F p.1.1‖ * ‖aux_sym_251 F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg h_step_12408 _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (aux_sym_14 (aux_sym_6351 d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_12408 _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (AuxNs1888 aux_sym_3156 aux_sym_2849),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [aux_eq_lem_1447]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [aux_eq_lem_1447] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end aux_sym_7646
