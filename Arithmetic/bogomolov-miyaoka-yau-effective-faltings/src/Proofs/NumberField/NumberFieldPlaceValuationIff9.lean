import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



section
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem iff_of_laurent_alg_hom_lem
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : IsPolarForm2 m χ η ↔ IsPluriform2 m A η := by
  unfold IsPolarForm2 IsPluriform2
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem iff_of_number_field_laurent_lem
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : PolarFormsLe2 m χ h ↔ FormsLe2 m A h := by
  unfold PolarFormsLe2 FormsLe2
  simp only [iff_of_laurent_alg_hom_lem]

theorem subalgebra_iff_of_number_field_laurent_lem {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    PolarFormsLe2 m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      PolarFormsLe2 m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem of_number_field_finset_lem_2 {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.finsetDef_191 S) : P.C.finsetDef_191 S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem place_iff_of_number_field_lem
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem of_number_field_finset_lem
    (G : AuxStruct184) {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (x : C.AuxStruct13)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.finsetDef_191 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).finsetDef_191 S := fun l hl => by
  have := ((G.aux_sym_10733 F C x (FinitePlace.mk l) _ (place_iff_of_number_field_lem l)).1).mp
    (hS l hl)
  simpa [Pair.auxDef_2097] using this

theorem aux_eq_lem_8083
    (aux_sym_3555 : cardDef_137) {E : Type} [Field E] {C' : AuxNs2369 E}
    {x' z : C'.AuxStruct13} (h : x'.aux_decl_415 = z.aux_decl_415) : x' = z :=
  (aux_sym_3555 E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem aux_eq_lem_5035
    {F E : Type} [Field F] [Field E] {C : AuxNs2369 F} {C' : AuxNs2369 E}
    {p : C'.X ⟶ C.X} {e : C.AuxStruct13 → C'.AuxStruct13} (hpe : ∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415})
    (x : C.AuxStruct13) : p (e x).aux_decl_415 = x.aux_decl_415 := by
  have h : (e x).aux_decl_415 ∈ p ⁻¹' {x.aux_decl_415} := by rw [hpe]; rfl
  simpa using h

theorem aux_eq_lem_14200
    {F E : Type} [Field F] [Field E] {C : AuxNs2369 F} {C' : AuxNs2369 E}
    {p : C'.X ⟶ C.X} {e : C.AuxStruct13 → C'.AuxStruct13} (hpe : ∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415})
    (x : C.AuxStruct13) {z : C'.X} (hz : p z = x.aux_decl_415) : z = (e x).aux_decl_415 := by
  have h : z ∈ p ⁻¹' {x.aux_decl_415} := hz
  rw [hpe] at h
  exact h

theorem aux_eq_lem_4903
    {F E : Type} [Field F] [Field E] {C : AuxNs2369 F} {C' : AuxNs2369 E}
    {p : C'.X ⟶ C.X} {e : C.AuxStruct13 → C'.AuxStruct13} (hpe : ∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415})
    {n : ℕ} (y : Fin n → C.AuxStruct13) :
    p ⁻¹' Set.range (fun i => (y i).aux_decl_415) = Set.range fun i => (e (y i)).aux_decl_415 := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem subalgebra_of_laurent_alg_hom_lem {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = aux_sym_383 A E)
    (χ : Fin n → A →ₐ[F] F) (h_step_18065 : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      h_step_18065 i c' = algebraMap F E (χ i c)) :
    SamePoints2 χ (fun i => (h_step_18065 i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem alg_hom_subalgebra_eq_of_laurent_lem
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = aux_sym_383 A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → aux_sym_383 A E →ₐ[E] E) (hs : SamePoints2 χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem aux_lem_16187
    (G : AuxStruct184) (h_step_35329 : cardDef_137) (aux_sym_4323 : algHomDef_38)
    (aux_sym_2220 : numberFieldAlgHomDef_12) {g r : ℕ} {a b B : ℝ}
    (hc : numberFieldFinrankCardDef_4 g 0 r a b B) : numberFieldLaurentFinrankDef_4 g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, h_step_12352⟩ := aux_sym_4323 F E C
  obtain ⟨-, e, hpe, aux_sym_4200⟩ := h_step_12352 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := aux_sym_4200 x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.aux_sym_327]) hbc (aux_eq_lem_5035 hpe x)
      (of_number_field_finset_lem G C x hS) m hm
  rw [← hreg, ← iff_of_number_field_laurent_lem m (fun i => i.elim0)]
  refine (aux_sym_2220 E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.AuxStruct13).aux_decl_415) := by
    simp
  rw [hT] at key
  exact key

theorem aux_lem_14311
    (G : AuxStruct184) (aux_sym_3555 : cardDef_137) (aux_sym_4323 : algHomDef_38) (aux_sym_2220 : numberFieldAlgHomDef_12)
    {g r : ℕ} {a b B : ℝ}
    (hw : numberFieldLaurentFinrankDef_4 g r a b B) : numberFieldFinrankCardDef_4 g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard aux_sym_8921 hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.aux_sym_6148 F P.C).1 P.x
  obtain ⟨-, e, hpe, aux_sym_4200⟩ := (aux_sym_4323 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := aux_sym_4200 P.x j hj
  obtain rfl : x' = e P.x := aux_eq_lem_8083 aux_sym_3555
    (aux_eq_lem_14200 hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (of_number_field_finset_lem_2 hS) m hm
  rw [← hreg, ← iff_of_number_field_laurent_lem m (fun i => i.elim0)] at key
  have := (aux_sym_2220 E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.AuxStruct13).aux_decl_415) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem aux_lem_32606
    (G : AuxStruct184) (aux_sym_3555 : cardDef_137) (aux_sym_4323 : algHomDef_38) (aux_sym_2220 : numberFieldAlgHomDef_12)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : numberFieldFinrankCardDef_4 g n r (1 + a) (1 + a) B) : numberFieldFinrankAlgHomDef_2 g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj h_step_14541 hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, h_step_12352⟩ := aux_sym_4323 F E P.C
  obtain ⟨-, e, hpe, aux_sym_4200⟩ := h_step_12352 C' p hbc
  obtain ⟨j', hj', hreg, aux_sym_1515⟩ := aux_sym_4200 P.x j hj
  obtain ⟨ev, aux_sym_398⟩ := G.values E C' (e P.x) j' hj'
  have aux_sym_8036 : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := aux_eq_lem_5035 hpe (y i)
    rw [h, aux_eq_lem_5035 hpe P.x] at h1
    apply P.off
    have h2 : P.x.aux_decl_415 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, AuxNs1041 j' (e (y i)) (ev ⟨e (y i), aux_sym_8036 i⟩) := fun i =>
    (aux_sym_398 ⟨e (y i), aux_sym_8036 i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), aux_sym_8036 i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    subalgebra_of_laurent_alg_hom_lem hreg χ _ fun i => (aux_sym_1515 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [subalgebra_iff_of_number_field_laurent_lem]
  refine (aux_sym_2220 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((aux_sym_3555 F P n).2).mpr ⟨y, h_step_14541, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (aux_eq_lem_5035 hpe P.x) hS m hm
  rw [hΔ, aux_eq_lem_4903 hpe] at key
  exact key

theorem aux_lem_17279
    (G : AuxStruct184) (aux_sym_3555 : cardDef_137) (aux_sym_4323 : algHomDef_38) (aux_sym_2220 : numberFieldAlgHomDef_12)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : numberFieldFinrankAlgHomDef_2 g n r a B) : numberFieldFinrankCardDef_4 g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard aux_sym_8921 hbc hx hS m hm
  obtain ⟨y, h_step_14541, hΔ⟩ := ((aux_sym_3555 F P n).2).mp ⟨hcard, aux_sym_8921⟩
  obtain ⟨j, hj⟩ := (G.aux_sym_6148 F P.C).1 P.x
  obtain ⟨ev, aux_sym_398⟩ := G.values F P.C P.x j hj
  have aux_sym_8036 : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.aux_decl_415 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, AuxNs1041 j (y i) (ev ⟨y i, aux_sym_8036 i⟩) := fun i =>
    (aux_sym_398 ⟨y i, aux_sym_8036 i⟩ _).mpr rfl
  obtain ⟨χ', h_step_44515, hle⟩ := hp F E P j y _ S hr hg hj h_step_14541 hΔ hχ hS
  obtain ⟨-, e, hpe, aux_sym_4200⟩ := (aux_sym_4323 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, aux_sym_1515⟩ := aux_sym_4200 P.x j hj
  obtain rfl : x' = e P.x := aux_eq_lem_8083 aux_sym_3555
    (aux_eq_lem_14200 hpe P.x hx)
  have hχ' : ∀ i, AuxNs1041 j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (aux_sym_1515 (y i) _ _ (hχ i)).mpr
      (alg_hom_subalgebra_eq_of_laurent_lem hreg (fun i => ev ⟨y i, aux_sym_8036 i⟩) χ' h_step_44515 i)
  have := (aux_sym_2220 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((subalgebra_iff_of_number_field_laurent_lem hreg χ' _).mpr (hle m hm))
  rw [hΔ, aux_eq_lem_4903 hpe]
  exact this

end

theorem aux_lem_11198 : auxDef_11632 := fun G aux_sym_3555 aux_sym_4323 aux_sym_2220 _ _ _ _ _ =>
  ⟨⟨aux_lem_16187 G aux_sym_3555 aux_sym_4323 aux_sym_2220,
      aux_lem_14311 G aux_sym_3555 aux_sym_4323 aux_sym_2220⟩,
    fun _ => ⟨aux_lem_32606 G aux_sym_3555 aux_sym_4323 aux_sym_2220,
      aux_lem_17279 G aux_sym_3555 aux_sym_4323 aux_sym_2220⟩⟩

end aux_sym_5167.AuxNs2369
