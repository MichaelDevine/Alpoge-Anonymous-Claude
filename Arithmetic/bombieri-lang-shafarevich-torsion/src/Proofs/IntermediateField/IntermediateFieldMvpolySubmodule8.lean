import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField2
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6287.aux_sym_7729

open Filter AuxNs4326 aux_sym_1422 MvPolynomial
open aux_sym_2662.Z (hyp aux_sym_10665 auxDef_1609 ringHomFilterDef)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def intermediateFieldDef_15 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem intermediate_field_iff_lem_2 {S : Set F} {a : F} : a ∈ intermediateFieldDef_15 C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem aux_eq_lem_13025 (S : Set F) : (intermediateFieldDef_15 C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => intermediate_field_iff_lem_2.trans (aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_sym_315 S a).symm

theorem aux_subset_lem_181 (S : Set F) : S ⊆ intermediateFieldDef_15 C S := by
  rw [aux_eq_lem_13025]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem aux_le_lem_4483 {S S' : Set F} (h : S' ⊆ intermediateFieldDef_15 C S) : intermediateFieldDef_15 C S' ≤ intermediateFieldDef_15 C S := by
  intro a ha
  have ha' : a ∈ (intermediateFieldDef_15 C S' : Set F) := ha
  change a ∈ (intermediateFieldDef_15 C S : Set F)
  rw [aux_eq_lem_13025] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem aux_mem_lem_1282 {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ intermediateFieldDef_15 C S) : a ∈ intermediateFieldDef_15 C S :=
  intermediate_field_iff_lem_2.2 ((intermediate_field_iff_lem_2.1 h).of_pow hr)

theorem mem_of_intermediate_field_lem_15 {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (aux_sym_2439 : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq aux_sym_2439 h]
  exact K.div_mem hp hq

theorem card_le_lem_299 {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ intermediateFieldDef_15 C (Set.range g)) :
    aux_sym_7125 C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← aux_eq_lem_13025]
    exact Set.range_subset_iff.2 h
  have h2 : aux_sym_2662.aux_sym_332 C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem card_le_lem_235 {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ aux_sym_7125 C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ aux_sym_2662.aux_sym_332 C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : aux_sym_2662.aux_sym_332 C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [aux_sym_7125] using ENat.toNat_le_toNat h2 h3

theorem aux_lt_lem_182 {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < aux_sym_7125 C x := by
  have := card_le_lem_235 x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

theorem le_of_mvpoly_aeval_lem_5 (h4 : aux_sym_6115) {C' F' ι κ : Type} [Field C'] [Field F'] [Algebra C' F'] [Fintype ι] [Fintype κ]
    (φ : C →+* C') (x : ι → F) (y : ι → F') (f : κ → ι)
    (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    aux_sym_7125 C' (fun k => y (f k)) ≤ aux_sym_7125 C x := by
  obtain ⟨I, hI, hind, -⟩ := h4.2.2.2 C' F' κ fun k => y (f k)
  rw [← hI, ← Fintype.card_coe]
  refine card_le_lem_235 x (fun i : I => f i) (algebraicIndependent_iff.2 fun G hG => ?_)
  have h1 := h (rename (fun i : I => f i) G) (by rwa [aeval_rename])
  rw [eval₂_rename, ← eval₂_map] at h1
  exact map_injective φ φ.injective ((algebraicIndependent_iff.1 hind _ h1).trans (map_zero _).symm)

theorem aux_lem_41 {ι : Type} (d : ι → F)
    (h : ∀ e e', ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![d e, d e'] H = 0) :
    ∃ δ : F, ∀ e, d e ∈ intermediateFieldDef_15 C {δ} := by
  by_cases h0 : ∀ e, IsAlgebraic C (d e)
  · exact ⟨0, fun e => intermediate_field_iff_lem_2.2 ((h0 e).tower_top _)⟩
  push Not at h0
  obtain ⟨e0, he0⟩ := h0
  refine ⟨d e0, fun e => ?_⟩
  by_contra he
  obtain ⟨H, hH, hz⟩ := h e e0
  have h1 : AlgebraicIndependent C fun _ : Fin 1 => d e0 := (algebraicIndependent_singleton_iff 0).2 he0
  have h2 : Transcendental (Algebra.adjoin C (Set.range fun _ : Fin 1 => d e0)) (d e) := by
    rw [Set.range_const]
    exact fun h3 => he (intermediate_field_iff_lem_2.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h3))
  have h3 := (AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩).comp (finSuccEquiv 1) (finSuccEquiv 1).injective
  have h4 : ((fun o : Option (Fin 1) => o.elim (d e) fun _ => d e0) ∘ finSuccEquiv 1) = ![d e, d e0] := by
    funext i
    fin_cases i <;> rfl
  rw [h4] at h3
  exact hH (algebraicIndependent_iff.1 h3 H hz)

end Rank

section Ultra

theorem aux_lem_15894 {C σ : Type} [Field C] (G : MvPolynomial σ (aux_sym_2662.Z.aux_sym_348 C)) : ∃ aux_sym_1905 : ℕ → MvPolynomial σ C,
    ∀ (F : Type) [Field F] (φ : C →+* F) (y : ℕ → σ → F),
      eval₂ (ringHomFilterDef φ) (aux_sym_212 y) G = Germ.ofFun fun m => eval₂ φ (y m) (aux_sym_1905 m) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    induction a using Germ.inductionOn with
    | _ c => exact ⟨fun m => MvPolynomial.C (c m), fun F _ φ y => by simp only [eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨fun m => p' m + q' m, fun F _ φ y => by simp only [eval₂_add, hp, hq]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨fun m => p' m * X i, fun F _ φ y => by simp only [eval₂_mul, eval₂_X, hp]; rfl⟩

theorem eq_of_ring_hom_lem_326 {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    (ringHomFilterDef g).comp (ringHomFilterDef f) = ringHomFilterDef (g.comp f) :=
  RingHom.ext fun a => Germ.inductionOn a fun _ => rfl

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

theorem le_of_mvpoly_ring_hom_lem_7 (h4 : aux_sym_6115) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ℕ → ι → F) (y : ℕ → ι → F')
    (f : κ → ι) (h : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι C, aeval (x m) G = 0 →
      eval₂ ((algebraMap C' F').comp φ) (y m) G = 0) : auxDef_10493 C' (fun m k => y m (f k)) ≤ auxDef_10493 C x := by
  let _ := aux_sym_4859 C F
  let _ := aux_sym_4859 C' F'
  refine le_of_mvpoly_aeval_lem_5 h4 (ringHomFilterDef φ) (aux_sym_212 x) (aux_sym_212 y) f fun G hG => ?_
  obtain ⟨aux_sym_1905, h_step_40784⟩ := aux_lem_15894 G
  have h1 : eval₂ (ringHomFilterDef (algebraMap C F)) (aux_sym_212 x) G = 0 := hG
  change eval₂ ((ringHomFilterDef (algebraMap C' F')).comp (ringHomFilterDef φ)) (aux_sym_212 y) G = 0
  rw [h_step_40784] at h1
  rw [eq_of_ring_hom_lem_326, h_step_40784]
  refine (aux_sym_2662.Z.IntermediateFieldDerivationNs19.eventually_iff_lem_4 _).2 ?_
  filter_upwards [h, (aux_sym_2662.Z.IntermediateFieldDerivationNs19.eventually_iff_lem_4 _).1 h1] with m h2 h3
  exact h2 _ h3

def aux_sym_2745 (F : Type) [Field F] : F →+* aux_sym_2662.Z.aux_sym_348 F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

theorem le_of_mvpoly_ring_hom_lem_8 (h4 : aux_sym_6115) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ι → F) (y : ι → F')
    (f : κ → ι) (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    auxDef_10493 C' (fun (_ : ℕ) k => y (f k)) ≤ aux_sym_7125 C x := by
  let _ := aux_sym_4859 C' F'
  refine le_of_mvpoly_aeval_lem_5 h4 ((aux_sym_2745 C').comp φ) x (fun i => aux_sym_2745 F' (y i)) f fun G hG => ?_
  have h1 := congrArg (aux_sym_2745 F') (h G hG)
  rw [map_zero, eval₂_comp_left] at h1
  exact h1

def aux_sym_907 (C : Type) {A κ : Type} [Field C] [CommRing A] [Algebra C A] (g : κ → A) (f : A) : Prop :=
  ∃ p ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g),
    ∃ q ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g), q ≠ 0 ∧ f * q = p

theorem card_le_of_alg_hom_eventually_lem {A ι κ : Type} [CommRing A] [Algebra C A] [Fintype κ] (ψ : A →ₐ[C] F) (hψ : Function.Injective ψ)
    (g : ℕ → κ → A) (f : ℕ → ι → A) (h : ∀ i, ∀ᶠ m in hyp, aux_sym_907 C (g m) (f m i)) :
    auxDef_10493 C (fun m i => ψ (f m i)) ≤ Fintype.card κ := by
  let _ := aux_sym_4859 C F
  refine card_le_lem_299 _ (aux_sym_212 fun m k => ψ (g m k)) fun i => ?_
  have aux_sym_8385 : ∀ c : ℕ → Option κ → C, (Germ.ofFun fun m => ψ (∑ o, c m o • Option.elim o 1 (g m)) : aux_sym_2662.Z.aux_sym_348 F) ∈
      intermediateFieldDef_15 (aux_sym_2662.Z.aux_sym_348 C) (Set.range (aux_sym_212 fun m k => ψ (g m k))) := fun c => by
    have he : (fun m => ψ (∑ o, c m o • Option.elim o 1 (g m))) =
        ∑ o, (fun m => algebraMap C F (c m o)) * fun m => ψ (Option.elim o 1 (g m)) := by
      funext m
      simp [Algebra.smul_def]
    change Germ.coeRingHom hyp _ ∈ _
    rw [he, map_sum]
    refine sum_mem fun o _ => ?_
    rw [map_mul]
    refine mul_mem ((intermediateFieldDef_15 _ _).algebraMap_mem (Germ.ofFun fun m => c m o)) ?_
    cases o with
    | none =>
      simp only [Option.elim_none, map_one]
      exact one_mem _
    | some k => exact aux_subset_lem_181 _ ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := aux_sym_2662.Z.IntermediateFieldDerivationNs19.eventually_exists_lem_2 (β := (Option κ → C) × (Option κ → C))
    (Q := fun m c => ∑ o, c.2 o • Option.elim o 1 (g m) ≠ 0 ∧
      f m i * ∑ o, c.2 o • Option.elim o 1 (g m) = ∑ o, c.1 o • Option.elim o 1 (g m)) ((h i).mono (by
    rintro m ⟨p, hp, q, hq, h0, h1⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hp
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hq
    exact ⟨(a, b), h0, h1⟩))
  refine mem_of_intermediate_field_lem_15 (aux_sym_8385 fun m => (c m).1) (aux_sym_8385 fun m => (c m).2) (fun h0 => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := (hc.and ((aux_sym_2662.Z.IntermediateFieldDerivationNs19.eventually_iff_lem_4 _).1 h0)).exists
    exact h1.1 (hψ (h2.trans (map_zero ψ).symm))
  · refine Germ.coe_eq.2 (hc.mono fun m hm => ?_)
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hm.2)

end Ultra

section Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_lem_9289 (h2 : aux_sym_7296) (B L : Submodule ℤ (ι → ℤ)) {κ : Type} [Fintype κ] (a : κ → ι → ℤ)
    (h : ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) :
    ∃ T : Finset κ, finrankSubmoduleDef_9 (B ⊔ L) ≤ T.card + finrankSubmoduleDef_9 B ∧
      ∀ lam : T → ℤ, (fun j => ∑ l, lam l * a l j) ∈ B → lam = 0 := by
  classical
  obtain ⟨T, hT, hind⟩ := (h2 ι B L).2.2.2.2.2 κ a h
  refine ⟨T, hT, fun lam aux_sym_6910 => funext fun l => ?_⟩
  have := hind ℚ (fun k => if hk : k ∈ T then (lam ⟨k, hk⟩ : ℚ) else 0) (Submodule.subset_span ⟨_, aux_sym_6910, by
    funext j
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    simp⟩) l l.2
  simpa using this

theorem aux_lem_26264 (h2 : aux_sym_7296) (n1 : aux_sym_10678) (B : Submodule ℤ (ι → ℤ)) : ∃ (E : Finset ι) (r : ℕ), 0 < r ∧
    E.card + finrankSubmoduleDef_9 B = Fintype.card ι ∧
      ∀ j, ∃ v : ι → ℤ, (∀ i, i ∉ E → v i = 0) ∧ Pi.single j (r : ℤ) - v ∈ B := by
  obtain ⟨E, hE, hsup⟩ := (h2 ι B B).2.2.1
  have h1 := n1 ι (fun i => i ∈ E) (fun i k => i = k) eq_equivalence fun _ _ h => h ▸ id
  have hmem : ∀ v ∈ submoduleFinsetDef_4 E, ∀ i, i ∉ E → v i = 0 := fun v aux_sym_6589 i hi => by
    have := (h1.1 v).1 aux_sym_6589 i hi
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun k hk hki => absurd (by simpa using hk) (Ne.symm hki)] at this
  have hbot : B ⊓ submoduleFinsetDef_4 E = ⊥ := eq_bot_iff.2 fun v aux_sym_6589 => hsup v aux_sym_6589.1 (hmem v aux_sym_6589.2)
  have hrk := (h2 ι B (submoduleFinsetDef_4 E)).1
  rw [hbot, (h1.2.2.2.2 E).1, show finrankSubmoduleDef_9 (⊥ : Submodule ℤ (ι → ℤ)) = 0 from finrank_bot _ _] at hrk
  obtain ⟨r, hr, aux_sym_3246⟩ := (h2 ι (B ⊔ submoduleFinsetDef_4 E) B).2.2.2.1 (by omega)
  refine ⟨E, r, hr, hE, fun j => ?_⟩
  obtain ⟨b, hb, v, aux_sym_6589, hbv⟩ := Submodule.mem_sup.1 (aux_sym_3246 (Pi.single j 1))
  refine ⟨v, hmem v aux_sym_6589, ?_⟩
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at hbv
  rwa [← hbv, add_sub_cancel_right]

end Lattice

theorem exists_of_complex_lem_32 (aux_sym_6544 : AuxNs197) {α : Type} (x : α → ℂ) : Equivalence fun i k => ∃ N, complexDef_349 N (x i) (x k) :=
  ⟨fun i => ⟨1, aux_sym_6544.1 (x i)⟩, fun ⟨N, h⟩ => ⟨N, (aux_sym_6544.2.1 N _ _ h).1⟩, fun ⟨N, h⟩ ⟨M, h'⟩ =>
    (aux_sym_6544.2.2.1 N M _ _ _ h h').imp fun _ h => h.2⟩

theorem aux_iff_lem_2080 (u : ℂ) : IsAlgebraic ℚ u ↔ ∃ c : aux_sym_4014, algebraMap aux_sym_4014 ℂ c = u :=
  ⟨fun h => ⟨⟨u, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨c, h⟩ => h ▸ mem_algebraicClosure_iff.1 c.2⟩

def algHomComplexDef_20 : aux_sym_10665 →ₐ[ℂ] aux_sym_10006 := IsScalarTower.toAlgHom ℂ aux_sym_10665 aux_sym_10006

theorem aux_injective_lem_238 : Function.Injective algHomComplexDef_20 := IsFractionRing.injective aux_sym_10665 aux_sym_10006

def aux_sym_6737 (s : auxDef_1609) : aux_sym_10665 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : auxDef_1609 => ℂ) s).comp aux_sym_10665.val

theorem aux_eq_lem_13657 {f g : aux_sym_10665} (h : ∀ s, aux_sym_6737 s f = aux_sym_6737 s g) : f = g := Subtype.ext (funext h)

theorem complex_iff_lem_91 {f : aux_sym_10665} : aux_sym_8737 f ↔ ∃ c, algebraMap ℂ aux_sym_10665 c = f :=
  exists_congr fun _ => ⟨fun h => aux_eq_lem_13657 fun s => (h s).symm, fun h _ => h ▸ rfl⟩

theorem alg_hom_complex_eq_of_mvpoly_lem_5 {σ : Type} (f : σ → aux_sym_10665) (G : MvPolynomial σ aux_sym_4014) (s : auxDef_1609) :
    aux_sym_6737 s (eval₂ ((algebraMap ℂ aux_sym_10665).comp (algebraMap aux_sym_4014 ℂ)) f G) = aeval (fun i => (f i : auxDef_1609 → ℂ) s) G :=
  eval₂_comp_left (aux_sym_6737 s : aux_sym_10665 →+* ℂ) _ f G

theorem alg_hom_complex_eq_zero_of_mvpoly_lem {σ : Type} (f : σ → aux_sym_10665) (G : MvPolynomial σ aux_sym_4014)
    (h : ∀ s : auxDef_1609, aeval (fun i => (f i : auxDef_1609 → ℂ) s) G = 0) :
    eval₂ ((algebraMap ℂ aux_sym_10006).comp (algebraMap aux_sym_4014 ℂ)) (toM f) G = 0 := by
  have h1 : eval₂ ((algebraMap ℂ aux_sym_10665).comp (algebraMap aux_sym_4014 ℂ)) f G = 0 :=
    aux_eq_lem_13657 fun s => by rw [alg_hom_complex_eq_of_mvpoly_lem_5, h s, map_zero]
  have h2 := congrArg (algebraMap aux_sym_10665 aux_sym_10006) h1
  rwa [map_zero, eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2

end

end AuxNs6287.aux_sym_7729
