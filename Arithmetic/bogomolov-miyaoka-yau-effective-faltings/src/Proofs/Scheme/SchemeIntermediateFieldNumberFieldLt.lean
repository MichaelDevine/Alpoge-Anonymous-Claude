import Proofs.Scheme.SchemeIntermediateFieldRingHomEq
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq11
import Proofs.Scheme.SchemeNumberFieldFinrank3

noncomputable section
namespace aux_sym_5167.AuxNs2369
open CategoryTheory AlgebraicGeometry IntermediateField AuxNs409 AuxNs2369.aux_sym_126 AuxNs2369.aux_sym_126.AuxNs112

namespace SchemeIntermediateFieldNs
variable {E : Type} [Field E] [NumberField E]

theorem aux_sym_167 (b : AuxStruct341) {C : AuxNs2369 E} (g : C.aux_sym_2928 = 0) {W} (w : AuxNs934 (C := C) W) (y : Fin 3 → C.AuxStruct13)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).aux_decl_415).valuation (aux_sym_162 v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ aux_sym_5398 (y 2).aux_decl_415 ∧ _ :=
    ((b.aux_sym_5083 E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).aux_decl_415 = W (y k).aux_decl_415 → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).aux_decl_415).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).aux_decl_415 := by_contra fun n =>
      hk (ne _ _ (aux_lem_392 (aux_eq_lem_11191 hu) (w.base _) (w.base _) (aux_lem_23400 n) (aux_lem_23400 pole)))
    obtain ⟨a, ha⟩ := aux_exists_lem_69 (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.aux_sym_117 m').2 fun h =>
      (((b.fld_1671 C.X).1 _).2.2 _ m').1 h (((b.fld_667 E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (aux_lem_392 (aux_lem_21278 hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [aux_sym_6589, mul_div_cancel₀ _ n', sub_add_cancel]
  have h_step_54165 : v ∉ W (y 2).aux_decl_415 := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.aux_sym_1334 E C v h
    exact h_step_54165 (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).aux_decl_415).valuation v < 1
      rwa [aux_sym_6589, map_div₀, alg_hom_eq_lem_71 (w.base _) n, div_one]
    · change (W (y 1).aux_decl_415).valuation (v - 1) < 1
      rwa [aux_sym_6589, div_sub_one n', map_div₀, alg_hom_eq_lem_71 (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact aux_lem_23400 h_step_54165

theorem aux_decl_377 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (aux_sym_8463 : Transcendental F u) (aux_sym_5955 : Transcendental F v) (hu : F⟮u⟯ = ⊤) (aux_sym_6589 : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u aux_sym_8463).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v aux_sym_5955).trans (equivOfEq aux_sym_6589)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u aux_sym_8463
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v aux_sym_5955
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem aux_sym_369 (b : AuxStruct341) (c : AuxNs339) {C C' : AuxNs2369 E} (g : C.aux_sym_2928 = 0) (g' : C'.aux_sym_2928 = 0)
    (y : Fin 3 → C.AuxStruct13) (y' : Fin 3 → C'.AuxStruct13) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := AuxNs112.aux_decl_41 b.toAuxStruct43 C
  obtain ⟨W', w'⟩ := AuxNs112.aux_decl_41 b.toAuxStruct43 C'
  obtain ⟨v, t, top, h⟩ := aux_sym_167 b g w y hy
  obtain ⟨v', t', top', h'⟩ := aux_sym_167 b g' w' y' hy'
  obtain ⟨e, rfl⟩ := aux_decl_377 t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (aux_sym_162 v' k) = aux_sym_162 (e v') k := by fin_cases k <;> simp [aux_sym_162]
  have : (W (y k).aux_decl_415).comap (e : C'.field →+* C.field) = W' (y' k).aux_decl_415 := by
    refine aux_lem_392 (aux_eq_lem_14464 top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (aux_sym_162 v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (aux_sym_162 v' k)]
        refine aux_lem_23400 fun m => aux_lt_lem_1209 (u := e (aux_sym_162 v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : AuxStruct341) (c : AuxNs339) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : AuxNs2369 F}
    {C : AuxNs2369 E} (g₀ : C₀.aux_sym_2928 = 0) (g : C.aux_sym_2928 = 0) (y₀ : Fin 3 → C₀.AuxStruct13) (y : Fin 3 → C.AuxStruct13)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, schemeAlgHomDef p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).aux_decl_415) = Set.range fun k => (y k).aux_decl_415 := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.aux_sym_9413 F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := AuxNs112.aux_decl_41 b.toAuxStruct43 C₀
  have aux_sym_2072 : ∀ x, p (e x).aux_decl_415 = x.aux_decl_415 := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := aux_sym_369 b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← aux_sym_2072, ← aux_sym_2072 (y₀ k)]; exact congrArg (fun x : C'.AuxStruct13 => p x.aux_decl_415) h))
  have h₃ : ∀ k, f.hom (y k).aux_decl_415 = (e (y₀ k)).aux_decl_415 := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [schemeAlgHomDef] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (aux_sym_2072 _)).symm

end SchemeIntermediateFieldNs

theorem aux_lem_27104 (b : AuxStruct341) (c : AuxNs339) (split : numberFieldDef_155) (aux_sym_7810 : auxDef_8606) : auxDef_1826 := by
  classical
  obtain ⟨Φ, s, aux_sym_7363, aux_sym_3255, aux_sym_1070, H⟩ := aux_sym_7810
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.aux_sym_9413 _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.aux_sym_2928 = 0 → P.aux_sym_327 = 3 →
      Φ.schemeNumberFieldFinrankDef s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.aux_sym_2928 = 0 ∧ P.aux_sym_327 = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := SchemeIntermediateFieldNs.change b c g₁ ((((b.aux_sym_9413 _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := aux_sym_1070 ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.fld_1164 _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.fld_1164 _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, aux_sym_7363, aux_sym_3255, one_pos, aux_sym_1070, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem aux_lem_18043 (b : AuxStruct43) (S : AuxNs409.AuxNs5867) (split : numberFieldDef_155) : auxDef_1826 :=
  aux_lem_27104 (aux_sym_6007 S b) (AuxNs1656 (aux_sym_6007 S b)) split (aux_lem_25599 b S)

end aux_sym_5167.AuxNs2369
