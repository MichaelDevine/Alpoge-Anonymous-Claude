import Proofs.Polynomial.PolyLaurentSubmodule7
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq8
import Proofs.General.AuxDefs37
import Proofs.Scheme.SchemeIntermediateFieldNumberField29
import Proofs.NumberField.NumberFieldPlacePowerSeriesEq5

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem aux_lem_15996 {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : regularOff_2 j) : ∃ f, j f = a.1 := by
  have : regularOff_2 j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem aux_eq_zero_lem_1721 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : AuxNs409.AuxStruct43) {C : AuxNs2369 F}
include hG

theorem aux_lem_27159 {y : C.X} {f : C.field} (hf : f ≠ 0) (h : AuxNs4283 y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.aux_sym_9771 F C
  obtain ⟨h1, h2, -⟩ := hG.aux_sym_597 F C y _ (he y).1
  exact h2.2 fun ht => hf (aux_eq_zero_lem_1721 _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem aux_lem_17322 {y : C.X} {f : C.field} {c : F} (h : AuxNs4283 y (f - algebraMap F _ c)) :
    AuxNs4283 y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.aux_sym_9771 F C
  obtain ⟨h1, -⟩ := hG.aux_sym_597 F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (aux_eq_zero_lem_1721 _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem aux_sym_227 {x : C.AuxStruct13} {j} (hj : laurentAlgHomDef_15 x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').laurentIdealAlgHomDef j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (regularOff_2 j ⧸ J) ∧ 0 < finrank F (regularOff_2 j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, aux_sym_5952, h0, hr, hd⟩ := hG.aux_sym_3696 F (Pair.mk C x {z} h h') j hj
  have := AuxNs3697.AuxNs84.aux_lem_20417 hG.cells F _ _ J hA h0
  have aux_sym_8036 : J ≠ ⊤ := fun ht => by
    have h1 := (aux_sym_5952 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((aux_lem_17322 hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 aux_sym_8036
  have hp : 0 < finrank F (regularOff_2 j ⧸ J) := finrank_pos
  exact ⟨J, aux_sym_5952, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem aux_mem_lem_775 {P : Pair F} {j I} (hj : laurentAlgHomDef_15 P.x j) (hI : P.laurentIdealAlgHomDef j I) {z : P.C.X}
    (hz : z ≠ P.x.aux_decl_415) (h : ∀ f (a : regularOff_2 j), j f = a.1 → a ∈ I → AuxNs4283 z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.aux_sym_3696 F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := aux_lem_15996 j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := aux_lem_15996 j a
  have hc : IsClosed {z} := aux_lem_27159 hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, aux_sym_5952, -, -, hd'⟩ := hG.aux_sym_3696 F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := aux_lem_15996 j a
    rw [aux_sym_5952 f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun aux_sym_6589 => (hI f a hf).2 fun y hy => aux_sym_6589 y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := aux_sym_227 hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.aux_sym_327 = P.C.hom.residueDegree z + P.aux_sym_327 := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : AuxNs2369 E} {p : C'.X ⟶ P.C.X} {x' : C'.AuxStruct13}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (regularOff_2 j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : laurentAlgHomDef_15 x' j'
  ring : regularOff_2 j' = aux_sym_383 (regularOff_2 j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  aux_sym_597 : ∀ y f, AuxNs4283 y (i f) ↔ AuxNs4283 (p y) f
  fibre : ∀ y, p y = P.x.aux_decl_415 ↔ y = x'.aux_decl_415

theorem Lift.aux_eq_lem_230 {i j'} (L : Lift p x' j i j') {f} {a : regularOff_2 j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, aux_eq_lem_6792, h]

section
variable [NumberField F] [NumberField E] (hG : AuxNs409.AuxStruct43)
include hG

omit [NumberField E] in
theorem Lift.aux_iff_lem_47 {i j'} (L : Lift p x' j i j') (hj : laurentAlgHomDef_15 P.x j) (hI : P.laurentIdealAlgHomDef j I) {w : C'.X}
    (hw : w ≠ x'.aux_decl_415) : p w ∈ P.Δ ↔ ∀ f (a : regularOff_2 j), j f = a.1 → a ∈ I → AuxNs4283 w (i f) :=
  ⟨fun h f a hf ha => (L.aux_sym_597 w f).2 ((hI f a hf).1 ha _ h),
    fun h => aux_mem_lem_775 hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.aux_sym_597 w f).1 (h f a hf ha)⟩

variable (hE : laurentAlgHomDef_17)
include hE

theorem aux_lem_477 (hp : schemeAlgHomDef p) (hx : p x'.aux_decl_415 = P.x.aux_decl_415) (hj : laurentAlgHomDef_15 P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, h_step_20210, aux_sym_10286, h_step_49725⟩ := hG.fld_113 F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (h_step_20210 a).symm
  obtain ⟨-, e, he⟩ := hG.aux_sym_9771 E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance aux_sym_10286 j hj.1
  have h4 : ∀ y, p y = P.x.aux_decl_415 → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (h_step_49725 y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (h_step_49725 y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (eq_of_laurent_lem_20 _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.aux_decl_415).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem alg_hom_eq_zero_lem_2 {n : ℕ} (σ : P.AuxStruct11 E n) (hj : laurentAlgHomDef_15 P.x j) (hI : P.laurentIdealAlgHomDef j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → regularOff_2 j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, AuxNs1041 j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := aux_lem_477 hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).aux_decl_415 ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have aux_sym_6589 : ∀ k, AuxNs1041 j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), aux_sym_6589,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := aux_lem_15996 j a
  exact (aux_lem_17322 hG (aux_sym_6589 k _ _ (L.aux_eq_lem_230 hf))).1 ((L.aux_sym_597 _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem aux_lem_9180 (hG : AuxNs409.AuxStruct43) (hE : laurentAlgHomDef_17) : numberFieldDef_155 := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.aux_sym_6148 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.aux_sym_3696 F P j hj
  have hfin := AuxNs3697.AuxNs84.aux_lem_20417 hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, h_step_36782, -, -, h_step_45523, hk₀, -⟩ := AuxNs3697.AuxNs84.aux_lem_17275 F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := AuxNs5246.AuxNs3093.of_number_field_lem_71 F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (regularOff_2 j ⧸ I)) → regularOff_2 j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (alg_hom_injective_lem_2 M).comp h_step_45523, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := aux_lem_15996 j a₀
  have aux_sym_706 : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, aux_sym_6589, hz⟩ := alg_hom_eq_zero_lem_2 hG hE σ hj hI
    refine le_antisymm (by simpa using aux_lem_451 (I := I) ((aux_injective_lem_165 L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = aux_decl_44 L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := aux_surjective_lem_19 hA.2.1 L.ring (ψ k)
      have aux_sym_5952 : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← aux_eq_lem_4436, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.aux_sym_1868 E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => aux_sym_706 (by
        have h1 := aux_sym_5952 a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.aux_eq_lem_230 hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := aux_lem_15996 j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.aux_iff_lem_47 hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.aux_eq_lem_230 hg)).1 (aux_sym_5952 a ha) w hw)
        exact (aux_lem_17322 hG (aux_sym_6589 l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.aux_sym_9413 F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).aux_decl_415 = P.x.aux_decl_415 := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := aux_lem_477 hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => aux_surjective_lem_19 hA.2.1 L.ring (ψ k)
  have aux_sym_6589 : ∀ k, AuxNs1041 j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.aux_decl_415 ≠ (e₀ P.x).aux_decl_415 := fun k h =>
    (e.symm (χ k)).2 ((hG.fld_705 M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).aux_decl_415 := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.aux_iff_lem_47 hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using aux_lem_27159 hG ((map_ne_zero i).2 aux_sym_706) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).aux_decl_415 ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, aux_sym_5952, -, h_step_27904, h_step_49881, h_step_15218, -⟩ := aux_sym_227 hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := AuxNs3697.AuxNs84.aux_lem_17275 M _ J h_step_27904 h_step_49881
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := aux_lem_28745 (I := I) ((alg_hom_injective_lem_2 N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := aux_decl_44 L.ring (θ ⟨0, h_step_15218⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := aux_lem_15996 j a
        exact hθ _ _ ((aux_sym_5952 _ _ (L.aux_eq_lem_230 hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, h_step_15218⟩ = (Algebra.ofId M N).comp (χ k) := aux_injective_lem_165 L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (aux_mem_lem_775 hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above aux_sym_5952 (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, h_step_15218⟩ b hb
    rw [h3] at h4
    exact (aux_lem_17322 hG (aux_sym_6589 k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.aux_iff_lem_47 hG hj hI (hy k)).2 fun f a hf ha => (aux_lem_17322 hG (aux_sym_6589 k _ _ (L.aux_eq_lem_230 hf))).2 ?_
    rw [← aux_eq_lem_4436, hχ, hk k a ha]

theorem aux_lem_13853 : AuxNs5238 → AuxNs409.AuxStruct43 → AuxNs409.AuxNs5867 → numberFieldDef_155 := fun s hG _ =>
  aux_lem_9180 hG (s.fld_2232 hG.toAuxStruct184 (s.fld_280 hG.toAuxStruct184))

end aux_sym_5167.AuxNs2369.aux_sym_126
