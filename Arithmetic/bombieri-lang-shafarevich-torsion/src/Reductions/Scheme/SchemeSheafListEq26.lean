import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem eq_of_scheme_sheaf_lem_320 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : aux_sym_2398 (J.comap f) μ = ∅) : aux_sym_2398 J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ aux_sym_2398 (J.comap f) μ := by
    rw [iff_of_sheaf_lem_16]
    exact le_trans ((iff_of_sheaf_lem_16 J μ (f.base y)).mp hx)
      (comap_le_of_scheme_sheaf_lem_20 f J y)
  rw [h] at hmem
  simp at hmem

theorem ne_of_scheme_sheaf_lem_10 {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro aux_sym_5952
  apply h
  subst aux_sym_5952
  simp

namespace AuxNs2242

theorem AuxNs327.aux_decl_30 {P : ℕ → Prop} {T : AuxNs6492.{u}} (h : AuxNs327 P T)
    {hinv : SchemeSheafListStruct6.{u}} {A : ℕ → AuxNs588.{u}} {B : AuxNs588.{u}}
    (hd : SchemeSheafRingHomStruct4 hinv P A B) : AuxNs327 P (AuxNs2495.aux_decl_30 T) := by
  refine ⟨?_, ?_, ?_, hd.fld_830 T h.valid⟩
  · have hdim := h.fld_1950
    rwa [← AuxNs2495.aux_eq_lem_6408 T] at hdim
  · intro x
    exact h.aux_sym_10154 x
  · exact h.fld_1585

section

variable (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
  (B : AuxNs588.{u})

theorem aux_iff_lem_768 (hd : SchemeSheafRingHomStruct4 hinv P A B) (T : AuxNs6492.{u}) (h : AuxNs327 P T)
    (d : AuxStruct155 T.scheme) :
    (d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary ↔
      d.AuxNs5738 T.aux_sym_535 (AuxNs3509.auxDef_710 T h.valid)
        (AuxNs3509.auxDef_11811 T) T.boundary) ∧
    (d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        aux_sym_2398 (d.schemeSheafComapDef_4 (AuxNs3509.auxDef_710 T h.valid)
            (AuxNs3509.auxDef_11811 T) i) (AuxNs3509.auxDef_11811 T) =
          aux_sym_2398 (d.schemeSheafComapDef_4 T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.fld_2769
  have h2 := hd.fld_2868
  unfold schemeSheafListDef_16 at h2
  have key := h2 T.base T.scheme T.aux_sym_535 T.ideal T.mult h.valid.one_le_mult
    ⟨(iff_of_sheaf_lem_2 T.ideal T.mult).mpr h.aux_sym_10154, h.fld_1585⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem aux_exists_lem_171 (h_step_14244 : AuxNs2545 hinv P A)
    (hd : SchemeSheafRingHomStruct4 hinv P A B) (T : AuxNs6492.{u}) (h : AuxNs327 P T) :
    ∃ (d : AuxStruct155 T.scheme)
      (hm : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary),
      AuxNs1146
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid)
          (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid hinv
            (auxDef_658 A (AuxNs2495.aux_decl_30 T))).toAuxStruct155.auxDef_203
          d.auxDef_203 ∧
        auxDef_12531 hinv A T =
          (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary hm).auxDef_2183 := by
  obtain ⟨d0, h_step_55703⟩ := h_step_14244.aux_sym_9318 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : AuxStruct155 (AuxNs2495.aux_decl_30 T).scheme,
        AuxNs2495.aux_sym_188 (AuxNs2495.aux_decl_30 T)
            (AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid)
            (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid hinv
              (auxDef_658 A (AuxNs2495.aux_decl_30 T))) = some e :=
    AuxNs3509.aux_eq_lem_8787 _ _ ⟨d0, h_step_55703⟩
  have hpb : AuxNs1146
      (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid)
      (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid hinv
        (auxDef_658 A (AuxNs2495.aux_decl_30 T))).toAuxStruct155.auxDef_203 d.auxDef_203 :=
    AuxNs3509.aux_lem_30164 _ _ hdesc
  have hm0 : d.AuxNs5738 (AuxNs2495.aux_decl_30 T).aux_sym_535
      (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid)
      (AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T))
      (AuxNs2495.aux_decl_30 T).boundary :=
    hd.aux_sym_8225 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd) d hpb
  have hm1 : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult (AuxNs2495.aux_decl_30 T).boundary :=
    ((aux_iff_lem_768 hinv P A B hd (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd) d).1).mpr hm0
  have hm : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary :=
    hd.fld_1784 T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact AuxNs3509.aux_lem_31625 hinv T (auxDef_658 A T) h.valid
    h.aux_ne_lem_120 (h.aux_decl_30 hd).valid d hdesc hm

theorem aux_eq_zero_lem_1807 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (h_step_7343 : P T.dim)
    (h_step_37313 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : aux_sym_2398 T.ideal T.mult = ∅) :
    (auxDef_12531 hinv A T).length = 0 := by
  have h1 : AuxNs2495.aux_sym_278 hinv T (auxDef_658 A T) = AuxNs2495.auxDef_8326 T :=
    AuxNs2495.aux_eq_lem_7615 hinv T (auxDef_658 A T) aux_sym_6589 hemp
  rw [aux_eq_lem_4175, h1, AuxNs3509.aux_eq_zero_lem_1187]

theorem aux_nonempty_lem_81 (h_step_14244 : AuxNs2545 hinv P A) (hd : SchemeSheafRingHomStruct4 hinv P A B)
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hdim : P T.dim)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (auxDef_12531 hinv A T).length) :
    (↑((auxDef_12531 hinv A T).center i).support :
      Set ↥((auxDef_12531 hinv A T).auxDef_136 i)).Nonempty := by
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · exfalso
    have hb : auxDef_12531 hinv A T = AuxNs2495.auxDef_8326 T :=
      AuxNs2495.aux_eq_lem_7615 hinv T (auxDef_658 A T) aux_sym_6589 hemp
    rw [hb, AuxNs3509.aux_eq_zero_lem_1187] at hi
    exact Nat.not_lt_zero i hi
  · have h : AuxNs327 P T := ⟨hdim, h_step_26621, Set.nonempty_iff_ne_empty.mpr hemp, aux_sym_6589⟩
    obtain ⟨d, hm, hpb, heq⟩ := aux_exists_lem_171 hinv P A B h_step_14244 hd T h
    have h_step_21029 : ∀ j : ℕ,
        j < (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid hinv
              (auxDef_658 A (AuxNs2495.aux_decl_30 T))).toAuxStruct155.auxDef_203.length →
        (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd).valid hinv
              (auxDef_658 A (AuxNs2495.aux_decl_30 T))).toAuxStruct155.auxDef_203.center j ≠ ⊤ := by
      intro j hj
      rw [AuxStruct155.aux_eq_lem_6695] at hj
      exact h_step_14244.aux_sym_3232 (AuxNs2495.aux_decl_30 T) (h.aux_decl_30 hd) j hj
    have h_step_16087 := hpb.lt_of_scheme_lem_9 h_step_21029
    rw [heq] at hi ⊢
    rw [AuxStruct155.aux_eq_lem_1208] at hi ⊢
    exact (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mpr (h_step_16087 i hi)

private theorem eq_of_scheme_sheaf_lem_112 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (aux_sym_10493 : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (t : AuxNs3839 q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (aux_sym_2075 : ∀ i < d.length, ∃ aux_sym_9057,
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * aux_sym_9057 = (d.schemeSheafComapDef_4 I m i).comap (d.map i))
    (hres : aux_sym_2398 (t.ideal t.length) m = ∅) :
    aux_sym_2398 (d.schemeSheafComapDef_4 I m d.length) m = ∅ := by
  have := aux_sym_10493
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.comapDef_16 D t.length le_rfl) :=
    AuxNs3839.surjective_of_comap_lem t D t.length le_rfl
  have aux_sym_8526 : t.ideal t.length
      = (d.schemeSheafComapDef_4 I m t.length).comap (t.comapDef_16 D t.length le_rfl) :=
    AuxNs3839.comap_eq_of_sheaf_lem_8 t D aux_sym_2075 t.length le_rfl
  have hlen : t.length = d.length := AuxNs3839.eq_of_comap_lem_6 t D
  have h0 : aux_sym_2398 ((d.schemeSheafComapDef_4 I m t.length).comap (t.comapDef_16 D t.length le_rfl)) m = ∅ := by
    rw [← aux_sym_8526]
    exact hres
  have h1 := eq_of_scheme_sheaf_lem_320 (t.comapDef_16 D t.length le_rfl)
    (d.schemeSheafComapDef_4 I m t.length) m h0
  rwa [hlen] at h1

theorem aux_lem_6632 (h_step_14244 : AuxNs2545 hinv P A) (hd : SchemeSheafRingHomStruct4 hinv P A B)
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hdim : P T.dim)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) :
    (auxDef_12531 hinv A T).auxDef_11702 := by
  rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390]
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · have h1 : AuxNs2495.aux_sym_278 hinv T (auxDef_658 A T) = AuxNs2495.auxDef_8326 T :=
      AuxNs2495.aux_eq_lem_7615 hinv T (auxDef_658 A T) aux_sym_6589 hemp
    rw [aux_eq_lem_4175, h1, AuxNs3509.aux_eq_zero_lem_1187, AuxNs4161.aux_sym_3230,
      hinv.aux_sym_2465, hemp, Set.preimage_empty]
  · have h : AuxNs327 P T := ⟨hdim, h_step_26621, Set.nonempty_iff_ne_empty.mpr hemp, aux_sym_6589⟩
    have h' : AuxNs327 P (AuxNs2495.aux_decl_30 T) := h.aux_decl_30 hd
    obtain ⟨d, hm, hpb, heq⟩ := aux_exists_lem_171 hinv P A B h_step_14244 hd T h
    rw [heq]
    simp only [AuxNs3839.aux_eq_lem_8688, AuxNs3839.aux_eq_lem_10399,
      AuxStruct155.aux_eq_lem_14326, AuxStruct155.aux_eq_lem_13671]
    have hm0 : d.AuxNs5738 (AuxNs2495.aux_decl_30 T).aux_sym_535
        (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h'.valid)
        (AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T))
        (AuxNs2495.aux_decl_30 T).boundary :=
      hd.aux_sym_8225 (AuxNs2495.aux_decl_30 T) h' d hpb
    have htc := (aux_iff_lem_768 hinv P A B hd (AuxNs2495.aux_decl_30 T) h' d).2
      ((aux_iff_lem_768 hinv P A B hd (AuxNs2495.aux_decl_30 T) h' d).1.mpr hm0) d.length le_rfl
    have D : AuxNs3524 (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h'.valid)
        (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) h'.valid hinv
          (auxDef_658 A (AuxNs2495.aux_decl_30 T))).auxDef_2183.toAuxStruct71 d.auxDef_203 := by
      rw [AuxNs3839.aux_eq_lem_1731]
      exact hpb.schemeDef_24
    have key : aux_sym_2398 (d.schemeSheafComapDef_4
        (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h'.valid)
        (AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T)) d.length)
        (AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T)) = ∅ :=
      eq_of_scheme_sheaf_lem_112 (hd.fld_1475 (AuxNs2495.aux_decl_30 T) h')
        (hd.aux_sym_3461 (AuxNs2495.aux_decl_30 T) h')
        (I := AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h'.valid)
        (m := AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T))
        (E := (AuxNs2495.aux_decl_30 T).boundary) (d := d)
        (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) h'.valid hinv
          (auxDef_658 A (AuxNs2495.aux_decl_30 T)))
        D hm0.aux_sym_1817 (h_step_14244.aux_sym_1737 (AuxNs2495.aux_decl_30 T) h')
    exact htc.symm.trans key

theorem aux_le_lem_390 (hd : SchemeSheafRingHomStruct4 hinv P A B) (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_7343 : P T.dim) (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (auxDef_12531 hinv A T).length)
    (x : ↥((auxDef_12531 hinv A T).auxDef_136 i)) :
    aux_sym_9990 ((auxDef_12531 hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T aux_sym_6589 h_step_26621 (auxDef_12531 hinv A T) i hi x

end

end AuxNs2242

end AuxNs6572
