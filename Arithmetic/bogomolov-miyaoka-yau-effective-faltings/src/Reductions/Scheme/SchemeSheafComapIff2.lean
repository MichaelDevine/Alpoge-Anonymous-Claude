import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem iff_of_scheme_sheaf_lem_31 {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro aux_sym_8036
    by_contra hc
    push Not at hc
    exact aux_sym_8036 ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem comap_iff_of_scheme_sheaf_lem_6 {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro aux_sym_5952
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, aux_sym_5952]
    simp
  · rintro rfl
    simp

namespace AuxStruct71

variable {X : Scheme.{u}}

theorem aux_eq_lem_8094 (s : AuxStruct71 X) (j : ℕ) :
    s.aux_decl_619.aux_sym_535 j = s.aux_sym_535 (s.auxDef_10513 j) := by
  have h0 : s.aux_decl_619.isoZero.hom = s.aux_sym_535 (s.auxDef_10513 0) := s.aux_eq_lem_2837
  rw [aux_eq_lem_8889, aux_eq_lem_8711, h0]
  exact s.aux_eq_lem_4611 (s.aux_mono_lem_88 (Nat.zero_le j))

theorem aux_lt_lem_395 (s : AuxStruct71 X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.aux_sym_10375 ∧ s.auxDef_10513 j = i := by
  have hex : ∃ n, i < s.auxDef_10513 n :=
    ⟨s.aux_sym_10375, by rw [s.aux_eq_lem_4846]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.auxDef_10513 n ∧ (∀ m, m < n → ¬ (i < s.auxDef_10513 m)) ∧ n ≤ s.aux_sym_10375 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.aux_eq_lem_4846]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.aux_eq_lem_5574 hn1) h
  | succ m =>
      have hmi : s.auxDef_10513 m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.aux_eq_lem_7593 hlt hn1) h

end AuxStruct71

namespace AuxNs1146

theorem of_scheme_lem_252 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 φ t s) :
    AuxNs3978 φ t.aux_decl_619 s := by
  obtain ⟨hlen, σ, aux_sym_6647, aux_sym_5024, aux_sym_4296⟩ := h
  have h_step_48114 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.aux_sym_535 i) (s.aux_sym_535 i) φ :=
    le_of_scheme_lem_16 φ t s t.length σ aux_sym_6647 aux_sym_5024
  have h_step_11727 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.aux_decl_44 hab) (s.aux_decl_44 hab) (σ a (hab.trans hb)) :=
    le_of_scheme_lem_56 t s t.length σ aux_sym_5024
  obtain ⟨e, he1, aux_sym_5187⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.aux_decl_619.length →
          (t.aux_decl_619.auxDef_136 i ≅ Limits.pullback φ (s.aux_sym_535 (t.auxDef_10513 i))),
        (∀ (i : ℕ) (hi : i ≤ t.aux_decl_619.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.aux_sym_535 (t.auxDef_10513 i))
              = t.aux_sym_535 (t.auxDef_10513 i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.aux_decl_619.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.aux_sym_535 (t.auxDef_10513 i))
              = σ (t.auxDef_10513 i)
                  (t.aux_le_lem_648 (show i ≤ t.aux_sym_10375 from hi))) := by
    refine ⟨fun i hi => ((h_step_48114 (t.auxDef_10513 i)
        (t.aux_le_lem_648 (show i ≤ t.aux_sym_10375 from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((h_step_48114 (t.auxDef_10513 i)
        (t.aux_le_lem_648 (show i ≤ t.aux_sym_10375 from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((h_step_48114 (t.auxDef_10513 i)
        (t.aux_le_lem_648 (show i ≤ t.aux_sym_10375 from hi))).flip).isoPullback_hom_snd
  refine ⟨t.auxDef_10513, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.aux_lt_lem_726 hi
    omega
  · intro i j _ hij
    exact t.aux_lem_11123 hij
  · exact t.aux_eq_lem_4846.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.aux_sym_535 i))).comap
        (((h_step_48114 i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((h_step_48114 i hi'.le).flip).isoPullback_hom_snd]
      exact (aux_sym_4296 i hi').symm
    rw [iff_of_scheme_sheaf_lem_31]
    constructor
    · intro aux_sym_8036
      refine t.aux_lt_lem_395 hi' ?_
      intro htop
      exact aux_sym_8036 ((comap_iff_of_scheme_sheaf_lem_6 _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.aux_ne_lem_16 hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.aux_eq_lem_8094]
  · intro i hi hr
    have aux_sym_6026 : t.auxDef_10513 (i + 1) ≤ t.length :=
      t.aux_le_lem_648 (show i + 1 ≤ t.aux_sym_10375 from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.eq_of_scheme_lem_6, he1, t.aux_eq_lem_6892 i]
      exact t.aux_eq_lem_4611 (t.aux_mono_lem_88 (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, aux_sym_5187, s.eq_of_scheme_lem_5, ← Category.assoc, aux_sym_5187,
        t.aux_eq_lem_6892 i]
      exact (h_step_11727 (t.auxDef_10513 i) (t.auxDef_10513 (i + 1))
        (t.aux_mono_lem_88 (Nat.le_succ i)) aux_sym_6026).w.symm
  · intro i hi
    rw [aux_sym_5187 i hi.le]
    exact aux_sym_4296 (t.auxDef_10513 i) (t.aux_lt_lem_726 hi)

end AuxNs1146

end AuxNs6572
