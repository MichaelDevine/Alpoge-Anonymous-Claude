import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComapLe7
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafIdeal14
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section complexDistDef_7

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def AuxNs4161.sheafComapDef_2 (t : AuxNs4161 p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      aux_decl_96 ((AuxNs4161.sheafComapDef_2 t N c i).comap (t.aux_sym_1013 i)) (t.aux_decl_737 i) c

@[simp]
theorem AuxNs4161.comap_eq_of_sheaf_lem_11 (t : AuxNs4161 p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : AuxNs4161.sheafComapDef_2 t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem AuxNs4161.comap_of_sheaf_lem_5 (t : AuxNs4161 p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    AuxNs4161.sheafComapDef_2 t N c (i + 1) =
      aux_decl_96 ((AuxNs4161.sheafComapDef_2 t N c i).comap (t.aux_sym_1013 i)) (t.aux_decl_737 i) c :=
  rfl

def AuxNs4161.sheafComapDef_10 (t : AuxNs4161 p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.auxDef_136 i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      aux_decl_96 ((AuxNs4161.sheafComapDef_10 t M a c i).comap (t.aux_sym_1013 i) * t.aux_decl_737 i ^ c)
        (t.aux_decl_737 i) a

@[simp]
theorem AuxNs4161.comap_eq_of_sheaf_lem_12 (t : AuxNs4161 p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : AuxNs4161.sheafComapDef_10 t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem AuxNs4161.comap_of_sheaf_lem_16 (t : AuxNs4161 p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    AuxNs4161.sheafComapDef_10 t M a c (i + 1) =
      aux_decl_96 ((AuxNs4161.sheafComapDef_10 t M a c i).comap (t.aux_sym_1013 i) * t.aux_decl_737 i ^ c)
        (t.aux_decl_737 i) a :=
  rfl

end complexDistDef_7

section h_step_5555

theorem le_of_sheaf_lem_29 {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞)) :
    (T.sheaf_aux_2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).AuxNs91 ∧
      ∀ x : ↥T.scheme, aux_sym_9990 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      aux_sym_9990 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    le_of_scheme_sheaf_lem_87 T.base T.aux_sym_535 N T.ideal T.mult s h_step_26621 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : aux_sym_9990 T.ideal x = 0 := (iff_of_sheaf_lem_6 T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (iff_of_sheaf_lem_11 (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [eq_of_scheme_sheaf_lem_237 T.base T.aux_sym_535 N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * aux_sym_9990 T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : AuxNs2963 (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [iff_of_scheme_sheaf_lem]
    intro Z aux_sym_5944 h_step_6584
    exact (iff_of_scheme_sheaf_lem T.ideal).1 hT.fld_1223 Z aux_sym_5944 (h_step_6584.trans hsub)
  have h_step_5457 : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           fld_2769 := hT.fld_2769
           fld_1223 := hnz
           one_le_mult := h_step_5457
           fld_16 := hT.fld_16
           smooth := hT.smooth
           aux_sym_2968 := hT.aux_sym_2968 }, hle⟩

theorem le_of_sheaf_lem_13 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞))
    (t : AuxNs4161 T.aux_sym_535 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        AuxNs4161.sheafComapDef_2 t N s i ^ T.mult ⊔
          AuxNs4161.sheafComapDef_9 t T.ideal T.mult i ^ s ∧
      AuxNs6137 (t.boundary i) (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i)
        (AuxNs4161.sheafComapDef_10 t M T.mult s i) (AuxNs4161.sheafComapDef_2 t N s i) ∧
      ∀ x ∈ aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) T.mult,
        aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have h_step_24737 : schemeSheafDef_80.{u} := aux_lem_22218
  have h_step_54523 : schemeSheafComapDef_17.{u} :=
    aux_lem_12436 hG.fld_1983
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (le_of_sheaf_lem_29 hT hs h_step_26621).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = AuxNs4161.sheafComapDef_2 t N s j ^ T.mult ⊔
          AuxNs4161.sheafComapDef_9 t T.ideal T.mult j ^ s ∧
        AuxNs6137 (t.boundary j) (AuxNs4161.sheafComapDef_9 t T.ideal T.mult j)
          (AuxNs4161.sheafComapDef_10 t M T.mult s j) (AuxNs4161.sheafComapDef_2 t N s j) ∧
        ∀ x ∈ aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult j) T.mult,
          aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.aux_sym_3230, AuxNs4161.comap_eq_of_sheaf_lem_11, AuxNs4161.comap_eq_of_sheaf_lem_16,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
            Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
        · rw [t.boundary_zero, AuxNs4161.comap_eq_of_sheaf_lem_16, AuxNs4161.comap_eq_of_sheaf_lem_12,
            AuxNs4161.comap_eq_of_sheaf_lem_11]
          exact hsplit.sheaf_list_lem t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 (T.ideal.comap t.isoZero.hom) x :=
            (iff_of_sheaf_lem_16 _ _ _).1 hx
          rw [comap_eq_of_scheme_sheaf_lem_216] at h1
          have h2 := h_step_26621 _ ((iff_of_sheaf_lem_16 _ _ _).2 h1)
          show aux_sym_9990 (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [comap_eq_of_scheme_sheaf_lem_216]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : AuxNs5124 (t.aux_sym_1013 n) (t.center n) := t.aux_lem_28122 n hn'
        have h_step_36500 : schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) = t.aux_decl_737 n := by
          rw [AuxNs4161.comap_eq_lem_22, comap_eq_of_scheme_sheaf_lem_77]
        have h_step_5459 : AuxNs5008 (t.aux_decl_737 n) := by
          rw [← h_step_36500]
          exact of_scheme_sheaf_lem_269 hbl
        have h_step_30236 := AuxNs6492.AuxNs91.aux_sym_217 h_step_24737 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (AuxNs4161.schemeDef_142 t n) :=
          AuxNs4161.aux_lem_15163 h_step_24737 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (AuxNs4161.schemeDef_142 t (n + 1)) :=
          AuxNs4161.aux_lem_15163 h_step_24737 hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.auxDef_136 (n + 1)) :=
          AuxNs4161.aux_lem_2317 h_step_24737 hT' t (n + 1) hn
        have h_step_32778 : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ AuxNs4161.schemeDef_142 t n) := by
          rw [AuxNs4161.aux_eq_lem_10800]
          exact t.aux_sym_4760 n hn'
        have h_step_48006 : AuxNs3933 (AuxNs4161.schemeDef_142 t n) (t.center n) (t.boundary n) := by
          rw [AuxNs4161.aux_eq_lem_10800]
          exact t.aux_sym_2162 n hn'
        have hcos : aux_sym_2398 (t.ideal n) (T.mult * s)
            = aux_sym_2398 (AuxNs4161.sheafComapDef_2 t N s n) s ∩
              aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact eq_of_scheme_sheaf_lem_386 T.base (AuxNs4161.schemeDef_142 t n) _ _ hm hs
        have h_step_8684 : ∀ x ∈ (t.center n).support,
            aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.fld_1330 n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((iff_of_sheaf_lem_16 _ _ _).1 hx1.1)
        have h_step_18094 : (↑(t.center n).support : Set ↥(t.auxDef_136 n))
            ⊆ aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.fld_1330 n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have h_step_39703 : AuxNs4161.sheafComapDef_9 t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          le_of_scheme_sheaf_lem_56 (AuxNs4161.schemeDef_142 t n) (t.center n) _ (t.boundary n)
            h_step_48006 T.mult h_step_18094
        have h_step_590 : AuxNs4161.sheafComapDef_2 t N s n ≤ t.center n ^ s := by
          refine le_of_scheme_sheaf_lem_56 (AuxNs4161.schemeDef_142 t n) (t.center n) _
            (t.boundary n) h_step_48006 s ?_
          intro x hx
          exact (iff_of_sheaf_lem_16 _ _ _).2 (le_of_eq (h_step_8684 x hx).symm)
        have h_step_3120 : ∃ B : (t.auxDef_136 (n + 1)).IdealSheafData, t.aux_decl_737 n ^ T.mult * B
            = (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n).comap (t.aux_sym_1013 n) := by
          refine (h_step_5459.pow T.mult).aux_lem_20534 ?_
          rw [← h_step_36500]
          exact comap_le_of_sheaf_lem_2 (t.aux_sym_1013 n) h_step_39703
        have h_step_15855 : ∃ B : (t.auxDef_136 (n + 1)).IdealSheafData, t.aux_decl_737 n ^ s * B
            = (AuxNs4161.sheafComapDef_2 t N s n).comap (t.aux_sym_1013 n) := by
          refine (h_step_5459.pow s).aux_lem_20534 ?_
          rw [← h_step_36500]
          exact comap_le_of_sheaf_lem_2 (t.aux_sym_1013 n) h_step_590
        have h_step_25010 : t.aux_decl_737 n ^ T.mult *
            AuxNs4161.sheafComapDef_9 t T.ideal T.mult (n + 1)
            = (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n).comap (t.aux_sym_1013 n) := by
          rw [AuxNs4161.comap_of_sheaf_lem_12]
          exact eq_of_scheme_sheaf_lem_369 _ _ _ h_step_3120
        have h_step_31755 : t.aux_decl_737 n ^ s * AuxNs4161.sheafComapDef_2 t N s (n + 1)
            = (AuxNs4161.sheafComapDef_2 t N s n).comap (t.aux_sym_1013 n) := by
          rw [AuxNs4161.comap_of_sheaf_lem_5]
          exact eq_of_scheme_sheaf_lem_369 _ _ _ h_step_15855
        have h_step_19905 : schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ T.mult *
            AuxNs4161.sheafComapDef_9 t T.ideal T.mult (n + 1)
            = (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n).comap (t.aux_sym_1013 n) := by
          rw [h_step_36500]
          exact h_step_25010
        have h_step_22201 : schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ s *
            AuxNs4161.sheafComapDef_2 t N s (n + 1)
            = (AuxNs4161.sheafComapDef_2 t N s n).comap (t.aux_sym_1013 n) := by
          rw [h_step_36500]
          exact h_step_31755
        have h_step_54370 : ∃ aux_sym_2428 : (t.auxDef_136 (n + 1)).IdealSheafData,
            schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ T.mult * aux_sym_2428
              = (AuxNs4161.sheafComapDef_10 t M T.mult s n).comap (t.aux_sym_1013 n) *
                schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ s :=
          sheaf_comap_eq_of_scheme_lem hG _ h_step_30236 (t.center n) h_step_32778 h_step_48006 _
            (t.aux_sym_1013 n) hbl _ _ _ T.mult s ih2 h_step_18094 h_step_8684 _ h_step_19905 _ h_step_22201
        have h_step_28420 : t.aux_decl_737 n ^ T.mult * AuxNs4161.sheafComapDef_10 t M T.mult s (n + 1)
            = (AuxNs4161.sheafComapDef_10 t M T.mult s n).comap (t.aux_sym_1013 n) *
              t.aux_decl_737 n ^ s := by
          rw [AuxNs4161.comap_of_sheaf_lem_16]
          refine eq_of_scheme_sheaf_lem_369 _ _ _ ?_
          obtain ⟨aux_sym_2428, h_step_10688⟩ := h_step_54370
          refine ⟨aux_sym_2428, ?_⟩
          rw [← h_step_36500]
          exact h_step_10688
        have h_step_40048 : schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ T.mult *
            AuxNs4161.sheafComapDef_10 t M T.mult s (n + 1)
            = (AuxNs4161.sheafComapDef_10 t M T.mult s n).comap (t.aux_sym_1013 n) *
              schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n) ^ s := by
          rw [h_step_36500]
          exact h_step_28420
        refine ⟨?_, ?_, ?_⟩
        · have h_step_43409 : t.aux_decl_737 n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.aux_sym_1013 n) := by
            rw [← h_step_36500]
            exact t.fld_2193 n hn'
          have h_step_36715 : t.aux_decl_737 n ^ (T.mult * s) * t.ideal (n + 1)
              = t.aux_decl_737 n ^ (T.mult * s) *
                (AuxNs4161.sheafComapDef_2 t N s (n + 1) ^ T.mult ⊔
                  AuxNs4161.sheafComapDef_9 t T.ideal T.mult (n + 1) ^ s) := by
            rw [h_step_43409, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
              Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← h_step_31755, ← h_step_25010, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (h_step_5459.pow (T.mult * s)).aux_eq_lem_5972 h_step_36715
        · rw [t.fld_44 n hn']
          exact list_of_scheme_sheaf_lem_2 hG _ h_step_30236 (t.center n) h_step_32778 h_step_48006 _
            (t.aux_sym_1013 n) hbl _ _ _ T.mult s ih2 h_step_18094 h_step_8684 _ h_step_19905 _ h_step_22201 _ h_step_40048
        · intro x hx
          by_cases hxE : x ∈ (schemeSheafComapDef_21 (t.aux_sym_1013 n) (t.center n)).support
          · exact hG.fld_2352 _ h_step_30236 (t.center n) h_step_32778 h_step_48006 _
              (t.aux_sym_1013 n) hbl _ s h_step_8684 _ h_step_22201 x hxE
          · have hcs : aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.aux_sym_1013 n) ⁻¹'
                  aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n) T.mult :=
              subset_of_scheme_sheaf_lem_19 h_step_54523 _ h_step_30236 (t.center n) _ (t.aux_sym_1013 n)
                hbl _ T.mult h_step_18094 _ h_step_19905 T.mult le_rfl
            have hxP : (t.aux_sym_1013 n) x ∈
                aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult n) T.mult := hcs hx
            have h_step_20751 := ih3 _ hxP
            have hoff := hG.fld_1983.fld_2101 _ h_step_30236 _
              (t.aux_sym_1013 n) (t.center n) hbl x hxE (AuxNs4161.sheafComapDef_2 t N s n)
            have h_step_18213 : aux_sym_9990 ((AuxNs4161.sheafComapDef_2 t N s n).comap (t.aux_sym_1013 n)) x
                = aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s n) ((t.aux_sym_1013 n) x) := hoff
            have hx0 : aux_sym_9990 (t.aux_decl_737 n) x = 0 := by
              rw [← h_step_36500]
              exact (iff_of_sheaf_lem_6 _ _).2 hxE
            have h_step_3339 :
                aux_sym_9990 ((AuxNs4161.sheafComapDef_2 t N s n).comap (t.aux_sym_1013 n)) x
                  = aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s (n + 1)) x := by
              rw [← h_step_31755, eq_of_scheme_sheaf_lem_206 T.base (AuxNs4161.schemeDef_142 t (n + 1)),
                eq_of_scheme_sheaf_lem_332 T.base (AuxNs4161.schemeDef_142 t (n + 1)), hx0, mul_zero, zero_add]
            rw [← h_step_3339, h_step_18213]
            exact h_step_20751
  exact key i hi

theorem sheaf_comap_eq_lem_3 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞))
    (t : AuxNs4161 T.aux_sym_535 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.auxDef_136 i)) ⊆
        aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.auxDef_136 (i + 1)).IdealSheafData,
        t.aux_decl_737 i ^ T.mult * A =
          (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i).comap (t.aux_sym_1013 i)) ∧
      (∃ B : (t.auxDef_136 (i + 1)).IdealSheafData,
        t.aux_decl_737 i ^ s * B =
          (AuxNs4161.sheafComapDef_2 t N s i).comap (t.aux_sym_1013 i)) ∧
      (∃ C : (t.auxDef_136 (i + 1)).IdealSheafData,
        t.aux_decl_737 i ^ T.mult * C =
          (AuxNs4161.sheafComapDef_10 t M T.mult s i).comap (t.aux_sym_1013 i) *
            t.aux_decl_737 i ^ s) := by
  classical
  have h_step_24737 : schemeSheafDef_80.{u} := aux_lem_22218
  have h_step_37502 : (T.sheaf_aux_2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).AuxNs91 :=
    (le_of_sheaf_lem_29 hT hs h_step_26621).1
  have h_step_29544 : ((T.sheaf_aux_2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).aux_sym_217 t i).AuxNs91 :=
    AuxNs6492.AuxNs91.aux_sym_217 h_step_24737 h_step_37502 t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.schemeDef_142 i) :=
    AuxNs4161.aux_lem_15163 h_step_24737 h_step_37502 t i (le_of_lt hi)
  have h_step_16721 : AlgebraicGeometry.IsNoetherian (t.auxDef_136 (i + 1)) :=
    AuxNs4161.aux_lem_2317 h_step_24737 h_step_37502 t (i + 1) hi
  obtain ⟨h_step_5572, h_step_5162, h_step_26889⟩ :=
    le_of_sheaf_lem_13 hG hT hsplit hs h_step_26621 t i (le_of_lt hi)
  have h_step_36500 : t.aux_decl_737 i = schemeSheafComapDef_21 (t.aux_sym_1013 i) (t.center i) := by
    rw [AuxNs4161.comap_eq_lem_22, comap_eq_of_scheme_sheaf_lem_77]
  have hbl : AuxNs5124 (t.aux_sym_1013 i) (t.center i) := t.aux_lem_28122 i hi
  have h_step_50354 : AuxNs3933 (t.schemeDef_142 i) (t.center i) (t.boundary i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact t.aux_sym_2162 i hi
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.schemeDef_142 i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact t.aux_sym_4760 i hi
  have key : ∀ x ∈ (t.center i).support,
      aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ aux_sym_9990 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ aux_sym_9990 (t.ideal i) x :=
      (iff_of_sheaf_lem_16 _ _ _).1 (t.fld_1330 i hi hx)
    rw [h_step_5572, eq_of_scheme_sheaf_lem_237 T.base (t.schemeDef_142 i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h_step_48525 : (s : ℕ∞) ≤ aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s i) x :=
      (aux_iff_lem_1390 hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ aux_sym_9990 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) x := by
      refine (aux_iff_lem_1390 hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (h_step_26889 x ((iff_of_sheaf_lem_16 _ _ _).2 h2')) h_step_48525, h2'⟩
  have h_step_18094 : (↑(t.center i).support : Set ↥(t.auxDef_136 i)) ⊆
      aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (iff_of_sheaf_lem_16 _ _ _).2 (key x hx).2
  have h_step_8684 : (↑(t.center i).support : Set ↥(t.auxDef_136 i)) ⊆
      aux_sym_2398 (AuxNs4161.sheafComapDef_2 t N s i) s := by
    intro x hx
    exact (iff_of_sheaf_lem_16 _ _ _).2 (le_of_eq (key x hx).1.symm)
  have h_step_39703 : AuxNs4161.sheafComapDef_9 t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    le_of_scheme_sheaf_lem_56 (t.schemeDef_142 i) (t.center i)
      (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) (t.boundary i) h_step_50354 T.mult h_step_18094
  have h_step_590 : AuxNs4161.sheafComapDef_2 t N s i ≤ t.center i ^ s :=
    le_of_scheme_sheaf_lem_56 (t.schemeDef_142 i) (t.center i)
      (AuxNs4161.sheafComapDef_2 t N s i) (t.boundary i) h_step_50354 s h_step_8684
  obtain ⟨B', hB', -⟩ := sheaf_comap_eq_lem_2 (t.aux_sym_1013 i) (t.center i)
    (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) T.mult hbl h_step_39703
  obtain ⟨A', hA', -⟩ := sheaf_comap_eq_lem_2 (t.aux_sym_1013 i) (t.center i)
    (AuxNs4161.sheafComapDef_2 t N s i) s hbl h_step_590
  obtain ⟨C', hC'⟩ := sheaf_comap_eq_of_scheme_lem hG _ h_step_29544
    (t.center i) aux_sym_4595 h_step_50354 (t.auxDef_136 (i + 1)) (t.aux_sym_1013 i) hbl
    (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i)
    (AuxNs4161.sheafComapDef_10 t M T.mult s i)
    (AuxNs4161.sheafComapDef_2 t N s i) T.mult s h_step_5162 h_step_18094
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, h_step_18094, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [h_step_36500]
    exact hB'
  · rw [h_step_36500]
    exact hA'
  · rw [h_step_36500]
    exact hC'

private theorem eq_of_scheme_sheaf_lem_130 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    AuxNs4161.sheafComapDef_9 s I m i
      = ((AuxNs3839.aux_decl_829 s).toAuxStruct155).schemeSheafComapDef_4 I m i := by
  induction i with
  | zero =>
      exact (AuxStruct155.comap_eq_of_scheme_sheaf_lem_220 ((AuxNs3839.aux_decl_829 s).toAuxStruct155) I m).symm
  | succ n ih =>
      have h2 := AuxStruct155.comap_of_scheme_sheaf_lem_99 ((AuxNs3839.aux_decl_829 s).toAuxStruct155) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun h_step_44061 : (s.auxDef_136 n).IdealSheafData =>
          aux_decl_96 (h_step_44061.comap (s.aux_sym_1013 n)) (s.aux_decl_737 n) m) ih

private theorem comap_eq_of_sheaf_lem_24 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs4161 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (AuxNs4161.sheafComapDef_9 s I m i).comap (s.aux_sym_1013 i)
      = (((AuxNs3839.aux_decl_829 s).toAuxStruct155).schemeSheafComapDef_4 I m i).comap
          (((AuxNs3839.aux_decl_829 s).toAuxStruct155).map i) :=
  congrArg (fun h_step_44061 : (s.auxDef_136 i).IdealSheafData => h_step_44061.comap (s.aux_sym_1013 i))
    (eq_of_scheme_sheaf_lem_130 s I m i)

theorem of_sheaf_lem_43 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) {M N : T.scheme.IdealSheafData}
    (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞))
    (t : AuxNs4161 T.aux_sym_535 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (AuxNs3839.aux_decl_829 t).toAuxStruct155.AuxNs5738 T.aux_sym_535 T.ideal T.mult
      T.boundary := by
  have aux_sym_6294 := (AuxNs3839.aux_decl_829 t).of_scheme_sheaf_lem_259
  refine ⟨?_, ?_, aux_sym_6294.aux_sym_4760, aux_sym_6294.aux_sym_2162⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (sheaf_comap_eq_lem_3 hG hT hsplit hs h_step_26621 t i hi').2.2.1
    exact ⟨A, hA.trans (comap_eq_of_sheaf_lem_24 t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (sheaf_comap_eq_lem_3 hG hT hsplit hs h_step_26621 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ aux_sym_9990 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) x :=
      (iff_of_sheaf_lem_16 _ _ _).1 (hsub hx)
    have he : aux_sym_9990 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult i) x
        = aux_sym_9990 (((AuxNs3839.aux_decl_829 t).toAuxStruct155).schemeSheafComapDef_4 T.ideal T.mult i) x :=
      congrArg (fun h_step_44061 : (t.auxDef_136 i).IdealSheafData => aux_sym_9990 h_step_44061 x)
        (eq_of_scheme_sheaf_lem_130 t T.ideal T.mult i)
    exact (iff_of_sheaf_lem_16 _ _ _).2 (he ▸ h1)

theorem of_sheaf_lem_6 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}}
    (hT : T.AuxNs91) {M N : T.scheme.IdealSheafData}
    (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞))
    (t : AuxNs4161 T.aux_sym_535 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.auxDef_136 t.length) (t.schemeDef_142 t.length)
      (AuxNs4161.sheafComapDef_9 t T.ideal T.mult t.length) (t.boundary t.length)).AuxNs91) :
    sheafListDef_9 (t.boundary t.length)
        (AuxNs4161.sheafComapDef_9 t T.ideal T.mult t.length) =
        AuxNs4161.sheafComapDef_2 t N s t.length ∧
      sheafListDef_10 (t.boundary t.length)
        (AuxNs4161.sheafComapDef_9 t T.ideal T.mult t.length) =
        AuxNs4161.sheafComapDef_10 t M T.mult s t.length := by
  have h_step_42239 := (le_of_sheaf_lem_13 hG hT hsplit hs h_step_26621 t t.length le_rfl).2.1
  exact ⟨hG.eq_of_sheaf_lem_54 _ hTop _ _ h_step_42239, hG.eq_of_sheaf_lem_49 _ hTop _ _ h_step_42239⟩

theorem lt_of_sheaf_lem_6 (hG : AuxNs4678.{u}) {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {M N : T.scheme.IdealSheafData} (hsplit : AuxNs6137 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_26621 : ∀ x ∈ aux_sym_2398 T.ideal T.mult, aux_sym_9990 N x ≤ (s : ℕ∞))
    (t : AuxNs4161 T.aux_sym_535 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : aux_sym_2398 (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ aux_sym_2398 (AuxNs4161.sheafComapDef_9 t T.ideal T.mult t.length) T.mult,
      aux_sym_9990 (AuxNs4161.sheafComapDef_2 t N s t.length) x < (s : ℕ∞) := by
  classical
  have h_step_24737 : schemeSheafDef_80.{u} := aux_lem_22218
  have h_step_37502 : (T.sheaf_aux_2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).AuxNs91 :=
    (le_of_sheaf_lem_29 hT hs h_step_26621).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.schemeDef_142 t.length) :=
    AuxNs4161.aux_lem_15163 h_step_24737 h_step_37502 t t.length le_rfl
  obtain ⟨h_step_30888, -, -⟩ := le_of_sheaf_lem_13 hG hT hsplit hs h_step_26621 t t.length le_rfl
  rw [h_step_30888] at hempty
  exact (iff_of_scheme_sheaf_lem_25 T.base (t.schemeDef_142 t.length)
      (AuxNs4161.sheafComapDef_2 t N s t.length)
      (AuxNs4161.sheafComapDef_9 t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end h_step_5555

end AuxNs6572

end
