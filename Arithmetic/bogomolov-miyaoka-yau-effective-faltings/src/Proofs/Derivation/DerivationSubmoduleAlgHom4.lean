import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.DerivationSubmoduleNs4

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

def submoduleDef_131 (hL : AuxNs2638) (P : aux_sym_9762 k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.aux_decl_218 n f}
  add_mem' ha hb := hL.aux_sym_3120 k F P n _ _ ha hb
  zero_mem' := P.aux_sym_10205 n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1816 hL.fld_124 c) hf

theorem aux_iff_lem_686 (hL : AuxNs2638) (P : aux_sym_9762 k F) (n : ℤ) (f : F) :
    f ∈ submoduleDef_131 hL P n ↔ P.aux_decl_218 n f := Iff.rfl

theorem aux_ne_zero_lem_689 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.aux_sym_61 a = n) (hb : P.aux_decl_218 (n + 1) b) : a + b ≠ 0 ∧ P.aux_sym_61 (a + b) = n := by
  have hsum : P.aux_decl_218 n (a + b) :=
    hL.aux_sym_3120 k F P n _ _ (Or.inr ha.ge) (P.aux_lem_27824 (by omega) hb)
  have aux_sym_8036 : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.aux_sym_7075 hL.aux_sym_7194 hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨aux_sym_8036, ?_⟩
  rcases hsum with h | h
  · exact absurd h aux_sym_8036
  by_contra hlt
  have h2 : P.aux_decl_218 (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.aux_decl_218 (n + 1) a := by simpa using P.aux_sym_3675 hL.aux_sym_7194 hL.aux_sym_3120 h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem alg_hom_eq_zero_lem_31 (hL : AuxNs2638) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (a : k) (i : ℤ) :
    P.aux_decl_4 z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.fld_1145 k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.aux_sym_10205 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem aux_eq_lem_8775 (hL : AuxNs2638) (Φ : Frame k F) (P : aux_sym_9762 k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.aux_sym_61 g) (hK : Φ.K P = 0) : P.aux_sym_61 g = 1 := by
  have : CharZero k := AuxNs699.fld_2218 (k := k) (F := F)
  have hz := P.aux_eq_lem_12895 hL.fld_1474
  obtain ⟨hDz, h_step_47719⟩ := Φ.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 P hz
  have h_step_43680 : P.aux_sym_61 (Φ.D P.aux_sym_350) = 0 := by omega
  have hE := (hL.fld_264 k F P P.aux_sym_350 (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.aux_sym_61 g - 1)
  simp only [Derivation.coe_restrictScalars, hD, h_step_43680, Derivation.zero_apply, zero_add] at hE
  have h_step_32804 : P.aux_sym_61 g - 1 + 1 - P.aux_sym_61 g = 0 := by ring
  rw [h_step_32804, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    alg_hom_eq_zero_lem_31 hL P hz] at hE
  have hm : P.aux_sym_61 g - 1 - 0 + 1 = P.aux_sym_61 g := by ring
  rw [hm] at hE
  by_contra aux_sym_8036
  have hne' : P.aux_sym_61 g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.fld_1823 k F P P.aux_sym_350 (Φ.D P.aux_sym_350) hz hDz).2
  rw [h_step_43680] at hc1
  have aux_sym_514 := (hL.fld_1823 k F P P.aux_sym_350 g hz hg).2
  have hc3 : ((P.aux_sym_61 g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) aux_sym_514 hE.symm

theorem aux_lem_9777 (hL : AuxNs2638) {U : Submodule k F} {E : AuxNs84 k F} (hU : aux_sym_311 U E)
    (S : Finset (aux_sym_9762 k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.aux_sym_61 u = -E P := by
  have : IsAlgClosed k := AuxNs699.fld_78 (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (submoduleDef_131 hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, h_step_26621⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, aux_iff_lem_686] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.aux_decl_218 (-E P) x.1 := (hL.aux_sym_3971 k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, aux_iff_lem_686, aux_sym_9762.aux_decl_218,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end aux_sym_5167.AuxNs6291.Pair.DerivationSubmoduleNs4
