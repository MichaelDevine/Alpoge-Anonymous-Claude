module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq10
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq20
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe7

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

structure aux_decl_720 {σ : AuxNs38} {k : Type} [Field k] [IsAlgClosed k] (x : σ.AuxInd2 → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : aux_sym_6047 k K]
  ξ : K
  υ : K
  aux_sym_7173 : AuxNs38.AuxNs5939 x ξ υ

attribute [instance] aux_decl_720.field aux_decl_720.algebra aux_decl_720.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : AuxNs38} {x : σ.AuxInd2 → k} (C : aux_decl_720 x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem AuxNs38.Core.aux_nonempty_lem_95 {σ : AuxNs38} {x : σ.AuxInd2 → k} (h : AuxNs38.Core x)
    (hk : AuxNs2901 k σ.auxDef_1669) : Nonempty (aux_decl_720 x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.aux_lem_32638 hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, aux_sym_7173 := h.aux_sym_7173 hk hc }⟩

theorem aux_lem_32392 (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : AuxNs2901 k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace AuxNs1848

variable {s : AuxNs1294} (b : AuxNs1848 s k) (C : aux_decl_720 b.core)

def auxDef_1122 (i : auxDef_13761 s.σ.g) : C.K :=
  s.σ.auxDef_284 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core) (s.basis i)

abbrev aux_sym_6969 (c : s.σ.Γ) : C.K := s.σ.aux_sym_10431 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core) c

abbrev auxDef_3203 (c : s.σ.Γ) : C.K := s.σ.aux_sym_2797 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core) c

def auxDef_5747 (η : s.auxDef_1933) : C.K := aeval (b.aux_sym_6969 C (s.auxDef_10157 η)) (b.aux_sym_4650 η)

def auxDef_12983 (η : s.auxDef_1933) : C.K :=
  aevalAeval (b.aux_sym_6969 C (s.auxDef_10157 η)) (b.auxDef_3203 C (s.auxDef_10157 η)) (b.aux_sym_6956 η)

def aux_decl_524 (sc : auxDef_12251 s.σ.g → k) (η : s.auxDef_1933) : auxDef_12251 s.σ.g → C.K :=
  (b.aux_sym_288 sc η).aux_sym_42 (b.aux_sym_6969 C (s.auxDef_10157 η)) (b.auxDef_3203 C (s.auxDef_10157 η))

abbrev aevalDef_28 : C.K := aeval C.ξ (AuxNs4401.polyCoeffSumDef_2 b.branch)

theorem aux_lem_20657 : auxDef_12956 k C.ξ :=
  C.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_ne_zero_lem_912.2.1

theorem aux_sym_5899 : 2 ≤ aux_sym_2928 k C.K :=
  C.aux_sym_7173.aux_sym_9579 ▸ s.σ.two_le

theorem aux_lem_24313 (c : s.σ.Γ) : AuxNs2547 (b.aux_sym_6969 C c) (b.auxDef_3203 C c) (b.aux_sym_4716 c) :=
  (C.aux_sym_7173.aux_sym_7565 c).aux_sym_3472

theorem aux_ne_zero_lem_422 (c : s.σ.Γ) : aevalAeval (b.aux_sym_6969 C c) (b.auxDef_3203 C c) (derivative (b.aux_sym_4716 c)) ≠ 0 :=
  (b.aux_lem_24313 C c).aux_iff_lem_940.2 (C.aux_sym_7173.aux_sym_7565 c).aux_sym_4098

theorem aux_mem_lem_2194 (i : auxDef_13761 s.σ.g) : b.auxDef_1122 C i ∈ submoduleDef_147 k C.ξ i.1.1 := by
  have hm := C.aux_sym_7173.mem (s.basis i)
  rw [s.aux_sym_702 i] at hm
  exact hm

theorem aux_lem_3678 (c : s.σ.Γ) (i : auxDef_13761 s.σ.g) :
    aevalAeval (b.aux_sym_6969 C c) (b.auxDef_3203 C c) (b.aux_sym_1845 c (s.basis i)) * aux_sym_1376 k C.ξ (b.aux_sym_6969 C c) ^ i.1.1 =
      b.auxDef_1122 C i *
        aevalAeval (b.aux_sym_6969 C c) (b.auxDef_3203 C c) (derivative (b.aux_sym_4716 c)) ^ (i.1.1 * s.σ.auxDef_1669) := by
  have aux_sym_6589 := C.aux_sym_7173.value c (s.basis i)
  rw [s.aux_sym_702 i] at aux_sym_6589
  have h0 := b.aux_ne_zero_lem_422 C c
  simp only [auxDef_1122, aux_sym_6589, AuxNs38.polyDef_134, aux_sym_10157]
  field_simp

theorem alg_hom_eq_lem_357 (sc : auxDef_12251 s.σ.g → k) (η : s.auxDef_1933) :
    b.aux_decl_524 C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.auxDef_12983 C η :=
  alg_hom_lem_56

variable {b} (hb : b.AuxNs5487)
include hb

private theorem submodule_lin_indep_eq_lem_7 (w : AuxNs175 s.σ.g) :
    (LinearIndependent k fun a => b.auxDef_1122 C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.auxDef_1122 C ⟨w, a⟩) = submoduleDef_147 k C.ξ w.1 :=
  C.aux_sym_7173.aux_decl_210 (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.aux_sym_702 ⟨w, a⟩) (Fintype.card_fin _)

theorem AuxNs5487.submodule_le_lem_26 (w : AuxNs175 s.σ.g) :
    submoduleDef_147 k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.auxDef_1122 C ⟨w, a⟩) :=
  (submodule_lin_indep_eq_lem_7 C hb w).2.ge

theorem AuxNs5487.aux_ne_zero_lem_1052 (i : auxDef_13761 s.σ.g) : b.auxDef_1122 C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (submodule_lin_indep_eq_lem_7 C hb w).1.ne_zero a

theorem AuxNs5487.aux_lem_22042 (η : s.auxDef_1933) : auxDef_12956 k (b.auxDef_5747 C η) := by
  have hX := (C.aux_sym_7173.aux_sym_7565 (s.auxDef_10157 η)).aux_sym_4098
  refine (aux_iff_lem_1412 hX).2 ?_
  exact hb.aeval_ne_zero_of_derivation_lem (b.aux_lem_24313 C _) (b.aux_ne_zero_lem_422 C _)
    (by rw [aux_eq_lem_14274 hX]; exact one_ne_zero)

theorem AuxNs5487.aux_ne_zero_lem_1174 (η : s.auxDef_1933) : b.auxDef_12983 C η ≠ 0 :=
  hb.aux_ne_zero_lem_384 (b.aux_lem_24313 C _) (b.aux_ne_zero_lem_422 C _)

theorem AuxNs5487.alg_hom_lem_179 (sc : auxDef_12251 s.σ.g → k) (η : s.auxDef_1933) (i : auxDef_13761 s.σ.g) :
    b.aux_decl_524 C sc η (.inl i) * aux_sym_1376 k C.ξ (b.auxDef_5747 C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.auxDef_1122 C i * b.auxDef_12983 C η ^ i.1.1 :=
  hb.alg_hom_aeval_of_derivation_lem_2 (b.aux_lem_24313 C _) (b.aux_ne_zero_lem_422 C _) (aux_sym_1376 k C.ξ) i
    (b.aux_lem_3678 C _ i)

theorem AuxNs5487.aux_lem_15905 {sc : auxDef_12251 s.σ.g → k} {η : s.auxDef_1933}
    {t : AuxNs1363 (auxDef_12251 s.σ.g) s.auxDef_3911 k} (ht : t.AuxNs545 (b.aux_sym_288 sc η) s.σ.auxDef_1669 (s.auxDef_922 η)) :
    t.AuxNs1608 (b.auxDef_5747 C η) (b.aux_decl_524 C sc η) :=
  hb.aux_sym_8590 (b.aux_lem_24313 C _) ht

theorem AuxNs5487.aux_lem_14109 : s.β.AuxNs4128 C.ξ
    (s.σ.auxDef_284 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core)) (AuxNs4401.polyCoeffSumDef_2 b.branch)
    b.aux_sym_42 :=
  hb.branch.aux_lem_14109 C.aux_sym_7173

theorem AuxNs5487.alg_hom_lem_23 (v : auxDef_58 (Fin s.β.r)) : b.auxDef_5747 C (.inr v) =
    (b.aevalDef_28 C - algebraMap k C.K (b.aux_sym_42 v.1.2.1)) / algebraMap k C.K (b.aux_sym_42 v.1.2.2 - b.aux_sym_42 v.1.2.1) := by
  have hx : b.aux_sym_6969 C (s.auxDef_10157 (.inr v)) = C.ξ := C.aux_sym_7173.fld_1807
  rw [auxDef_5747, hx, alg_hom_aeval_eq_lem_14 hb.branch]

theorem AuxNs5487.aeval_eq_lem_70 (v : auxDef_58 (Fin s.β.r)) :
    b.auxDef_12983 C (.inr v) = aeval (b.auxDef_5747 C (.inr v)) (polyDef_109 (AuxNs150.auxDef_3910 b.aux_sym_42) v) := by
  rw [auxDef_12983, aeval_eq_lem_78, aux_eq_lem_14140 hb.branch, auxDef_5747]

end AuxNs1848

end aux_sym_5167.aux_sym_3096
