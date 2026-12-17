import Proofs.General.AuxModule65
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem2
import Proofs.IntermediateField.IntermediateFieldSubmoduleFilter
import Proofs.IntermediateField.IntermediateFieldMatrixDet11
import Proofs.IntermediateField.IntermediateFieldFilterNnreal3
import Proofs.IntermediateField.IntermediateFieldDetSubmodule
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_le_lem_9362 (hN : linearMapFinsetSumDef_4) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, linearMapDef_91 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_step_54981, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.aux_le_lem_5012 κ.aux_lt_lem_22
    κ.aux_le_lem_980 κ.aux_sym_2839 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_step_54981, h4.trans ?_⟩
  rw [AuxNs75.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem aux_decl_112 (hN : linearMapFinsetSumDef_4) (hL : AuxNs345) (hS : auxDef_10779) (hF : AuxNs182) : numberFieldMvpolyDef_4 := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := aux_le_lem_9362 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have aux_sym_7634 := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (aux_sym_7634 J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_step_18697
  obtain ⟨L, X, s, b, e, hX, h_step_50624⟩ := hSt F K C h_step_18697
  have h_step_20624 : AuxNs3805 X s 1 ((N + 1) ^ 2) := (aux_lem_19692 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_20624).1 h_step_18697 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_20624).2 f hf
  refine ⟨X, s, b, e, V, h_step_50624, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T aux_sym_5944 => (hV.2 E T aux_sym_5944).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (aux_sym_7634 J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV h_step_50624.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : AuxStruct41) (n : auxDef_12150) (v : Val.AuxNs263) (p : AuxNs9.AuxNs1230) (t : aux_sym_170.AuxNs263) (s : AuxNs96.AuxNs263)
    (l : auxDef_5254) (f : derivationLinearMapAlgHomDef) : numberFieldMvpolyDef_4 :=
  have re := aux_sym_7686 k.aux_sym_5632 v.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 k.aux_sym_5632 v.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 v re) (aux_lem_23599 k.aux_sym_5632 v v.aux_sym_8986 (aux_lem_2065 v.poly) re)
  have en := aux_lem_11596 k.aux_sym_5632 v.aux_sym_3699
  have no := aux_lem_26300 t.aux_sym_6674 aux_sym_6979
  have ce := aux_sym_5773 l.1 t aux_sym_6979 (aux_lem_11310 k.aux_sym_5632 t re)
  have aux_sym_5344 := aux_lem_4382 k.aux_sym_5632 re
  have aux_sym_1771 := aux_lem_879 t (aux_lem_10065 t)
  have ta := aux_lem_21565 t.aux_sym_6674
  have aux_sym_6786 := aux_lem_28959 v.aux_sym_8556 p
  have aux_sym_10943 := aux_lem_12040 k.aux_sym_5632 v.aux_sym_3699 t.aux_sym_6674
  have aux_sym_1403 := aux_lem_19644 t.aux_sym_6674 (aux_lem_26790 k.aux_sym_5632 v.aux_sym_3699 re) (aux_lem_24244 k.aux_sym_5632 v v.aux_sym_8986 re)
  have aux_sym_9054 := aux_lem_29739 s
  aux_decl_112 l.2.2.2 (aux_decl_928 t s en aux_sym_1771 aux_sym_10943)
    (aux_sym_7159 p t s (aux_lem_21250 s (aux_lem_28412 k.aux_sym_5632 k.fld_2115) aux_sym_1403) aux_sym_9054 (aux_lem_28764 s aux_sym_1403 aux_sym_9054) (aux_sym_5008 t s aux_sym_6979 en aux_sym_1771 aux_sym_9054))
    (finish p s ta (aux_lem_10553 s) (aux_decl_300 k.fld_761 t s aux_sym_6786 (aux_lem_12167 t (aux_lem_10065 t) aux_sym_1771) ta
      (aux_sym_3431 k n l.1 l.2.2.1 f ce aux_sym_5344 ta (aux_lem_28229 k.aux_sym_5632) (aux_lem_17219 k.fld_761 l.2.1 t aux_sym_6979)) (aux_lem_10553 s)) (aux_lem_10118 p aux_sym_6786)
      (aux_decl_293 t.aux_sym_6674 aux_sym_6979 no ce aux_sym_5344 aux_sym_6786 aux_sym_10943) (aux_lem_33361 k.aux_sym_5632 s aux_sym_1403) (aux_lem_3353 s en no) (aux_decl_806 l.1 s aux_sym_6979 en no))

end aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585
