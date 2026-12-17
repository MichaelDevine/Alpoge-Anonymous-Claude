import Proofs.Scheme.SchemeNumberFieldKaehler6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain AuxNs2369 IsLocalRing

theorem le (s : numberFieldDef_220) {F : Type} [Field F] [NumberField F] {C : AuxNs2369 F} {h : ℝ} (H : numberFieldFinrankIdealDef_12 C h) :
    AuxNs4227 C h := fun E _ _ _ C' p S n hp hS =>
  H E C' p S n hp fun l hl => s E C' _ _ (aux_sym_3661.AuxNs5753.aux_lem_149 _) (hS l hl)

theorem aux_decl_171 (s : numberFieldDef_220) (h : auxDef_11444) : auxDef_7783 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem aux_sym_4823 (s : numberFieldDef_220) (h : auxDef_4835) : auxDef_8929 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem aux_sym_8070 (s : numberFieldDef_220) (h : idealLogSumDef) : idealLogSumDef_5 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem aux_sym_10093 {F : Type} [Field F] {C : AuxNs2369 F} {O : ValuationSubring F} {m : ℕ} (hm : 0 < m)
    (h : schemeDef_211 C O m) : ∃ ν : ℕ, schemeLocalRingFinsetDef C O (ν / m) ∧ schemeFinsetSumDef C O (ν * m) := by
  classical
  obtain ⟨ν, 𝒳, _, t, i, U, ω, c, hM, hA, h⟩ := h
  let p (n : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
    (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧ T.card = n
  have aux_sym_5344 (y z) (hz : z ∈ U y) : AuxNs3422 t (U y) (c y • ω) z (if (t.stalkMap z).hom.FormallySmooth then 1 else m) := by
    split_ifs with h'
    exacts [.inl rfl, ((h y).2.2 z hz).2 h']
  obtain ⟨k, _, o, T, hT, e⟩ : p (Nat.findGreatest p ν) :=
    Nat.findGreatest_spec ν.zero_le ⟨F, _, spec O.subtype, ∅, by simp, rfl⟩
  refine ⟨Nat.findGreatest p ν, ⟨ν, 𝒳, _, t, i, _, hM, fun z => by split_ifs <;> omega,
    fun y => ⟨_, _, (h y).1, (h y).2.1, aux_sym_5344 y⟩, fun k _ o T hT => ?_⟩, ν, 𝒳, _, t, i, _, U, ω, c, hM,
    fun y => ⟨(h y).1, (h y).2.1, aux_sym_5344 y y (h y).1, fun z hz => ((h y).2.2 z hz).1⟩, hA, k, _, o, T, hT, ?_⟩
  · have h1 : (T : Set (Spec (.of k) ⟶ 𝒳)).encard ≤ ν := (Set.encard_le_encard fun p hp => hT p hp).trans (hM.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact Nat.le_findGreatest h1 ⟨k, _, o, T, hT, rfl⟩
  · rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, smul_eq_mul, e]

theorem aux_lem_200 (s : numberFieldDef_220) (h : numberFieldDef_117) : numberFieldDef_231 := fun F _ _ g m hg hm =>
  (h F g m hg hm).imp fun _ h => h.imp fun _ h C hC H => h C hC fun l hl =>
    (aux_sym_10093 (Nat.pos_of_ne_zero fun e => by simp [e] at hm) (H l hl)).imp fun _ h =>
      ⟨h.1, s F C _ _ (aux_sym_3661.AuxNs5753.aux_lem_149 _) h.2⟩

end aux_sym_5167.AuxNs6225.AuxNs99
