import Proofs.Scheme.SchemeNumberFieldMvpoly3

set_option autoImplicit false
noncomputable section
namespace AuxNs893
open aux_sym_9078 aux_sym_2832 aux_sym_3620
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem AuxNs2627.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (h : AuxNs2627 D R) (l : R ≤ R') : AuxNs2627 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem aux_lem_21235 {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : aux_sym_1601 𝔥 N) (l : N ≤ N') : aux_sym_1601 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def auxDef_12418 : Prop := ∀ g M, AuxNs34 9 g M → aux_sym_6058 M ∧ AuxNs34 7 g M ∧ ∀ r 𝔲 (D : AuxNs462 g r M 𝔲),
  F.Spec (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (aux_sym_9820 M) ∧ ∀ R, aux_sym_9622 g r M R → D.AuxStruct232 (aux_sym_10858 g r) (E 9 R)

theorem aux_lem_13642 (aux_sym_2417 : aux_sym_6570) (aux_sym_6591 : auxDef_12418) (pt : auxDef_12190) (dg : auxDef_13382) (all : auxDef_12427) : auxDef_2178 := by
  intro g M lv r 𝔲 D R aux_sym_8806
  obtain ⟨bM, aux_sym_2344, s⟩ := aux_sym_6591 g M lv
  have h_step_33566 : aux_sym_6058 R := (bM.E 95).mono aux_sym_8806.1.1
  have aux_sym_1403 : ∀ S N N', N ≤ N' → D.AuxStruct232 S N → D.AuxStruct232 S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, aux_lem_21235 b l, c⟩
  have p := pt g M lv r 𝔲 D _ (aux_sym_8806.mono (aux_le_lem_6896 1 R))
  beta_reduce at p
  rw [aux_eq_lem_9873] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => aux_le_lem_9176 (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 h_step_33566 (by simpa using aux_sym_8806.2.1) (aux_le_lem_6896 _ R)
    (aux_sym_1403 _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R aux_sym_8806.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (aux_sym_2417 g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) aux_sym_1403 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M aux_sym_2344 r 𝔲 D R aux_sym_8806 N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, p2⟩, aux_sym_838⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, aux_sym_5336.trans u, aux_sym_5555⟩, p2⟩, aux_sym_838⟩) p
  rw [aux_eq_lem_9873] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (aux_le_lem_9176 (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ aux_sym_7288.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end AuxNs893
