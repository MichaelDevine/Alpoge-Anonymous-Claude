import Proofs.MvPolynomial.MvpolyPolyMatrixLe13

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open AuxNs1671 aux_sym_6671 AuxNs1671.AuxNs6218
open aux_sym_4729 (aux_sym_6058 AuxStruct114 aux_sym_8270)
open aux_sym_3620 (E)
attribute [local irreducible] aux_sym_3620.E

theorem aux_lem_28915 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (l1 : finrankDef_40) (aux_sym_4494 : auxDef_13348) (pt : AuxNs189) (aux_sym_8578 : auxDef_12190) (all : AuxNs893.auxDef_12427) {Φ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_8744 : AuxStruct114 Φ) (fac : auxDef_14276 Φ S)
    (aux_sym_7872 : finsetCardDef_3 Φ S) (deg : auxDef_6716 Φ S) (aux_sym_8875 : auxDef_1058 Φ S) (aux_sym_8829 : auxDef_9430 Φ S) : auxDef_2178 (aux_sym_8270 (aux_sym_4729.aux_sym_17 (aux_sym_8270 Φ))) S := by
  intro g M lv a _ R aux_sym_8806
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := aux_lem_10807 aux_sym_8744
  have g2 := aux_lem_20590 g1
  have aux_sym_7269 := (AuxNs893.P.aux_le_lem_2319 lv aux_sym_8806.1.1).1
  have lF := fun x => (aux_lt_lem_777 aux_sym_8744 x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have h_step_27860 : R ≤ b := (lF R).trans hb.ge
  have aux_sym_1749 : aux_sym_6058 b := aux_sym_7269.trans h_step_27860
  have aux_sym_8738 : E 1 b ≤ Φ b := aux_le_lem_461 (m := 0) aux_sym_8744 aux_sym_1749 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = aux_sym_4729.aux_sym_17 (aux_sym_8270 Φ) (Φ b) := ⟨_, rfl⟩
  have aux_sym_10091 : Φ b ≤ c := (aux_lt_lem_777 g2 _).le.trans hc.ge
  have cc := ((lF b).trans aux_sym_10091).trans (aux_lt_lem_777 g1 c).le
  have fb := aux_lem_9220 aux_sym_8806 h_step_27860
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, AuxNs893.AuxNs2430 x 𝒢 → x ≤ y → AuxNs893.AuxNs2430 y 𝒢 :=
    fun h l P u => ⟨AuxNs893.P.of_mvpoly_lem_48 (h P u).1 l l, (h P u).2⟩
  have p := aux_sym_8578 Φ f.aux_sym_251 _ c aux_sym_8744 (aux_sym_1749.trans (lF b)) aux_sym_10091 (cn b fb) (hc ▸ pt Φ f.aux_sym_251 _ aux_sym_8744 (aux_sym_1749.trans (lF b)) (cn b fb) (aux_sym_8829 g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, aux_sym_6544⟩ := aux_sym_8875 g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(AuxNs893.P.aux_le_lem_3008 h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) aux_sym_10091), aux_sym_6544⟩)
    fun R' l => (aux_sym_7872 g M (lv.mono (by norm_num) le_rfl) a f R' (aux_lem_9220 fb ((lF b).trans l))).1
  have aux_sym_1403 : ∀ Z N N', N ≤ N' → f.aux_sym_251.AuxStruct232 Z N → f.aux_sym_251.AuxStruct232 Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨aux_sym_2832.aux_lem_21235 v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R aux_sym_8806
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec aux_sym_1749 ((cn R aux_sym_8806).1.trans hb.ge) cc (aux_sym_1403 _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (aux_sym_4494 g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) aux_sym_1403 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, p2⟩, aux_sym_838⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, aux_sym_5336.trans u, aux_sym_5555⟩, p2⟩, aux_sym_838⟩) fun μ m 𝒢 u => p μ (m.trans aux_sym_8738) 𝒢 (pu u aux_sym_8738)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans h_step_27860) 𝒢 (pu h𝒢 h_step_27860) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(AuxNs893.P.aux_le_lem_3008 h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, aux_sym_8270 Φ y ≤ aux_sym_4729.aux_sym_17 (aux_sym_8270 Φ) y := fun y => aux_le_lem_3524 (m := 99) aux_sym_8744 (by omega)
  have v0 : ∀ y, Φ y ≤ aux_sym_4729.aux_sym_17 (aux_sym_8270 Φ) y := fun y => aux_le_lem_3524 (m := 1) aux_sym_8744 (by omega)
  have w := aux_le_lem_461 (k := 3) g2 (aux_sym_1749.trans cc) ((v1 c).trans (aux_le_lem_9924 g2 (hc.le.trans (aux_le_lem_9924 g2 ((v0 b).trans (aux_le_lem_9924 (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (aux_le_lem_8743 (n := 99) g2 (by norm_num) R)
end AuxNs5875
