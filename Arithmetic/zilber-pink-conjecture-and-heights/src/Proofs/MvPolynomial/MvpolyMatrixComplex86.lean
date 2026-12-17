import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixFinrankSubset

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Matrix Metric MvPolynomial
open aux_sym_9078 (aux_sym_5591 mvpolyComplexDistDef_12)
open aux_sym_2832 (aux_decl_215 AuxNs3229 aux_lem_5346)
open aux_sym_2832.N (aux_sym_4359 aux_lem_14402 aux_lem_7253 aux_eq_lem_481)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {κ κ' S : Type} (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (h3 : 3 ∣ M)
include a x₀ aux_sym_8424 l1 h3
omit aux_sym_8424 l1 h3
theorem _root_.AuxNs5269.aux_lem_11409 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (y₀ : AuxStruct119) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_1306 : auxDef_11374) (aux_sym_976 : auxDef_5763) : AuxNs5269.auxDef_8844 aux_sym_6518 := fun am aux_sym_8424 _ l1 aux_sym_2187 aux_sym_1403 aux_sym_10135 al two ju cn => by
  have key : ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => ∀ r 𝔲 (D : aux_sym_2832.AuxNs462 g r M 𝔲), 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (al g)) (AuxNs893.AuxNs873.aux_decl_400 (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_1403 g) (aux_sym_10135 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨aux_sym_1403, aux_sym_10135⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_step_53088 hb => show (∀ V (ε : ℝ), aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ θ)) (aux_sym_251 M 𝔲 p) = k ∧
          aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 ∧ aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s)) → (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (aux_sym_2838 D.θ θ p) (aux_sym_2838 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, AuxNs156 (B.X r) (aux_sym_2838 D.θ θ) (aux_sym_251 M 𝔲) V p) ∧ AuxNs139 (B.X r) (aux_sym_2838 D.θ θ) (aux_sym_251 M 𝔲) (AuxStruct232 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_6687 PP (min c₀ c₁) (aux_sym_192 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.fld_558 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => aux_sym_2832.N.aux_lem_17362 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.fld_92 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := aux_sym_10135 r 𝔲 D h3 B κ θ h_step_53088 hb
    have aux_sym_5862 := fun S Q => top (S := S) (Q := Q) a x₀ aux_sym_8424 l1 h3 hg D hb.model.ne M0 (aux_sym_1403 r 𝔲 D h3 B κ θ h_step_53088 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_step_53088 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((aux_sym_1323 ⊤).1 W).1 h).1) aux_sym_1492 (ju r 𝔲 D h3 B κ θ h_step_53088 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := aux_sym_8017 a l1 D.symm x₀ y₀ aux_sym_8424 two q
      refine (aux_sym_5862 _ _ (aux_lem_27909 a x₀ l1 D.symm q y₀ two (a.b.aux_sym_9596 g r M _ _ hg) hb fun β _ δ ε hε => aux_sym_6121 a x₀ l1 aux_sym_1247 c0 hε aux_sym_1306 aux_sym_976 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, aux_sym_5719, aux_sym_3314, v6, h_step_35123⟩ := hF p m
      exact (nb _ s hs p (aux_sym_4359 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, aux_sym_5719, aux_sym_3314, Nat.cast_le.2 (Nat.le_floor v6), h_step_35123⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, aux_lem_27392 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (aux_sym_5862 _ _ (subset_of_complex_lem_9 a l1 D.symm fun β _ δ ε hε => aux_sym_10390 c0 hε aux_sym_1306 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, aux_sym_5719⟩ := hF p m
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_lem_13670 a l1 D.symm (aux_sym_4359 hV v) u
    rw [aux_sym_251, ← aux_sym_619] at aux_sym_5719
    obtain ⟨γ₀, g1, δ₀, g2, w, aux_sym_8244, aux_sym_10718⟩ := aux_sym_5719.le (aux_mem_lem_2483 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z aux_sym_7014).1).1).1)
    obtain ⟨aux_sym_3055, aux_sym_2416, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w aux_sym_8244
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((aux_sym_8424 g r B).1 γ₀ (aux_sym_2832.aux_sym_9218 a.l g1) δ₀ (aux_sym_10111 x₀.lv _ h3 g2)) ((aux_sym_8424 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, aux_sym_9222, aux_sym_8421⟩ := t' l'
    obtain ⟨aux_sym_9739, aux_sym_7625, aux_sym_1493, -⟩ := t2 w aux_sym_3055
    rw [← show z = aux_sym_192 γ₀ δ₀ w from aux_sym_10718] at aux_sym_9739 aux_sym_7625 aux_sym_1493
    obtain ⟨-, t8, t9, -⟩ := aux_sym_8421 z aux_sym_9739
    refine ⟨l'', t8 (aux_sym_7625 ((((L _ _).1 v2).2 w).1 aux_sym_8244)), aux_lem_27392 (aux_sym_9222 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (aux_sym_347 a x₀ aux_sym_8424 l1 h3 aux_sym_1247 aux_sym_2187 D.symm aux_sym_9739 (aux_sym_1493.ge.trans ?_))).trans (aux_eq_lem_825 aux_sym_8424 l1 D.symm i d aux_sym_7014).2.1.le)⟩
    rintro _ ⟨o, aux_sym_9003, rfl⟩
    exact aux_sym_5719.ge ⟨γ₀, g1, δ₀, g2, o, aux_sym_2416.le aux_sym_9003, rfl⟩
  exact ⟨fun g => AuxNs893.AuxNs873.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => AuxNs893.AuxNs873.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end AuxNs1671.J
end
