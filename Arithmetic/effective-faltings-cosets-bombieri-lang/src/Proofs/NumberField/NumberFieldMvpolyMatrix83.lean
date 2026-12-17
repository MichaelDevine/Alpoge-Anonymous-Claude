module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem12
public import Proofs.NumberField.NumberFieldMvpolyMatrix82
public import Proofs.General.AuxLeLemmas21
public import Proofs.Norm.NormMod3
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037 IntermediateFieldMvpolyNs6

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev AuxNs6080.auxDef_4941 (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) : AuxNs1828 :=
  ⟨aux_sym_5538.Z.K, aux_sym_5538.T, fun t => aux_sym_5538.w t, aux_sym_5538.indep⟩

variable (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀)

include aux_sym_5538 in
theorem AuxNs6080.aux_ne_zero_lem_154 : z o ≠ 0 := by
  intro h0
  have h1 : aux_sym_5538.w (aux_sym_4987.aux_sym_271 o) = 1 := by rw [aux_sym_5538.fld_1064, aux_sym_5538.aux_eq_lem_16306]
  have h := aux_sym_5538.spec (X (aux_sym_4987.aux_sym_271 o) - 1) (by simp [h1])
  simp [mvpolyAlgHomOptionDef, aux_sym_6358, aux_sym_4987.aux_sym_271, h0] at h

include aux_sym_5538 in
theorem AuxNs6080.aeval_ne_zero_lem_8 (hs : (aux_sym_9076 θ qs).IsHomogeneous e)
    (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (aux_sym_9076 θ qs) ≠ 0 := by
  have h := hs.aeval_eq_of_mvpoly_lem_2 (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero aux_sym_5538.aux_ne_zero_lem_154)) aux_sym_2965

theorem AuxNs6080.ne_zero_of_aeval_lem_5 (hs : (aux_sym_9076 θ qs).IsHomogeneous e)
    (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    aux_sym_5538.w (aux_sym_4987.aux_decl_265 b) ≠ 0 := by
  intro h0
  have h := aux_sym_5538.spec (X (aux_sym_4987.aux_decl_265 b)) (by simp [h0])
  simp only [aeval_X, mvpolyAlgHomOptionDef, aux_sym_6358, aux_sym_4987.aux_decl_265, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact aux_sym_5538.aeval_ne_zero_lem_8 hs aux_sym_2965 h
  · exact h.elim ((hB b).mp b.2) aux_sym_5538.aux_ne_zero_lem_154

theorem AuxNs6080.aeval_of_mvpoly_option_lem_4 (h_step_53332 : AuxNs32.AuxNs263 G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : aux_sym_388 g q) (hg : g ≤ G aux_sym_5538.m) :
    aux_sym_9536 (G^[2] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ q)) := by
  have aux_sym_6589 : ∀ o' : Option (Fin (r + 1)),
      aux_sym_9536 (G aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (o'.elim (aux_sym_5538.w aux_sym_4987.aux_sym_153) aux_sym_5538.Z.ξ) := by
    rintro (_ | l)
    · exact aux_sym_5538.size _
    · rw [Option.elim_some, ← aux_sym_5538.fld_1064]
      exact aux_sym_5538.size _
  refine (h_step_53332.aux_sym_1762 aux_sym_5538.auxDef_4941 _ _).1 _ _ aux_sym_6589
    ⟨q, 1, aux_sym_388.mono hg hq, aux_sym_413 _, by simp, ?_⟩
  rw [map_one, one_mul, aeval_of_mvpoly_lem_96, aux_sym_5538.alg_hom_fld_21]

theorem AuxNs6080.aux_lem_14211 (hG : aux_sym_8606 G) (hr : r + 1 ≤ aux_sym_5538.m) (i : Fin aux_sym_5538.Z.n) :
    aux_sym_5538.auxDef_4941.AuxStruct302 (G aux_sym_5538.m) fun t => aux_sym_5538.Z.D i (aux_sym_5538.auxDef_4941.y t) := by
  have hm : r + 1 ≤ G aux_sym_5538.m := hr.trans (hG.aux_sym_117 _).le
  have hT : Fintype.card aux_sym_5538.T ≤ G aux_sym_5538.m := (Nat.le_succ_of_le aux_sym_5538.card_le_lem_142).trans hm
  refine ⟨hT, hT, fun t =>
    aux_sym_9536.mono ((Nat.le_add_left 2 aux_sym_5538.m).trans (hG.aux_le_lem_2123 _))
      (aux_lem_20994 _ ?_)⟩
  have h := aux_sym_5538.dual i (aux_sym_5538.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change aux_sym_5538.Z.D i (aux_sym_5538.w t) = 0 ∨ aux_sym_5538.Z.D i (aux_sym_5538.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem AuxNs6080.aux_lem_8535 (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    (i : Fin aux_sym_5538.Z.n) (j : aux_sym_4987 r B) :
    aux_sym_9536 (G^[2] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (aux_sym_5538.Z.D i (aux_sym_5538.w j)) :=
  h_step_53332.aux_decl_81 aux_sym_5538.auxDef_4941 _ (aux_sym_5538.Z.D i) _ (aux_sym_5538.aux_lem_14211 hG hr i) (aux_sym_5538.size j)

theorem AuxNs6080.aux_lem_24230 (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    {ω : AuxNs2798 ρ} {g : ℕ} (hg : g ≤ G aux_sym_5538.m)
    (hc : ∀ a b l, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin aux_sym_5538.Z.n) : aux_sym_9536 (G^[3] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (numberFieldMvpolyDef_13 aux_sym_5538.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → aux_sym_5538.Z.K :=
    Sum.elim (fun l => aeval aux_sym_5538.Z.ξ (ω.c a aux_sym_5538.Z.o l)) fun l => aux_sym_5538.Z.D i (aux_sym_5538.Z.ξ l)
  have hu : ∀ j, aux_sym_9536 (G^[2] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a aux_sym_5538.Z.o l
      simpa [u, ← hq'] using aux_sym_5538.aeval_of_mvpoly_option_lem_4 h_step_53332 hq hg
    · simpa [u, ← aux_sym_5538.fld_1064] using aux_sym_5538.aux_lem_8535 hG h_step_53332 hr i (aux_sym_4987.aux_sym_271 l)
  have hb : r + 1 + 2 ≤ G^[2] aux_sym_5538.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.aux_le_lem_2123 _).trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl))
  refine (h_step_53332.aux_sym_1762 aux_sym_5538.auxDef_4941 _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    aux_sym_388.mono (by simpa using hb) (mvpoly_card_mem_of_finset_lem Finset.univ _ _), aux_sym_413 _,
    by simp, ?_⟩
  simp [u, numberFieldMvpolyDef_13, AuxNs455.aux_sym_198]

theorem AuxNs6080.aeval_lem_25 (b : B) (j : Fin aux_sym_5538.Z.n) :
    aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b j =
      aux_sym_5538.Z.D j (aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)) / aux_sym_5538.w (aux_sym_4987.aux_decl_265 b) := by
  have h : aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs) / aux_sym_5538.Z.ξ b ^ e = aux_sym_5538.w (aux_sym_4987.aux_decl_265 b) := by
    rw [← aux_sym_5538.aeval_eq_lem_50 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (aux_sym_5538.aux_ne_zero_lem_1091 b))]
  simp only [AuxNs455.auxDef_5511, h, Pi.smul_apply, smul_eq_mul, AuxNs455.aux_sym_5438]
  rw [inv_mul_eq_div]

open Classical in
theorem AuxNs6080.of_aeval_lem_6 (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    {ω : AuxNs2798 ρ} {g : ℕ} (hg : g ≤ G aux_sym_5538.m)
    (hc : ∀ a b l, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l)
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : aux_sym_5538.Z.K}
    (hf : f ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b) :
    aux_sym_9536 (G^[4] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y f := by
  have hW := aux_sym_5538.aux_lem_24230 hG h_step_53332 hr hg hc
  have hn : Fintype.card (Fin aux_sym_5538.Z.n) ≤ G^[3] aux_sym_5538.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le aux_sym_5538.aux_sym_9024).trans (hr.trans (hG.aux_sym_582 3 _))
  have h1 : 1 ≤ G^[2] aux_sym_5538.m := le_trans (by omega) (hr.trans (hG.aux_sym_582 2 _))
  have hdl : ∀ j, aux_sym_9536 (G^[3] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y
      (aux_sym_5538.Z.auxDef_5511 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b j) := by
    intro j
    rw [aux_sym_5538.aeval_lem_25 b j]
    exact aux_lem_29283 h_step_53332 _ h1 (aux_sym_5538.aux_lem_8535 hG h_step_53332 hr j _)
      (aux_sym_9536.mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (aux_sym_5538.size _))
      (aux_sym_5538.ne_zero_of_aeval_lem_5 hs aux_sym_2965 hB b)
  rw [AuxNs455.finsetDef_178, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (h_step_53332.aux_sym_1762 _ _ (Fin aux_sym_5538.Z.n)).2 _ hn fun i j => hW _ _
  · refine (h_step_53332.aux_sym_1762 _ _ (Fin aux_sym_5538.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem AuxNs6080.of_aeval_lem_3 (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    {ω : AuxNs2798 ρ} {g : ℕ} (hg : g ≤ G aux_sym_5538.m)
    (hc : ∀ a b l, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l)
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : aux_sym_5538.Z.K}
    (hf₀ : f₀ ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)
    (aux_sym_706 : f₀ ≠ 0) (I : Fin aux_sym_5538.Z.n → Fin ω.g) :
    aux_sym_9536 (G^[7] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y
      ((aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀) ^ (G^[6] aux_sym_5538.m) / aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)) := by
  have h1 : 1 ≤ G^[4] aux_sym_5538.m := le_trans (by omega) (hr.trans (hG.aux_sym_582 4 _))
  have hs0 := aux_sym_5538.ne_zero_of_aeval_lem_5 hs aux_sym_2965 hB b
  have hx : aux_sym_9536 (G^[5] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀) :=
    aux_lem_29283 h_step_53332 _ h1 (aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b hf₀) aux_sym_706
  have h_step_1224 : G^[5] aux_sym_5538.m ≤ G^[6] aux_sym_5538.m := hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_17156 : G aux_sym_5538.m ≤ G^[6] aux_sym_5538.m := hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl
  refine (h_step_53332.aux_sym_1762 aux_sym_5538.auxDef_4941 (G^[6] aux_sym_5538.m) (Fin 2)).1
    ![aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀, aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)] _
    (fun j => by fin_cases j; exacts [aux_sym_9536.mono h_step_1224 hx, aux_sym_9536.mono h_step_17156 (aux_sym_5538.size _)])
    ⟨X 0 ^ G^[6] aux_sym_5538.m, X 1, mvpoly_lem_247 _ _,
      aux_sym_388.mono (h1.trans (hG.aux_sym_3857 (by norm_num) le_rfl)) (mvpoly_lem_226 _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end aux_sym_7037

end AuxNs3019.AuxNs4389
