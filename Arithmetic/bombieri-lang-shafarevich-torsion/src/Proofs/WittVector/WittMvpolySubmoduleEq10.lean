import Proofs.WittVector.WittMvpolySubmoduleEq21
import Proofs.WittVector.WittMvpolySubmodule46

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

private theorem aux_lem_19202 (F : AuxNs536 (aux_sym_7932 p) D.n α) : D.algHomDef_34 (pull p (aux_sym_7932 p) D.n .inl F) = D.aux_sym_8958 F := by
  have h1 : pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (aux_sym_7932 p) _ (fun s => aux_sym_3790 p (fun _ : α ⊕ β => D.n) (aux_sym_7932 p) (Sum.inl s)) F := rfl
  rw [algHomDef_34, aux_sym_8958, h1, aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_3436]
  simp only [aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_lem_44]
  rfl

private theorem witt_lem_24 (l : β) :
    WittVector.map (pull p (aux_sym_7932 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (aux_sym_7932 p) D.n D.den D.num l) = D.aux_sym_359 (some (.inl l)) := by
  simp only [rel, aux_sym_359, mvpolyOptionDef_24, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_eval_of_mvpoly_lem, aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_lem_44, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_step_2843 : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)}
    {Q : AuxNs536 (aux_sym_7932 p) D.n α} (hA : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b) (hQ : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b)
    (h : algebraMap _ D.Field D.coeffDef_34 ^ e * D.algHomDef_22 A = algebraMap _ D.Field Q) :
    D.aux_sym_8958 D.coeffDef_34 ^ (e + D.n * (2 * b - 1)) * D.algHomDef_34 (D.T A) -
      D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b)) * D.aux_sym_8958 Q ∈
        D.submoduleDef_32 * submoduleDef_45 p _ (aux_sym_7932 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_step_10505, hpd⟩ : ∃ h_step_10505, pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) D.coeffDef_34 = h_step_10505 := ⟨_, rfl⟩
  have h_step_33835 : aux_sym_5221 p (aux_sym_7932 p) D.n (β := β) D.den = h_step_10505 := D.aux_eq_lem_16152.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_step_10505 ^ e * A - pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_step_13826 : ev (aux_sym_7932 p) _ D.aux_sym_296 A' = 0 := by
    change D.algHomDef_22 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.aux_lem_31100, D.aux_lem_31100, h, sub_self]
  have h_step_17180 : auxDef_2247 p (aux_sym_7932 p) D.n D.den D.num A' :=
    D.aux_sym_7162 p (aux_sym_7932 p) α β D.Field D.n D.den D.num D.aux_sym_296 A' D.aux_sym_974 D.aux_injective_lem_105 D.coeff_ne_zero_lem_5
      D.aux_lem_21515 h_step_13826
  have h_step_46701 := D.aux_sym_6574 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_step_21828 : pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b :=
    h_step_46701.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have aux_sym_5406 : h_step_10505 ^ e ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (e * D.N : ℕ) := by
    have := aux_mem_lem_1507 (aux_sym_5167.V.aux_sym_309.AuxNs2723.mem_of_witt_mvpoly_lem_11 (β := β) D.aux_sym_974 D.mvpoly_fld_7) e
    rw [h_step_33835] at this
    simpa [Nat.cast_mul] using this
  have h_step_3585 : A' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 (aux_sym_3570 aux_sym_5406 hA) ?_)
      (aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 h_step_21828 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.fld_2498 (2 * b) A' (by omega) h_step_3585 h_step_17180
  rw [h_step_33835] at hT
  have h_step_35624 : D.T A' = h_step_10505 ^ e * D.T A - pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q * h_step_10505 ^ D.n := by
    have h_step_8187 : D.T (pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q * h_step_10505 ^ D.n := by
      rw [← mul_one (pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q), D.aux_sym_2474, D.T_one, mul_one, h_step_33835]
    rw [hA', map_sub, h_step_8187, ← hpd, ← map_pow, D.aux_sym_2474]
  have h_step_2030 : h_step_10505 ^ (e + D.n * (2 * b - 1)) * D.T A - h_step_10505 ^ (D.n * (2 * b)) * pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q =
      h_step_10505 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_step_35624, h2]
    ring
  have h_step_30039 : (aux_sym_8787 p (aux_sym_7932 p) D.n (2 * b) (rel p (aux_sym_7932 p) D.n D.den D.num)).map D.algHomDef_34.toLinearMap ≤ D.submoduleDef_32 :=
    ((D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.aux_sym_359 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.witt_lem_24 l]).trans (aux_sym_5167.aux_sym_10678.AuxNs2143.aux_le_lem_3350 h_step_2843 _)
  have aux_sym_8921 : ∀ c : ℝ, (submoduleDef_45 p _ (aux_sym_7932 p) 1 c).map D.algHomDef_34.toLinearMap ≤ submoduleDef_45 p _ (aux_sym_7932 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.algHomDef_34.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← h_step_2030] at h1
  have h2 := mul_le_mul' h_step_30039 (aux_sym_8921 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.aux_lem_19202,
    D.aux_lem_19202] at h2
  exact h2

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
