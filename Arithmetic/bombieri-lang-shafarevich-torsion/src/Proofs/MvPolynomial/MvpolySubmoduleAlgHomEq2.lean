import Proofs.WittVector.WittMvpolySubmodule40
import Proofs.WittVector.WittMvpolySubmodule16
import Proofs.WittVector.WittMvpolySubmoduleEq21

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

private theorem alg_hom_eq_lem_170 {r w : D.Field} (hr : r ∈ D.aux_decl_31)
    (hw : w ∈ D.aux_decl_369 D.auxDef_2926) :
    ∃ Q : AuxNs536 (aux_sym_7932 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * (r * w) ∧
      D.aux_sym_8958 Q ∈ (D.aux_sym_8607 0 ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.auxDef_2926 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.auxDef_2926 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 := by
      calc (D.n * D.N + 1) * D.auxDef_2926 = 1 * ((D.n * D.N + 1) * D.auxDef_2926) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.auxDef_2926) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.aux_le_lem_9225)
  have h_step_3248 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.auxDef_2926 := by
      have hw : D.k ≤ D.aux_decl_97 := by
        unfold aux_decl_97
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold auxDef_2926
      calc D.k ≤ D.aux_decl_97 := hw
        _ ≤ 2 * D.aux_decl_97 := by omega
        _ ≤ 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.auxDef_2926 ≤ (D.n * D.N + 1) * D.auxDef_2926 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.fld_2196)))
  obtain ⟨Z, -, h_step_28710, aux_sym_5944⟩ := D.aux_lem_4896 hr h_step_3248
  obtain ⟨O, hO, h_step_25709⟩ := D.aux_lem_4706 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_step_28710, h_step_25709, auxDef_9520]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right aux_sym_5944) ?_
  have h_step_27837 : D.aux_sym_8958 O ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((D.n * D.N + 1) * D.auxDef_2926 : ℕ) :=
    ((D.aux_sym_6574 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 h_step_27837 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem of_submodule_lem_7 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) : D.AuxNs4199 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.aux_decl_369 (D.aux_sym_9082 0) ≤ D.aux_decl_369 D.auxDef_2926 :=
    D.aux_le_lem_24 (by
      exact_mod_cast Nat.le_of_add_right_le (D.aux_le_lem_8944 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : AuxNs536 (aux_sym_7932 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y ∧
      D.aux_sym_8958 Q' ∈ (D.aux_sym_8607 0 ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.alg_hom_eq_lem_170 hr (hle hw)) ?_
    rintro x z ⟨h_step_24266, hx, hQx⟩ ⟨aux_sym_2497, hz, hQz⟩
    exact ⟨h_step_24266 + aux_sym_2497, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (AuxNs536 (aux_sym_7932 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
