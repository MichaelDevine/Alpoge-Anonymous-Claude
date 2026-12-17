import Proofs.NumberField.NumberFieldMatrixFinrank19
import Proofs.Computability.ComputableFinsetSum

namespace AuxNs4304

open AuxNs5712 NumberField Module AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem AuxNs1855.aux_lem_4848 (h : AuxNs1855 (8 * g) M C) (hM : M ≠ 0) (h_step_21241 : 8 ∣ M)
    (hB : ∀ n ≤ auxDef_6245 (g + M + d), C n ≤ B) :
    AuxNs3099 g M d (auxDef_6245 (g + M + d)) (auxDef_6245 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ := aux_lem_6728 (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_complex_iff_of_linear_map_lem k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := SchemeGaloisNs.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) aux_sym_8326⟩

theorem AuxNs1855.aux_lem_22247 (h : AuxNs1855 g M C) (hM : M ≠ 0) (h_step_21241 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ auxDef_6245 (g + M + d + m), C n ≤ B) :
    numberFieldMatrixDetDef_17 g M d m (auxDef_6245 (g + M + d + m)) (auxDef_6245 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_54887 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN hm ker exp
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := SchemeGaloisNs.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good (b.aux_decl_215 hm q) (by omega) hm (by omega) fun _ => b.aux_sym_4565 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) aux_sym_8326⟩

def listSumDef_12 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  auxDef_6245 n + auxDef_6245 n * ((List.range (auxDef_6245 n + 1)).map (auxDef_13883 e C g)).sum

def auxDef_8483 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  listSumDef_12 e C (8 * x.1) (x.1 + auxDef_8698 e (8 * x.1) + x.2.1) +
    listSumDef_12 e C x.1 (x.1 + auxDef_8698 e x.1 + x.2.1 + x.2.2)

theorem aux_lem_29489 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : AuxNs2565.AuxNs2475 e C) :
    AuxNs3857.AuxNs403 (auxDef_8483 e C) :=
  have h := aux_lem_3245 h
  AuxNs3857.aux_lem_29332
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.aux_lem_4848 (h _).1 (h _).2.1 fun _ => list_sum_le_lem_4 _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.aux_lem_22247 (h g).1 (h g).2.1 hk fun _ => list_sum_le_lem_4 _⟩

attribute [local irreducible] Computable auxDef_6245 auxDef_13883 auxDef_8698 in
theorem computable_lem_675 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (auxDef_8483 e C) := by
  have hM := computable_lem_342 he
  have hP : Computable fun x : ℕ × ℕ => auxDef_6245 x.2 := computable_lem_25.comp .snd
  have hB : Computable₂ (listSumDef_12 e C) := aux_sym_9224.aux_sym_7783.add hP (aux_sym_9224.aux_sym_7783.mul hP (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map
    (aux_sym_9224.aux_sym_7783.aux_lem_230 (Computable.succ.comp hP)) (h := fun x n => auxDef_13883 e C x.1 n)
      ((computable_lem_403 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact aux_sym_9224.aux_sym_7783.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end AuxNs4304
