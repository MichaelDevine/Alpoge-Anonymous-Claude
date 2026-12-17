module

public import Proofs.Matrix.MatrixSubmoduleLinIndepEq5
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6649
open aux_sym_279
variable {A : aux_sym_279} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [aux_sym_9294, aux_sym_2340, aux_sym_9362]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (z : κ → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_8832, aux_sym_9362]

theorem matrix_eq_lem_162 [DecidableEq κ] : (aux_sym_8832 ι κ).transpose * aux_sym_8832 ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, aux_sym_8832, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem aux_eq_lem_6760 (S : A.M.Sub (ι ⊕ κ)) : aux_decl_255 (aux_sym_2340 ι κ) S = aux_sym_4418 (aux_sym_8832 ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, Submodule.mem_bot, AuxStruct26.Sub.aux_sym_206, aux_eq_lem_11123,
    aux_eq_lem_13923]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [aux_eq_lem_11123] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [aux_eq_lem_11123]; rfl)⟩

theorem aux_eq_lem_13454 {T T' : A.M.Sub κ} (h : aux_sym_4418 (aux_sym_8832 ι κ) T = aux_sym_4418 (aux_sym_8832 ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : aux_sym_4418 (aux_sym_8832 ι κ).transpose (aux_sym_4418 (aux_sym_8832 ι κ) T) = T := by
    rw [eq_of_matrix_lem_770, matrix_eq_lem_162, aux_sym_4418, matrix_eq_lem_242, AuxStruct26.Sub.aux_lem_78]
  rw [← key T, h, key]

theorem aux_eq_lem_5468 (S : A.M.Sub (ι ⊕ κ)) :
    aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 (aux_sym_8652 S) + aux_sym_3844.aux_sym_6360 (flat S) := by
  classical
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) S]
  change _ + aux_sym_3844.aux_sym_6360 (aux_decl_255 (aux_sym_2340 ι κ) S) = _
  rw [aux_eq_lem_6760, aux_sym_4418, eq_of_matrix_lem_321 (s := aux_sym_9362 ℚ (aux_sym_8832 ι κ).transpose)
    (by rw [← aux_sym_1172, matrix_eq_lem_162, matrix_eq_lem_242])]

theorem eq_of_matrix_lem_403 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    aux_decl_255 s (aux_sym_4418 t S) = aux_sym_4418 t (aux_decl_255 (s * t) S) := by
  dsimp only [aux_decl_255, aux_sym_4418]
  rw [aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]

section h_step_54283
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : aux_sym_2340 ι κ' * p = aux_sym_2340 ι κ) (h₂ : p * aux_sym_8832 ι κ = aux_sym_8832 ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem aux_eq_lem_8178 : aux_sym_8652 (aux_sym_4418 p S) = aux_sym_8652 S := by
  show aux_sym_4418 _ (aux_sym_4418 p S) = aux_sym_4418 _ S
  rw [eq_of_matrix_lem_770, h₁]

include h₂

theorem aux_eq_lem_8330 : flat (aux_sym_4418 p S) = aux_sym_4418 q (flat S) := by
  apply aux_eq_lem_13454 (ι := ι)
  rw [← aux_eq_lem_6760, eq_of_matrix_lem_403, h₁, aux_eq_lem_6760, eq_of_matrix_lem_770, h₂, eq_of_matrix_lem_770]

theorem aux_eq_lem_2722 :
    aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (aux_sym_4418 p S) = aux_sym_3844.aux_sym_6360 (flat S) - aux_sym_3844.aux_sym_6360 (aux_sym_4418 q (flat S)) := by
  rw [aux_eq_lem_5468 S, aux_eq_lem_5468 (aux_sym_4418 p S), aux_eq_lem_8178 h₁, aux_eq_lem_8330 h₁ h₂]
  ring

theorem aux_le_lem_7972 (ℓ : Nat.Primes) :
    A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 ι κ) S + A.matrixEnnrealNnrealDef_2 ℓ q (flat S) ≤
      A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 ι κ') (aux_sym_4418 p S) + A.matrixEnnrealNnrealDef_2 ℓ p S := by
  classical
  have e := of_matrix_lem_37 ℓ (aux_sym_2340 ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [aux_eq_lem_6760, aux_eq_lem_6760, aux_eq_lem_8330 h₁ h₂, eq_of_matrix_lem_125 ℓ matrix_eq_lem_162,
    eq_of_matrix_lem_125 ℓ matrix_eq_lem_162, AuxStruct26.Sub.aux_eq_lem_195, h₂, ← AuxStruct26.Sub.aux_eq_lem_195,
    (A.pl ℓ).T.of_matrix_lem_44 matrix_eq_lem_162]
  rfl

theorem aux_le_lem_4720 :
    A.auxDef_10820 (aux_sym_2340 ι κ) S + A.auxDef_10820 q (flat S) ≤ A.auxDef_10820 (aux_sym_2340 ι κ') (aux_sym_4418 p S) + A.auxDef_10820 p S := by
  exact log_ennreal_le_of_nnreal_lem fun ℓ => aux_le_lem_7972 h₁ h₂ S ℓ

end h_step_54283

def aux_sym_506 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem eq_of_option_lem (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    aux_sym_2340 ι κ' * aux_sym_2148 (aux_sym_506 ι e) (Sum.elim 0 v) = aux_sym_2340 ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, aux_sym_2340, aux_sym_2148, aux_sym_506, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, aux_sym_2340, aux_sym_2148, aux_sym_506]

theorem eq_of_option_lem_88 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    aux_sym_2148 (aux_sym_506 ι e) (Sum.elim 0 v) * aux_sym_8832 ι κ = aux_sym_8832 ι κ' * aux_sym_2148 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, aux_sym_8832, aux_sym_2148, aux_sym_506]

theorem aux_lem_140 {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.AuxNs2679 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.AuxNs2679 ι (aux_sym_8652 S) a c X y) :
    ∃ X'', X' + A.auxDef_10820 (aux_sym_2340 ι κ) S + X ≤ X'' ∧
      A.AuxNs2679 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := eq_zero_of_matrix_lem_50 (Equiv.sumEmpty ι κ).symm (t := aux_sym_2340 ι κ)
      (by
        ext i (j | j)
        · simp only [aux_sym_2340, aux_sym_2775]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' aux_sym_6589 _ ih =>
    subst hT
    have h₁ := eq_of_option_lem (ι := ι) e v
    have h₂ := eq_of_option_lem_88 (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (aux_eq_lem_8330 h₁ h₂ S).symm (by rwa [aux_eq_lem_8178 h₁])
    have key := AuxNs2679.step (aux_sym_506 ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, aux_sym_6589 k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [aux_sym_506] <;> congr)
    have hn : aux_sym_506 ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, aux_eq_lem_2722 h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.auxDef_10820 (aux_sym_2340 ι _) S + A.auxDef_10820 (aux_sym_2148 e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (aux_le_lem_4720 h₁ h₂ S) le_rfl
      _ = _ + (X' + A.auxDef_10820 (aux_sym_2340 ι _) (aux_sym_4418 (aux_sym_2148 (aux_sym_506 ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end AuxNs6649
end aux_sym_4249
