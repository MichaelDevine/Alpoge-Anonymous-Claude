module
public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix
open Fintype (card)

private theorem aux_le_lem_2267 (a k : ℕ) :
    a * aux_sym_4185 a k ≤ aux_sym_4185 a (k + 1) ∧ 2 * aux_sym_4185 a k ≤ aux_sym_4185 a (k + 1) := by
  unfold aux_sym_4185
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem aux_lem_30828 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : aux_sym_5167.aux_sym_10678.AuxNs6472.aux_sym_270 X b P) : aux_sym_5167.aux_sym_10678.AuxNs6472.aux_sym_270 X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem aux_lem_20275 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (hL : L ≤ L') (hc : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' := by
  obtain ⟨hs, h_step_4123, hX, hH⟩ := h
  refine ⟨hs, h_step_4123.trans hL, hX, fun H h_step_265 hHs => hH H h_step_265 (aux_lem_30828 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem list_le_of_derivation_lem (hR : derivationMvpolyLogDef) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h_step_14730 : 𝒢.AuxNs1374 a X L 4) (aux_sym_6589 : 𝒢.aux_sym_311 X L v) {f : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.aux_sym_8954 X (L + ℓ.length * aux_sym_4185 a 2) (derivationListDef_3 v ℓ f)
  | [], _ => by simpa [derivationListDef_3] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := list_le_of_derivation_lem hR h_step_14730 aux_sym_6589 hf ℓ (by omega)
    have hX : 1 ≤ X := by have := h_step_14730.2.2.1; omega
    have h23 : a * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 ∧ 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_2267 a 2
    have aux_sym_4030 : a * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 ∧ 2 * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 := aux_le_lem_2267 a 3
    have hmul : (ℓ.length + 1) * aux_sym_4185 a 2 ≤ a * aux_sym_4185 a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.AuxNs1374 a X (L + ℓ.length * aux_sym_4185 a 2) 2 :=
      aux_lem_20275 h_step_14730 (by omega) (by omega)
    have h_step_37996 : ∀ k, 𝒢.aux_sym_8954 X (L + ℓ.length * aux_sym_4185 a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (aux_sym_6589.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * aux_sym_4185 a 2)).2.2.2.2.2.1 _ (v i) hr ih h_step_37996
    have e : L + (i :: ℓ).length * aux_sym_4185 a 2 = L + ℓ.length * aux_sym_4185 a 2 + aux_sym_4185 a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem aux_lem_21823 : auxDef_13331 := by
  intro hR h_step_8352 𝒢 a X L j κ ν _ _ v Ψ h_step_14730 hν hj aux_sym_6589 hΨ
  have hX : 1 ≤ X := by have := h_step_14730.2.2.1; omega
  have h23 : a * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 ∧ 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_2267 a 2
  have aux_sym_4030 : a * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 ∧ 2 * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 := aux_le_lem_2267 a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (derivationListDef_3 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * aux_sym_4185 a 2 ≤ a * aux_sym_4185 a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (list_le_of_derivation_lem hR h_step_14730 aux_sym_6589 (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have h_step_1590 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 3) 2 := aux_lem_20275 h_step_14730 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (derivationListDef_3 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ derivationListDef_3 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => derivationListDef_3 v s.1 (Ψ l)
  have h_step_35147 : aux_decl_581 v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold aux_decl_581
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_step_50401 : 𝒢.submoduleListDef_2 v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.submoduleListDef_2
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_step_20062 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, h_step_26873, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => derivationListDef_3 v (e (q i)).1 (Ψ l)
    have h_step_2186 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have h_step_30803 : N.rank = card τ := by
      rw [← (h_step_8352 ℚ 𝒢 a X _ h_step_1590).1 _ _ N hν (fun i l => hS _ l), h_step_2186.rank_matrix,
        Fintype.card_fin]
    have h_step_23991 : M.rank = card τ := by
      rw [← (h_step_8352 ℚ 𝒢 a X _ h_step_1590).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, h_step_20062, ← h_step_26873, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = aux_decl_581 v Ψ j
    rw [h_step_35147]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, h_step_30803, h_step_23991]
  · rw [h_step_50401, ← h_step_26873]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end aux_sym_5167.V.AuxNs1303
