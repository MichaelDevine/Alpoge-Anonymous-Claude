module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.NumberField.NumberFieldMvpolyMatrixLe24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2419
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.AuxNs890

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, aux_sym_9536 g (P.x ∘ T) (u i)) ∧ P.aux_sym_10671 u ≠ 0}

private theorem aux_le_lem_3586 (hP : auxDef_4018 g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem aux_ne_zero_lem_491 {F : Type} [Field F] (z : AuxStruct13 P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [aux_sym_7242.aux_sym_6400 z z.A.one_mem]
    exact map_one z.φ
  have hm := aux_sym_7242.aux_lem_585 z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem aux_le_lem_6285 (hG : aux_sym_8606 G) (hC : auxDef_3752 G) (hP : auxDef_4018 g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := aux_le_lem_3586 hP
  have h_step_19164 : {f : P.K | aux_sym_9536 (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | aux_sym_9536 (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (AuxNs1452.auxDef_3148 P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := h_step_19164
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact aux_sym_7242.aux_sym_10705 (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (aux_sym_7242.aux_le_lem_2123 hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem aux_lem_6121 (hS : AuxNs32.AuxNs263 G) (hP : auxDef_4018 g P T) {f : P.K}
    (hf : aux_sym_9536 g (P.x ∘ T) f) : AuxNs6360 (G (g + 1)) P.x f := by
  have hn := aux_le_lem_3586 hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (AuxNs1452.auxDef_3148 P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => aux_sym_7242.aux_sym_10705 (Nat.le_succ g) (hP.2.2.1 l)⟩
    (aux_sym_7242.aux_sym_10705 (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.intermediate_field_fld_3]
    exact IntermediateField.mem_top

theorem aux_ne_zero_lem_377 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hP : auxDef_4018 g P T) (hD : aux_sym_8946.auxDef_5423 P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : AuxStruct13 P.K F)
    (hz : auxDef_12161 (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.aux_sym_10671 u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := aux_sym_7242.aux_le_lem_2123 hG (g + 1); omega
  have hu' : ∀ l, AuxNs6360 (G (g + 1)) P.x (u l) := fun l => aux_lem_6121 hS hP (hu.1 l)
  have h_step_15124 := AuxNs1452.aeval_lem_4 hG hS (aux_sym_7242.aux_sym_9639 hg hP) hD u hu'
  have aux_sym_6647 : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => aux_ne_zero_lem_491 z (hz _ (h_step_15124.2.2.1 l).1) (hz _ (h_step_15124.2.2.1 l).2) (aux_sym_6647 l), ?_⟩
  have hj := h_step_15124.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact aux_ne_zero_lem_491 z (hz _ hj.1) (hz _ hj.2.1) hu.2

end aux_sym_5167.AuxNs416.AuxNs2419
