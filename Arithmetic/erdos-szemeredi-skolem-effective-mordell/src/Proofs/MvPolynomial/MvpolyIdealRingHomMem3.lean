module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.MvPolynomial.MvpolyPolyRingHom8

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

theorem AuxNs2734.aux_sym_4179 {G : ℕ → ℕ} (hG : auxDef_3832 G) {P : AuxNs3551 g M} {s : ℕ}
    (hP : AuxNs2734 P s) : ∃ f : Fin (G s) → MvPolynomial P.AuxNs73 ℤ,
      (∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 (G s) (f j)) ∧
        ∀ F ∈ P.aux_decl_323, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have aux_sym_9871 : (AuxNs1828.mk (auxDef_9557 g) τ y h).AuxStruct302 s fun l => localizationRingHomDef_4 g (P.auxDef_10981 l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, h_step_26873⟩ := hG.2.2.1 (AuxNs1828.mk (auxDef_9557 g) τ y h) s P.AuxNs73 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) aux_sym_9871
  have hcomp : ∀ F : MvPolynomial P.AuxNs73 ℤ,
      aeval (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) F = localizationRingHomDef_4 g (aeval P.auxDef_10981 F) := by
    intro F
    exact (comp_aeval_apply P.auxDef_10981 (localizationRingHomDef_4 g).toIntAlgHom F).symm
  have hrel : aux_decl_31 (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) = P.aux_decl_323 := by
    ext F
    rw [RingHom.mem_ker, AuxNs3551.aux_decl_323, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (localizationRingHomDef_4 g).injective
  rw [hrel] at hf h_step_26873
  exact ⟨f, hf, h_step_26873⟩

theorem mvpoly_le_lem_73 {η : Type} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    (mvpolyProdDef_11 (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold mvpolyProdDef_11
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : aux_sym_10374 g 2, (X (Sum.inl (σ i)) : MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ).totalDegree
      = ∑ _i : aux_sym_10374 g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, aux_sym_10374,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem aux_le_lem_7044 (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem aux_le_lem_1641 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := aux_le_lem_7044 s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem card_le_lem_159 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : ℕ} (hs : g + M ≤ s) :
    card (aux_sym_10374 g 2 → aux_sym_10374 g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := aux_le_lem_7044 s
    omega
  have hcard : card (aux_sym_10374 g 2 → aux_sym_10374 g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [aux_sym_10374, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end aux_sym_5167.aux_sym_6953.AuxNs5683
