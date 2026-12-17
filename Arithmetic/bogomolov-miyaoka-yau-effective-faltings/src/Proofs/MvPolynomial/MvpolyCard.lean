module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

namespace MvpolyCardNs2

theorem aux_lem_27466 {ι : Type} {b b' : ℕ} {P : MvPolynomial ι ℤ} (h : b ≤ b') (hP : aux_sym_388 b P) : aux_sym_388 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_le_lem_22 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc x ≤ a + x + 2 := by omega
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _

theorem aux_le_lem_5421 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hk : ∀ k z, z ≤ G^[k] z := by
    intro k z
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((aux_le_lem_22 hG _).trans_eq (Function.iterate_succ_apply' G k z).symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hxy.trans (hk k y))

theorem aux_le_lem_1416 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : 4 * x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 4 * x ≤ (a + x + 2) * (a + x + 2) := by nlinarith
    _ = (a + x + 2) ^ 2 := (sq _).symm
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

theorem card_le_lem_225 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
    (s r n g : ℕ)
    (hs : s ≤ card σ) (ha : (card σ + r + 1) ^ (card σ + 1) ≤ a) (hn : n ≤ g) (hγ : card γ ≤ g) :
    card (cardDef_95 γ σ s r n) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold aux_sym_6031
  simp only [cardDef_95, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_unit]
  have h_step_11501 : card σ ≤ card σ + r := Nat.le_add_right _ _
  generalize card σ + r = p at *
  have hp : p + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hps : p ^ s ≤ a :=
    (Nat.pow_le_pow_left (Nat.le_succ p) s).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans ha)
  have hng : (n + 1) ^ p ^ s ≤ (g + 1) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hps)
  have h_step_29088 : a + 1 ≤ a + g + 2 := by omega
  have hMg : g + 1 ≤ a + g + 2 := by omega
  have hM : 3 ≤ a + g + 2 := by omega
  generalize a + g + 2 = M at *
  have h_step_40366 : (n + 1) ^ p ^ s ≤ M ^ a := hng.trans (Nat.pow_le_pow_left hMg a)
  calc card σ * card γ + (card σ * (p ^ s * (p * (n * (n + 1) ^ p ^ s))) + (s + 1))
      ≤ M * M + (M * (M * (M * (M * M ^ a))) + M) := by
        gcongr <;> omega
    _ ≤ M ^ (a + 4) + (M ^ (a + 4) + M ^ (a + 4)) := by
        gcongr
        · rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact le_of_eq (by ring)
        · exact Nat.le_self_pow (by omega) _
    _ ≤ M * M ^ (a + 4) := by linarith [Nat.mul_le_mul_right (M ^ (a + 4)) hM]
    _ = M ^ (a + 5) := by ring
    _ ≤ M ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : a + 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

end MvpolyCardNs2

open MvpolyCardNs2 in
theorem aux_lem_29940 : auxDef_6135 := by
  intro aux_sym_8186 encoding spanning clause a G G' step γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hG, hG'⟩ := step
  have h13 : G g ≤ G^[3] g := aux_le_lem_5421 hG (i := 1) (by norm_num) le_rfl
  have h_step_20175 := aux_sym_8186.2.2 γ (cardDef_95 γ σ s r n) Bool
    (fun j S _ _ c u => cond j (𝒮.AuxNs315 c (auxDef_6660 u) (AuxNs3140 u) ∧ 𝒮.aux_decl_392 c (auxDef_6660 u) (AuxNs3140 u) (aux_sym_4468 u))
      (mvpolyAlgHomDef_2 𝒮 ρ c n (aux_sym_4468 u) (mvpolyFinsetCardDef_3 u))) (G^[3] g) (by
        rintro (_ | _)
        · exact clause a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize
        · exact aux_sym_8186.1 _ _ _ _ _ h13 (spanning a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize))
  have hW := aux_sym_8186.2.1 γ (cardDef_95 γ σ s r n) _
    (fun S _ _ c u => 𝒮.AuxNs26 ρ c n (aux_sym_4468 u) (mvpolyFinsetCardDef_3 u) (auxDef_6660 u) (AuxNs3140 u)) _ (by
      intro S _ _ c u
      simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
      exact ⟨fun h => ⟨fun b I l k => ((encoding γ σ S s r n).1 u b I l k).1, h.2.1, h.2.2, h.1⟩,
        fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩⟩)
    h_step_20175
  obtain ⟨α, κ, _, _, Y, hα, hY, hiff⟩ := hW
  simp only [Fintype.card_bool] at hα hY
  have h3 : 3 * G^[3] g ≤ G' g := by
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact aux_le_lem_1416 hG _
    have h_step_16492 : G^[4] g ≤ G^[9] g := aux_le_lem_5421 hG (by norm_num) le_rfl
    have := hG' g
    omega
  have hcard : card (cardDef_95 γ σ s r n) + card α ≤ G' g := by
    have h1 := card_le_lem_225 hG γ σ s r n g hs ha hn hsize.1
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact aux_le_lem_1416 hG _
    have h_step_16492 : G^[4] g ≤ G^[9] g := aux_le_lem_5421 hG (by norm_num) le_rfl
    have := hG' g
    omega
  refine ⟨cardDef_95 γ σ s r n ⊕ α, κ, inferInstance, inferInstance, Y, by rwa [Fintype.card_sum],
    fun i => aux_lem_27466 (by omega) (hY i), fun S _ _ c => ⟨?_, ?_⟩⟩
  · rintro z q t₀ h_step_41793 hw
    obtain ⟨u, rfl, rfl, rfl, rfl⟩ := (encoding γ σ S s r n).2 z q t₀ h_step_41793 hw.1
    obtain ⟨w, hw⟩ := (hiff S c u).1 hw
    exact ⟨Sum.elim u w, hw⟩
  · intro y hy
    have hw := (hiff S c (y ∘ Sum.inl)).2 ⟨y ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨_, _, _, _, hw, fun b k => ⟨_, rfl⟩, fun b I l k e => ?_⟩
    exact Set.insert_subset_insert (Set.range_comp_subset_range _ _)
      (((encoding γ σ S s r n).1 (y ∘ Sum.inl) b I l k).2 e)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
