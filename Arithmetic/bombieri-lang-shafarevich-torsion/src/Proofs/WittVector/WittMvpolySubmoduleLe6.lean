import Proofs.WittVector.WittNumberFieldPlace3
import Proofs.WittVector.WittMvpolySubmodule60
import Proofs.WittVector.WittMvpolySubmodule44
import Proofs.WittVector.WittMvpolyPolyLe2
import Proofs.WittVector.WittMvpolySubmodule24

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058

namespace AuxNs4675

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem aux_le_lem_5885 (hL : aux_sym_280.wittPrimeDef_11) (x : η → WittVector p S) (a b : ℝ) :
    aux_sym_280.submoduleDef_114 p K n x a * aux_sym_280.submoduleDef_114 p K n x b ≤ aux_sym_280.submoduleDef_114 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem le_of_witt_submodule_lem_3 (hL : aux_sym_280.wittPrimeDef_11) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * aux_sym_280.submoduleDef_114 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem le_of_witt_lem_6 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    submoduleDef_112 p K n k r ≤ submoduleDef_112 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans (by exact_mod_cast h))

private theorem aux_le_lem_122 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end AuxNs4675

open AuxNs4675 in
theorem aux_lem_26415 : AuxNs4675 := by
  intro hL aux_sym_8661 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g aux_sym_425 den cof num ρ' hn hP hg hsize hb h_step_39170 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
  obtain ⟨t, aux_sym_9728, u, hX, h_step_10826, hu, ht, h_step_14744, hus, hDs, h_step_42946, -, h_step_248⟩ :=
    witt_of_prime_card_lem hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, aux_sym_5024, hlast⟩ := hchain S t aux_sym_9728 h_step_10826
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)
  let J := aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y
  let h_step_32596 := aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option ι => o.elim aux_sym_9728 t) k
  let h_step_4342 := submoduleDef_112 p (aux_sym_7932 p) n k fun i => aux_sym_636 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (aux_sym_7932 p) n _ S y
  have h_step_5822 : k ≤ g := by omega
  have h_step_16314 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := aux_le_lem_122 h_step_5822
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_step_16314)
  have h_step_30216 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_step_16314)
  have hO : h_step_32596 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim aux_sym_9728 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_step_14744, ht _]
    simpa using this
  have hρ : ∀ i, aux_sym_636 cS t (𝒜.ρ i) = wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [aux_sym_309.AuxNs6365.witt_alg_hom_of_mvpoly_lem_5, h_step_39170 (WittVector p S)
      (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-aux_sym_636 cS t (𝒜.ρ i)) * hu
  have hR : h_step_4342 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => submoduleDef_112 p (aux_sym_7932 p) n k r) (funext hρ)).le.trans
      ((aux_le_lem_467 hL _ _ u hus k).trans (mul_le_mul' (le_of_witt_lem_6 _ (h_step_5822.trans h_step_30216)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (aux_sym_7932 p) S, (C ⊔ h_step_4342) * h_step_32596 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ h_step_4342) * h_step_32596
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((le_of_witt_submodule_lem_3 hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (aux_le_lem_5885 hL _ _ _)
  have h_step_22851 : ∀ C : Submodule (aux_sym_7932 p) S,
      (C ⊔ h_step_4342) * h_step_32596 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((aux_le_lem_5885 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_step_16314
  refine ⟨𝒞, h0, fun a ha => ⟨(aux_sym_5024 a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, h_step_14665, h_step_13890, h_step_52766, h_step_38416, hPR⟩ := submodule_option_mem_of_witt_lem aux_sym_8661 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_step_16314 S x E hE hnum t aux_sym_9728 hX h_step_10826 hDs h_step_248 (aux_sym_425 a) q
      ((𝒞 a ⊔ h_step_4342) * h_step_32596) fun f => (aux_sym_5024 a ha).2 f hq
    exact ⟨P, R, h_step_14665, h_step_13890, h_step_52766, sup_le_sup_left (h_step_22851 _) _ h_step_38416, h_step_22851 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end aux_sym_5167.AuxNs1036
