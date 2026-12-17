import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs2006

theorem of_witt_lem_48 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := fun j hj =>
  (aux_sym_8186 p K n η S w).1 (by gcongr) (ha j hj)

theorem of_witt_prime_lem_8 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : aux_sym_3711 s r φ)
    (z : AuxNs117 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, AuxNs1362 p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : AuxNs1362 p K n w g (P.aux_sym_288 z j l a) := by
  have hint := (aux_sym_8186 p K n η S w).2.2.2.2.1
  have h0 : AuxNs1362 p K n w g (0 : WittVector p S) :=
    of_witt_lem_48 aux_sym_8186 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : AuxNs1362 p K n w g (1 : WittVector p S) :=
    of_witt_lem_48 aux_sym_8186 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold aux_sym_3711.aux_sym_288
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end AuxNs2006

theorem aux_lem_12195 : AuxNs2006 := by
  intro aux_sym_8186 normal aux_sym_815 weight h_step_40239 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    h_step_16022 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.aux_sym_900 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_step_16022 hI ?_
  · have hrel : submoduleDef_112 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (wittMvpolyRingHomDef p K z.x (ρ i.1))
          fun a => ∑ l, wittMvpolyRingHomDef p K z.x (pderiv l (ρ i.1)) * P.aux_sym_900 z s l a) ≤ wittMvpolySubmoduleDef_19 p m k ρ z := by
      have h := h_step_40239 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (aux_decl_31 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold wittMvpolySubmoduleDef_19
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [aux_decl_31, wittMvpolyRingHomDef, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, aux_decl_31, aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_288,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.aux_sym_1567.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact aux_sym_815 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.aux_sym_3760
  · intro l
    have hx : AuxNs1362 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨AuxNs2006.of_witt_lem_48 aux_sym_8186 hle hx, fun a => ?_⟩
    have h := (aux_sym_8186 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (AuxNs2006.of_witt_prime_lem_8 aux_sym_8186 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show AuxNs1362 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.aux_sym_288 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.fld_996
    exact ⟨AuxNs2006.of_witt_lem_48 aux_sym_8186 hle h1, a', ha', AuxNs2006.of_witt_lem_48 aux_sym_8186 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.aux_sym_9480.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end aux_sym_5167.AuxNs1036
