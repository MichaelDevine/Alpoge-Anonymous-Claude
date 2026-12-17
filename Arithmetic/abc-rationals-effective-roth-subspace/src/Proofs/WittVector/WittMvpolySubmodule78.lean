import Proofs.General.AuxModule143
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolySubmodule2
import Proofs.WittVector.WittMvpolyAlgHom5

noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace WittMvpolyNs26

variable {K : Type} [Field K] {m : ℕ}

def aux_sym_6013 {m : ℕ} (v : Fin 3) (w : aux_sym_384 (auxDef_2553 2 (m + 1))) : aux_sym_384 fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def auxDef_10546 (m : ℕ) (j : Fin 2) (v : Fin 3) : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (aux_sym_6013 v w) else 0

theorem aux_lem_19409 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : aux_sym_3628 p (Fin 3) S)
    (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (Pi.single j (y v) : aux_sym_3628 p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (auxDef_10546 m j v Q) := by
  have h : (ev K (auxDef_2553 2 (m + 1)) (Pi.single j (y v) : aux_sym_3628 p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (auxDef_10546 m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, aux_lem_23598, auxDef_10546, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, aux_lem_23598]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem mem_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    auxDef_10546 (K := K) m j v (monomial I 1) ∈ submoduleDef_85 p (fun _ : Fin 3 => m + 1) K 1 (aux_sym_377 p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show aux_sym_377 p 1 (0 : aux_sym_87 (auxDef_2553 2 (m + 1))) = 0 from map_zero _]
    simpa using aux_mem_lem_1686 (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : AuxStruct4 K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, aux_lem_25787, AuxNs2270.finsupp_eq_lem_38]
    refine aux_mem_lem_745 ?_ ih
    rw [auxDef_10546, aeval_X]
    split_ifs with hw
    · have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (aux_sym_6013 v w) n
      have h_step_37899 : aux_sym_3308 p (aux_sym_6013 v w) = aux_sym_3308 p w := rfl
      simpa [h_step_37899] using h
    · rw [zero_pow hn]
      exact zero_mem _

end WittMvpolyNs26
open WittMvpolyNs26

theorem aux_lem_20188 : auxDef_9407 := by
  classical
  intro aux_sym_5649 aux_sym_8921 p _ K _ r m N G k v e g P hk hP aux_sym_6589 hg
  obtain ⟨ψ, h_step_41002, h_step_6487, h_step_42183⟩ := aux_sym_5649 p K r m v e
  obtain ⟨h_step_40436, h_step_23302⟩ := aux_sym_8921 p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have h_step_53081 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have h_step_35146 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : AuxStruct4 K fun _ : auxDef_13443 r => m + 1} {γ γ' : ℝ}, Q ∈ submoduleDef_45 p _ K 1 γ → γ ≤ γ' →
      Q ∈ submoduleDef_45 p _ K 1 γ' := fun h hγ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ
  have hI0 : ∀ I : aux_sym_87 (auxDef_2553 2 (m + 1)), 0 ≤ aux_sym_377 p 1 I := fun I => aux_le_lem_931
      (fun _ => zero_le_one) I
  rw [h_step_42183 P, aux_decl_174 _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← aux_eq_lem_16167 ψ, aux_lem_19409 (![0, 1, 0] v) v (aevalDef_23 p K r m)]
  have h_step_42762 : D p K I P ∈ submoduleDef_45 p _ K 1 N :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (aux_mem_lem_2196 I hP) a ha).trans (by linarith [hI0 I])
  have h_step_29732 := h_step_40436 v ((e : ℕ) + 1) N (D p K I P) hN h_step_42762
  have h_step_54538 := mem_of_prime_lem_3 (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ aux_sym_377 p 1 I
  · by_cases hIN : aux_sym_377 p 1 I ≤ N
    · have h_step_30039 : ev K _ (aevalDef_23 p K r m) (auxDef_10546 m (![0, 1, 0] v) v (monomial I 1)) ∈
          aux_sym_8787 p K (m + 1) k (aevalDef_23 p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (aevalDef_23 p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 h_step_54538 a ha).symm ▸ h1
        · refine aux_sym_6919.2 fun a ha => ?_
          rw [aux_iff_lem_956.1 h_step_54538 a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right h_step_30039)
        (mono (h_step_6487 _ _ (by positivity) h_step_29732) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra aux_sym_8036
        obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_8036
        have h2 := aux_sym_6919.1 (aux_mem_lem_2196 I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (aux_sym_3591 p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (aux_decl_227 m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m :=
        aux_iff_lem_488.1 aux_sym_6589 I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * aux_sym_377 p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (aux_decl_227 m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := AuxNs2270.of_mvpoly_lem_226 hM
    have h_step_51560 : R ∈ submoduleDef_45 p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine aux_sym_6919.2 fun b hb => ?_
      have hs : Finsupp.single (aux_decl_227 m) (p ^ m * G) + b ∈
          (ev K _ (aux_sym_3591 p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := aux_sym_6919.1 h_step_29732 _ hs
      rw [aux_lem_25787] at h5
      linarith [aux_le_lem_931 (p := p) (dep := auxDef_2553 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (aux_decl_227 m) (p ^ m * G))]
    have h_step_50523 : ev K _ (aevalDef_23 p K r m) (auxDef_10546 m (![0, 1, 0] v) v (monomial I 1)) ∈
        submoduleDef_45 p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      h_step_23302 1 _ zero_le_one (aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h_step_54538 a ha).le.trans h1.le)
    have hU : aux_sym_2528 p (fun _ : auxDef_13443 r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, aux_sym_2528, aeval_X]
      simp [aux_sym_3790, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, h_step_41002, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (aux_sym_3570 (h_step_6487 _ R (by positivity) h_step_51560) h_step_50523) hbound)

end aux_sym_4781.AuxNs2032.AuxNs5978
